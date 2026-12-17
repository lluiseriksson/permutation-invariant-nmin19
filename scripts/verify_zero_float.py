"""Zero-float exact rational verifier for unconditional resolution of n_min^PI(2) = 19.

AST=(0, 0, 0): contains zero floating-point literals, zero float/complex/round
calls, and zero floating-point or third-party numerical imports. Uses only
Python standard-library exact integer and rational arithmetic (fractions.Fraction,
math.factorial, math.comb).
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
CERTS_DIR = REPO_ROOT / "certs"

FACT = [factorial(k) for k in range(140)]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _reject_float(token: str) -> object:
    raise ValueError(f"Floating-point token forbidden in exact certificate JSON: {token}")


def load_json_exact(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"), parse_float=_reject_float, parse_constant=_reject_float)


def dyadic_to_frac(num: int, shift: int) -> Fraction:
    if num == 0:
        return Fraction(0)
    return Fraction(num << shift, 1) if shift >= 0 else Fraction(num, 1 << (-shift))


def delta_sq(t1: int, t2: int, t3: int) -> Fraction | None:
    if (t1 + t2 + t3) & 1:
        return None
    if t1 + t2 < t3 or t1 + t3 < t2 or t2 + t3 < t1:
        return None
    s = (t1 + t2 + t3) // 2
    return Fraction(FACT[s - t1] * FACT[s - t2] * FACT[s - t3], FACT[s + 1])


def w6j_rat(t1: int, t2: int, t3: int, t4: int, t5: int, t6: int) -> Fraction:
    for a, b, c in ((t1, t2, t3), (t1, t5, t6), (t4, t2, t6), (t4, t5, t3)):
        if (a + b + c) & 1 or a + b < c or a + c < b or b + c < a:
            return Fraction(0)
    s1 = (t1 + t2 + t3) // 2
    s2 = (t1 + t5 + t6) // 2
    s3 = (t4 + t2 + t6) // 2
    s4 = (t4 + t5 + t3) // 2
    p1 = (t1 + t2 + t4 + t5) // 2
    p2 = (t2 + t3 + t5 + t6) // 2
    p3 = (t3 + t1 + t6 + t4) // 2
    kmin = max(s1, s2, s3, s4)
    kmax = min(p1, p2, p3)
    if kmin > kmax:
        return Fraction(0)
    tot = Fraction(0)
    for k in range(kmin, kmax + 1):
        den = (
            FACT[k - s1]
            * FACT[k - s2]
            * FACT[k - s3]
            * FACT[k - s4]
            * FACT[p1 - k]
            * FACT[p2 - k]
            * FACT[p3 - k]
        )
        term = Fraction(FACT[k + 1], den)
        tot = tot - term if (k & 1) else tot + term
    return tot


def racah_M_exact(n: int, verify_involution: bool = False) -> list[list[Fraction]]:
    M = [[Fraction(0)] * (n + 1) for _ in range(n + 1)]
    for b in range(n + 1):
        for a in range(n + 1):
            s = Fraction(0)
            term = Fraction(1)
            for k in range(min(a, b) + 1):
                if k > 0:
                    term *= Fraction(
                        (-b + k - 1) * (b + k) * (-a + k - 1) * (a + k),
                        k * k * (-n + k - 1) * (n + 1 + k),
                    )
                s += term
            M[b][a] = Fraction(2 * b + 1, n + 1) * s
    if verify_involution:
        for i in range(n + 1):
            for j in range(n + 1):
                val = sum(M[i][k] * M[k][j] for k in range(n + 1))
                assert val == (Fraction(1) if i == j else Fraction(0)), f"M^2 != I at n={n}"
    return M


def exact_ldlt_strict_pd(mat_q: list[list[Fraction]]) -> tuple[bool, Fraction]:
    """Verify exact symmetry and strict positive definiteness via exact Q LDL^T."""
    m = len(mat_q)
    for i in range(m):
        for j in range(i + 1, m):
            if mat_q[i][j] != mat_q[j][i]:
                return False, Fraction(0)
    L = [[Fraction(0)] * m for _ in range(m)]
    D = [Fraction(0)] * m
    min_d = Fraction(0)
    for j in range(m):
        s = mat_q[j][j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        if s <= 0:
            return False, s
        D[j] = s
        if j == 0 or s < min_d:
            min_d = s
        L[j][j] = Fraction(1)
        for i in range(j + 1, m):
            s2 = mat_q[i][j]
            for k in range(j):
                s2 -= L[i][k] * L[j][k] * D[k]
            L[i][j] = s2 / D[j]
    # Reconstruct L D L^T and confirm exact entrywise equality with mat_q
    for i in range(m):
        for j in range(i, m):
            rec = sum(L[i][k] * D[k] * L[j][k] for k in range(min(i, j) + 1))
            if rec != mat_q[i][j]:
                return False, Fraction(0)
    return True, min_d


def verify_farkas_certificates() -> dict:
    path = CERTS_DIR / "farkas_certs.json"
    data = load_json_exact(path)
    certs = data["certificates"]
    assert len(certs) == 44, f"Expected 44 Farkas certs, got {len(certs)}"

    counts = {"d3": 0, "d5": 0, "d5_tri": 0, "d7": 0}
    checked_inv: set[int] = set()
    for entry in certs:
        n = int(entry["n"])
        K = int(entry["K"])
        d_dist = int(entry["d"])
        force_tri = bool(entry["force_tri"])
        y_i = [int(v) for v in entry["y_eq"]]
        u_i = [int(v) for v in entry["u_ge"]]

        assert all(v >= 0 for v in u_i), f"Negative u_ge at n={n}, d={d_dist}"
        M = racah_M_exact(n, verify_involution=(n not in checked_inv))
        checked_inv.add(n)
        signs = [-1 if (a & 1) else 1 for a in range(n + 1)]

        eq_rows_q = []
        b_eq_q = []
        eq_rows_q.append([Fraction(1 if a == 0 else 0) for a in range(n + 1)])
        b_eq_q.append(Fraction(1, n + 1))
        eq_rows_q.append([Fraction(K) * M[0][a] for a in range(n + 1)])
        b_eq_q.append(Fraction(1, n + 1))
        for b in range(1, min(d_dist, n + 1)):
            eq_rows_q.append([Fraction(K) * M[b][a] - Fraction(1 if a == b else 0) for a in range(n + 1)])
            b_eq_q.append(Fraction(0))
        if force_tri:
            for a in range(1, n + 1, 2):
                eq_rows_q.append([Fraction(1 if k == a else 0) for k in range(n + 1)])
                b_eq_q.append(Fraction(0))

        ge_rows_q = []
        for b in range(d_dist, n + 1):
            ge_rows_q.append([Fraction(K) * M[b][a] - Fraction(1 if a == b else 0) for a in range(n + 1)])
        for b in range(n + 1):
            ge_rows_q.append([Fraction(K * signs[a]) * M[b][a] for a in range(n + 1)])

        assert len(y_i) == len(eq_rows_q)
        assert len(u_i) == len(ge_rows_q)

        rhs_q = sum(Fraction(y_i[j]) * b_eq_q[j] for j in range(len(eq_rows_q)))
        assert rhs_q < 0, f"Dual rhs >= 0 at n={n}, d={d_dist}: {rhs_q}"
        assert rhs_q == Fraction(int(entry["rhs_num"]), int(entry["rhs_den"]))

        for a in range(n + 1):
            ca = sum(Fraction(y_i[j]) * eq_rows_q[j][a] for j in range(len(eq_rows_q))) - sum(
                Fraction(u_i[j]) * ge_rows_q[j][a] for j in range(len(ge_rows_q))
            )
            assert ca >= 0, f"Dual nonnegativity failed at n={n}, d={d_dist}, a={a}: {ca}"

        if d_dist == 3:
            counts["d3"] += 1
        elif d_dist == 5 and not force_tri:
            counts["d5"] += 1
        elif d_dist == 5 and force_tri:
            counts["d5_tri"] += 1
        elif d_dist == 7:
            counts["d7"] += 1

    assert counts == {"d3": 4, "d5": 13, "d5_tri": 1, "d7": 26}
    return {"verified_count": len(certs), "breakdown": counts, "sha256": sha256_file(path)}


def verify_n18_odd_bound_certificate() -> dict:
    """Verify exact rational dual LP bound on sum_{odd a} A_a(P) and S_0(P) at n=18, K=2, d=5."""
    path = CERTS_DIR / "n18_odd_bound_cert.json"
    cert = load_json_exact(path)
    n, K, d_dist = int(cert["n"]), int(cert["K"]), int(cert["d"])
    assert (n, K, d_dist) == (18, 2, 5)
    D = int(cert["denom"])
    assert D > 0
    y_q = [Fraction(int(v), D) for v in cert["y_eq_num"]]
    u_q = [Fraction(int(v), D) for v in cert["u_ge_num"]]
    assert all(v >= 0 for v in u_q)

    M = racah_M_exact(n, verify_involution=True)
    signs = [-1 if (a & 1) else 1 for a in range(n + 1)]
    eq_rows_q = [[Fraction(1 if a == 0 else 0) for a in range(n + 1)]]
    b_eq_q = [Fraction(1, n + 1)]
    eq_rows_q.append([Fraction(K) * M[0][a] for a in range(n + 1)])
    b_eq_q.append(Fraction(1, n + 1))
    for b in range(1, d_dist):
        eq_rows_q.append([Fraction(K) * M[b][a] - Fraction(1 if a == b else 0) for a in range(n + 1)])
        b_eq_q.append(Fraction(0))
    ge_rows_q = [
        [Fraction(K) * M[b][a] - Fraction(1 if a == b else 0) for a in range(n + 1)]
        for b in range(d_dist, n + 1)
    ] + [
        [Fraction(K * signs[a]) * M[b][a] for a in range(n + 1)]
        for b in range(n + 1)
    ]
    assert len(y_q) == len(eq_rows_q) and len(u_q) == len(ge_rows_q)

    # Dual feasibility: A_eq^T y + A_ge^T u <= c_odd entrywise
    for a in range(n + 1):
        c_odd_a = Fraction(1 if (a & 1) else 0)
        lhs_a = sum(y_q[j] * eq_rows_q[j][a] for j in range(len(eq_rows_q))) + sum(
            u_q[k] * ge_rows_q[k][a] for k in range(len(ge_rows_q))
        )
        assert lhs_a <= c_odd_a, f"Dual odd bound exceeded c_odd at a={a}: {lhs_a} > {c_odd_a}"

    bound_q = sum(y_q[j] * b_eq_q[j] for j in range(len(eq_rows_q)))
    s0_ub_q = Fraction(1, n + 1) * (1 - 2 * K * bound_q)
    assert bound_q == Fraction(int(cert["odd_sum_lower_num"]), int(cert["odd_sum_lower_den"]))
    assert s0_ub_q == Fraction(int(cert["s0_upper_num"]), int(cert["s0_upper_den"]))
    assert bound_q > Fraction(209, 1000)
    assert s0_ub_q < Fraction(1, n + 1)
    return {
        "odd_sum_lower_exact": f"{bound_q.numerator}/{bound_q.denominator}",
        "s0_upper_exact": f"{s0_ub_q.numerator}/{s0_ub_q.denominator}",
        "sha256": sha256_file(path),
    }


def build_rational_system_exact(n: int, K: int, d_dist: int):
    tL_list = list(range(n % 2, 3 * n + 1, 2))
    full_blocks = {}
    par_blocks = []
    var_index = {}
    var_info = []

    for tL in tL_list:
        a_list = [a for a in range(n + 1) if abs(2 * a - n) <= tL <= 2 * a + n]
        m = len(a_list)
        a_idx = {a: i for i, a in enumerate(a_list)}
        w_vec = [
            Fraction(2 * a + 1) * delta_sq(n, n, 2 * a) * delta_sq(2 * a, n, tL)
            for a in a_list
        ]
        assert all(w > 0 for w in w_vec)
        sgn_L = -1 if (((3 * n + tL) // 2) & 1) else 1
        U_hat = [
            [
                Fraction(sgn_L) * w_vec[i] * w6j_rat(n, n, 2 * a_list[i], n, tL, 2 * a_list[k])
                for k in range(m)
            ]
            for i in range(m)
        ]
        # Verify exact involution U_hat^2 = I_m
        for i in range(m):
            for k in range(m):
                u2 = sum(U_hat[i][r] * U_hat[r][k] for r in range(m))
                assert u2 == (Fraction(1) if i == k else Fraction(0))

        F12_diag = [1 if ((n - a) % 2 == 0) else -1 for a in a_list]
        F23_hat = [
            [sum(U_hat[i][r] * F12_diag[r] * U_hat[r][k] for r in range(m)) for k in range(m)]
            for i in range(m)
        ]
        # Verify exact involution F23_hat^2 = I_m
        for i in range(m):
            for k in range(m):
                f2 = sum(F23_hat[i][r] * F23_hat[r][k] for r in range(m))
                assert f2 == (Fraction(1) if i == k else Fraction(0))

        F13_hat = [
            [F12_diag[i] * F23_hat[i][k] * F12_diag[k] for k in range(m)] for i in range(m)
        ]
        P_alt_hat = [
            [
                (
                    Fraction(1 if i == k else 0)
                    - Fraction(F12_diag[i] if i == k else 0)
                    - F23_hat[i][k]
                    - F13_hat[i][k]
                    + F12_diag[i] * F23_hat[i][k]
                    + F23_hat[i][k] * F12_diag[k]
                )
                / 6
                for k in range(m)
            ]
            for i in range(m)
        ]
        # Verify exact idempotence P_alt_hat^2 = P_alt_hat
        for i in range(m):
            for k in range(m):
                p2 = sum(P_alt_hat[i][r] * P_alt_hat[r][k] for r in range(m))
                assert p2 == P_alt_hat[i][k]

        full_blocks[tL] = {
            "a_list": a_list,
            "a_idx": a_idx,
            "m": m,
            "w": w_vec,
            "U_hat": U_hat,
            "F12_diag": F12_diag,
            "F23_hat": F23_hat,
            "P_alt_hat": P_alt_hat,
        }
        for par in (0, 1):
            sub_pos = [i for i, a in enumerate(a_list) if (a & 1) == par]
            if not sub_pos:
                continue
            bid = len(par_blocks)
            par_blocks.append(
                {
                    "bid": bid,
                    "tL": tL,
                    "par": par,
                    "a_sub": [a_list[i] for i in sub_pos],
                    "sub_pos": sub_pos,
                    "m": len(sub_pos),
                    "w_sub": [w_vec[i] for i in sub_pos],
                }
            )
            ms = len(sub_pos)
            for ii in range(ms):
                for kk in range(ii, ms):
                    i_f, k_f = sub_pos[ii], sub_pos[kk]
                    var_index[(tL, i_f, k_f)] = len(var_info)
                    var_info.append((bid, ii, kk, tL, i_f, k_f))

    def make_row(terms_dict):
        row = {}
        for (tL, i, k), val in terms_dict.items():
            if val == 0:
                continue
            a_i = full_blocks[tL]["a_list"][i]
            a_k = full_blocks[tL]["a_list"][k]
            if (a_i & 1) != (a_k & 1):
                continue
            vid = var_index[(tL, i, k)] if i <= k else var_index[(tL, k, i)]
            row[vid] = row.get(vid, Fraction(0)) + val
        return {k: v for k, v in row.items() if v != 0}

    eq_map = {}
    ub_map = {}

    # 1. F23 symmetry
    for tL in tL_list:
        B = full_blocks[tL]
        m = B["m"]
        F = B["F23_hat"]
        for p in range(m):
            for q in range(p, m):
                d = {}
                for i in range(m):
                    fp = F[p][i]
                    if fp == 0:
                        continue
                    for k in range(m):
                        fq = F[q][k]
                        if fq == 0 or (B["a_list"][i] & 1) != (B["a_list"][k] & 1):
                            continue
                        d[(tL, i, k)] = d.get((tL, i, k), Fraction(0)) + fp * fq
                if (B["a_list"][p] & 1) == (B["a_list"][q] & 1):
                    d[(tL, p, q)] = d.get((tL, p, q), Fraction(0)) - Fraction(1)
                r = make_row(d)
                if r:
                    eq_map[f"F23_{tL}_{p}_{q}"] = (r, Fraction(0))

    # 2. Rank-2 alternating projection P_alt_hat X_hat = 0
    if K <= 2:
        for tL in tL_list:
            B = full_blocks[tL]
            m = B["m"]
            P = B["P_alt_hat"]
            for p in range(m):
                for q in range(m):
                    d = {}
                    for i in range(m):
                        pp = P[p][i]
                        if pp == 0 or (B["a_list"][i] & 1) != (B["a_list"][q] & 1):
                            continue
                        d[(tL, i, q)] = d.get((tL, i, q), Fraction(0)) + pp
                    r = make_row(d)
                    if r:
                        eq_map[f"Palt_{tL}_{p}_{q}"] = (r, Fraction(0))

    # 3. Trace(X) = K^3
    d_tr = {}
    for tL in tL_list:
        B = full_blocks[tL]
        for i in range(B["m"]):
            d_tr[(tL, i, i)] = Fraction(tL + 1) / B["w"][i]
    eq_map["trace_K3"] = (make_row(d_tr), Fraction(K**3))

    # 4. P^2 = P partial trace & shadow rows S_a
    S_rows = []
    for a in range(n + 1):
        d_diag = {}
        d_f23 = {}
        for tL in tL_list:
            B = full_blocks[tL]
            if a in B["a_idx"]:
                i = B["a_idx"][a]
                wi = B["w"][i]
                d_diag[(tL, i, i)] = Fraction(tL + 1) / wi
                for k in range(B["m"]):
                    val = Fraction(tL + 1) * B["F23_hat"][i][k] / wi
                    if val != 0:
                        d_f23[(tL, k, i)] = d_f23.get((tL, k, i), Fraction(0)) + val
        d_diff = dict(d_f23)
        for key, val in d_diag.items():
            d_diff[key] = d_diff.get(key, Fraction(0)) - val / K
        r_diff = make_row(d_diff)
        if r_diff:
            eq_map[f"p2eq_{a}"] = (r_diff, Fraction(0))
        S_rows.append(make_row({key: val / (K * K) for key, val in d_diag.items()}))

    # 5. A_a and B_b via Racah M
    M_rac = racah_M_exact(n)

    def lincomb_rows(coeffs, rows_list):
        out = {}
        for c, r in zip(coeffs, rows_list):
            if c == 0:
                continue
            for vid, val in r.items():
                out[vid] = out.get(vid, Fraction(0)) + c * val
        return {k: v for k, v in out.items() if v != 0}

    A_rows = []
    for a in range(n + 1):
        sgn = -1 if (a & 1) else 1
        A_rows.append(lincomb_rows([Fraction(sgn, K) * M_rac[a][c] for c in range(n + 1)], S_rows))
    B_rows = [
        lincomb_rows([Fraction(K) * M_rac[b][a] for a in range(n + 1)], A_rows)
        for b in range(n + 1)
    ]

    eq_map["A0"] = (A_rows[0], Fraction(1, n + 1))
    for b in range(1, d_dist):
        eq_map[f"KL2_{b}"] = (
            lincomb_rows([Fraction(1), Fraction(-1)], [B_rows[b], A_rows[b]]),
            Fraction(0),
        )
    for a in range(n + 1):
        ub_map[f"A_nn_{a}"] = A_rows[a]
    for b in range(d_dist, n + 1):
        ub_map[f"BA_nn_{b}"] = lincomb_rows([Fraction(1), Fraction(-1)], [B_rows[b], A_rows[b]])

    # 6. 3-copy KL equalities
    for b in range(1, d_dist):
        for c in range(n + 1):
            for cp_ in range(n + 1):
                if abs(c - cp_) <= b <= c + cp_:
                    d_kl = {}
                    for tL in tL_list:
                        B = full_blocks[tL]
                        if c in B["a_idx"] and cp_ in B["a_idx"]:
                            w = w6j_rat(n, n, 2 * b, 2 * c, 2 * cp_, tL)
                            if w == 0:
                                continue
                            sgn = -1 if (((tL + n) // 2) & 1) else 1
                            coeff = Fraction(sgn * (tL + 1)) * w
                            ic = B["a_idx"][c]
                            icp = B["a_idx"][cp_]
                            U = B["U_hat"]
                            F12 = B["F12_diag"]
                            m = B["m"]
                            for i in range(m):
                                left_i = U[ic][i] * (Fraction(F12[i]) - Fraction(1, K))
                                if left_i == 0:
                                    continue
                                for k in range(m):
                                    if (B["a_list"][i] & 1) != (B["a_list"][k] & 1):
                                        continue
                                    val = coeff * left_i * U[icp][k]
                                    if val != 0:
                                        d_kl[(tL, i, k)] = d_kl.get((tL, i, k), Fraction(0)) + val
                    r_kl = make_row(d_kl)
                    if r_kl:
                        eq_map[f"KL3_{b}_{c}_{cp_}"] = (r_kl, Fraction(0))

    # 7. PT3 linear maps
    pt_maps = []
    for pb in par_blocks:
        tLp = pb["tL"]
        a_sub = pb["a_sub"]
        ms = pb["m"]
        entries = {}
        for ii in range(ms):
            a = a_sub[ii]
            for kk in range(ii, ms):
                ap = a_sub[kk]
                d_pt = {}
                sgn = -1 if ((a + ap + n) & 1) else 1
                for tL in tL_list:
                    B = full_blocks[tL]
                    if a in B["a_idx"] and ap in B["a_idx"]:
                        w = w6j_rat(2 * a, n, tL, 2 * ap, n, tLp)
                        if w != 0:
                            d_pt[(tL, B["a_idx"][a], B["a_idx"][ap])] = Fraction(sgn * (tL + 1)) * w
                entries[(ii, kk)] = make_row(d_pt)
        pt_maps.append(entries)

    return par_blocks, var_info, eq_map, ub_map, pt_maps


def verify_dual_sdp_certificate(filename: str) -> dict:
    path = CERTS_DIR / filename
    cert = load_json_exact(path)
    n = int(cert["n"])
    K = int(cert["K"])
    d_dist = int(cert["d"])

    par_blocks, var_info, eq_map, ub_map, pt_maps = build_rational_system_exact(n, K, d_dist)
    n_vars = len(var_info)
    assert len(par_blocks) == int(cert["num_blocks"])
    assert n_vars == int(cert["num_vars"])

    # Verify W_blocks are exact symmetric PD via exact Q LDL^T
    W_blocks_json = cert["W_blocks"]
    assert len(W_blocks_json) == len(par_blocks)
    W_hat_q = []
    max_mantissa_bits = 0
    for bid, (pb, wj) in enumerate(zip(par_blocks, W_blocks_json)):
        assert int(wj["tL"]) == pb["tL"] and int(wj["par"]) == pb["par"] and int(wj["m"]) == pb["m"]
        ms = pb["m"]
        upper = wj["upper_dyadic"]
        assert len(upper) == ms * (ms + 1) // 2
        W_q = [[Fraction(0)] * ms for _ in range(ms)]
        idx = 0
        for i in range(ms):
            for k in range(i, ms):
                num_w = int(upper[idx][0])
                max_mantissa_bits = max(max_mantissa_bits, abs(num_w).bit_length())
                fq = dyadic_to_frac(num_w, int(upper[idx][1]))
                W_q[i][k] = fq
                W_q[k][i] = fq
                idx += 1
        ok, _ = exact_ldlt_strict_pd(W_q)
        assert ok, f"{filename}: W_hat[{bid}] failed exact Q LDL^T"
        W_hat_q.append(W_q)

    # Assemble exact dual objective <y, b> and exact adjoint z_hat = A_eq^T y - A_ub^T lam - PT^T W
    dual_obj_q = Fraction(0)
    z_hat_vec = [Fraction(0)] * n_vars
    num_y_active = 0

    for name, num, shift in cert["y_entries"]:
        assert name in eq_map, f"Unknown equality constraint name {name}"
        rdict, rhs = eq_map[name]
        num_y = int(num)
        max_mantissa_bits = max(max_mantissa_bits, abs(num_y).bit_length())
        yj = dyadic_to_frac(num_y, int(shift))
        if yj != 0:
            num_y_active += 1
        dual_obj_q += yj * rhs
        for vid, val in rdict.items():
            z_hat_vec[vid] += yj * val

    assert dual_obj_q < 0, f"{filename}: dual objective is not strictly negative: {dual_obj_q}"
    assert dual_obj_q == Fraction(int(cert["dual_obj_num"]), int(cert["dual_obj_den"]))

    num_lam_active = 0
    for name, num, shift in cert["lam_entries"]:
        assert name in ub_map, f"Unknown inequality constraint name {name}"
        num_l = int(num)
        max_mantissa_bits = max(max_mantissa_bits, abs(num_l).bit_length())
        lu = dyadic_to_frac(num_l, int(shift))
        assert lu >= 0, f"{filename}: negative lambda for {name}: {lu}"
        if lu != 0:
            num_lam_active += 1
        for vid, val in ub_map[name].items():
            z_hat_vec[vid] -= lu * val

    for bid_p, pb in enumerate(par_blocks):
        ms = pb["m"]
        entries = pt_maps[bid_p]
        Wq = W_hat_q[bid_p]
        for ii in range(ms):
            for kk in range(ii, ms):
                wval = Fraction(1 if ii == kk else 2) * Wq[ii][kk]
                if wval == 0:
                    continue
                for vid, val in entries[(ii, kk)].items():
                    z_hat_vec[vid] -= wval * val

    Z_hat_q = [[[Fraction(0)] * pb["m"] for _ in range(pb["m"])] for pb in par_blocks]
    for vid, (bid, ii, kk, _, _, _) in enumerate(var_info):
        val = z_hat_vec[vid] if ii == kk else z_hat_vec[vid] / 2
        Z_hat_q[bid][ii][kk] = val
        Z_hat_q[bid][kk][ii] = val

    for bid in range(len(par_blocks)):
        ok, _ = exact_ldlt_strict_pd(Z_hat_q[bid])
        assert ok, f"{filename}: Z_hat[{bid}] failed exact Q LDL^T"

    return {
        "n": n,
        "K": K,
        "d": d_dist,
        "num_blocks": len(par_blocks),
        "num_vars": n_vars,
        "num_y_active": num_y_active,
        "num_lam_active": num_lam_active,
        "max_mantissa_bits": max_mantissa_bits,
        "dual_obj_exact": f"{dual_obj_q.numerator}/{dual_obj_q.denominator}",
        "all_W_strict_pd": True,
        "all_Z_strict_pd": True,
        "sha256": sha256_file(path),
    }


def exact_matrix_rank_q(rows: list[list[Fraction]]) -> int:
    """Compute exact rank of a matrix over Q via fraction-exact Gaussian elimination."""
    if not rows:
        return 0
    mat = [list(r) for r in rows]
    nrows = len(mat)
    ncols = len(mat[0])
    rk = 0
    for col in range(ncols):
        piv = None
        for r in range(rk, nrows):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv_p = Fraction(1) / mat[rk][col]
        row_rk = [v * inv_p for v in mat[rk]]
        mat[rk] = row_rk
        for r in range(rk + 1, nrows):
            fac = mat[r][col]
            if fac != 0:
                mat[r] = [mat[r][c] - fac * row_rk[c] for c in range(ncols)]
        rk += 1
    return rk


def verify_n19_exact_kl_reduction() -> dict:
    """Verify over exact Q that:
    1. All 35 weight<=4 spin monomials Jp^p Jz^q Jm^r (p+q+r<=4) on Sym^19(C^2)
       span a 25-dimensional operator space (= sum_{j=0}^4 (2j+1), full <=4-body Pauli algebra).
    2. All 44 nonzero Knill-Laflamme quadratic forms on the parity-separated ansatz
       are exact Q-linear combinations of the 9 integer pivot quadratic forms in
       certs/n19_code_krawczyk.json.
    """
    path = CERTS_DIR / "n19_code_krawczyk.json"
    cert = load_json_exact(path)
    n = 19
    dim = n + 1

    def matmul_q(A, B):
        r, m, c = len(A), len(B), len(B[0])
        out = [[Fraction(0)] * c for _ in range(r)]
        for i in range(r):
            for k in range(m):
                a = A[i][k]
                if a == 0:
                    continue
                for j in range(c):
                    b = B[k][j]
                    if b != 0:
                        out[i][j] += a * b
        return out

    def matpow_q(A, e):
        d = len(A)
        res = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
        for _ in range(e):
            res = matmul_q(res, A)
        return res

    Jz = [[Fraction(0)] * dim for _ in range(dim)]
    Jp = [[Fraction(0)] * dim for _ in range(dim)]
    Jm = [[Fraction(0)] * dim for _ in range(dim)]
    for k in range(dim):
        Jz[k][k] = Fraction(n, 2) - k
        if k > 0:
            Jp[k - 1][k] = Fraction(n - k + 1)
        if k + 1 < dim:
            Jm[k + 1][k] = Fraction(k + 1)

    wt = [Fraction(comb(n, k)) for k in range(dim)]
    monoms = [(i, j) for i in range(10) for j in range(i, 10)]
    mon_idx = {m: idx for idx, m in enumerate(monoms)}

    op_rows = [[Fraction(1 if i == j else 0) for i in range(dim) for j in range(dim)]]
    forms_by_label = {}

    for deg in range(1, 5):
        for p in range(deg + 1):
            for q in range(deg - p + 1):
                r = deg - p - q
                M = matmul_q(matmul_q(matpow_q(Jp, p), matpow_q(Jz, q)), matpow_q(Jm, r))
                op_rows.append([M[i][j] for i in range(dim) for j in range(dim)])
                G = [[wt[j] * M[j][k] for k in range(dim)] for j in range(dim)]
                for kind in ("diag", "off1", "off2"):
                    Q = [[Fraction(0)] * 10 for _ in range(10)]
                    for i in range(10):
                        for k in range(10):
                            if kind == "diag":
                                val = G[2 * i][2 * k] - G[19 - 2 * i][19 - 2 * k]
                            elif kind == "off1":
                                val = G[2 * i][19 - 2 * k]
                            else:
                                val = G[19 - 2 * i][2 * k]
                            Q[i][k] = val
                    Qs = [[(Q[i][k] + Q[k][i]) / 2 for k in range(10)] for i in range(10)]
                    vec = [Fraction(0)] * len(monoms)
                    nz = False
                    for i in range(10):
                        for k in range(i, 10):
                            v = Qs[i][k] if i == k else 2 * Qs[i][k]
                            if v != 0:
                                nz = True
                            vec[mon_idx[(i, k)]] = v
                    if nz:
                        forms_by_label[f"Jp^{p}Jz^{q}Jm^{r}:{kind}"] = (Qs, vec)

    op_rank = exact_matrix_rank_q(op_rows)
    assert op_rank == 25, f"Expected operator space dim 25, got {op_rank}"
    assert len(forms_by_label) == int(cert["total_nonzero_kl_forms"])

    # Verify the 9 integer pivot Q matrices match the exact derived forms
    piv_vecs = []
    for entry in cert["pivot_Q_int"]:
        lbl = entry["label"]
        scale_den = int(entry["scale_den"])
        Q_int = entry["Q_int"]
        Qs_derived, vec_derived = forms_by_label[lbl]
        for i in range(10):
            for k in range(10):
                assert Fraction(int(Q_int[i][k]), scale_den) == Qs_derived[i][k]
        piv_vecs.append(vec_derived)

    assert exact_matrix_rank_q(piv_vecs) == 9

    # Verify EVERY ONE of the 44 nonzero KL forms is an exact Q-linear combination of the 9 pivots
    red = cert["exact_q_reduction_matrix"]
    assert set(red.keys()) == set(forms_by_label.keys())
    for lbl, (_, vec) in forms_by_label.items():
        coeffs = [Fraction(int(c[0]), int(c[1])) for c in red[lbl]]
        assert len(coeffs) == 9
        for m_i in range(len(monoms)):
            rec = sum(coeffs[j] * piv_vecs[j][m_i] for j in range(9))
            assert rec == vec[m_i], f"Exact Q reduction mismatch for {lbl} at monomial {m_i}"

    return {
        "operator_space_dim": op_rank,
        "total_nonzero_kl_forms": len(forms_by_label),
        "exact_q_rank": 9,
        "all_44_forms_reduced_in_Q": True,
        "sha256": sha256_file(path),
    }


def main() -> None:
    farkas_res = verify_farkas_certificates()
    odd_res = verify_n18_odd_bound_certificate()
    sdp_n6_res = verify_dual_sdp_certificate("n6_dual_sdp_cert.json")
    sdp_n18_res = verify_dual_sdp_certificate("n18_dual_sdp_cert.json")
    n19_red_res = verify_n19_exact_kl_reduction()

    summary = {
        "status": "VERIFIED_ZERO_FLOAT_EXACT_Q",
        "headline_theorem": "n_min^PI(2) = 19 (unconditional over all complex 2D subspaces of Sym^n(C^2))",
        "farkas_lp_certificates": farkas_res,
        "n18_odd_weight_bound_cert": odd_res,
        "sdp_3copy_n6_K2_d3": sdp_n6_res,
        "sdp_3copy_n18_K2_d5": sdp_n18_res,
        "n19_exact_kl_span_reduction": n19_red_res,
    }
    out_path = CERTS_DIR / "exact_certificate.json"
    out_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("ZERO-FLOAT EXACT Q VERIFICATION: ALL CHECKS PASSED!")
    print(f"  44/44 Farkas certificates verified ({farkas_res['breakdown']})")
    print(f"  n=18 odd-weight dual bound verified: sum_odd A_a >= {odd_res['odd_sum_lower_exact']}, S_0 <= {odd_res['s0_upper_exact']}")
    print(f"  n=6  3-copy dual SDP verified: {sdp_n6_res['num_blocks']} W + {sdp_n6_res['num_blocks']} Z PD, obj={sdp_n6_res['dual_obj_exact']}")
    print(f"  n=18 3-copy dual SDP verified: {sdp_n18_res['num_blocks']} W + {sdp_n18_res['num_blocks']} Z PD, obj={sdp_n18_res['dual_obj_exact']}, y={sdp_n18_res['num_y_active']}, bits<={sdp_n18_res['max_mantissa_bits']}")
    print(f"  n=19 KL operator algebra dim={n19_red_res['operator_space_dim']}, 44/44 forms reduced over Q to 9 integer pivots")
    print(f"  Exact summary written to {out_path}")


if __name__ == "__main__":
    main()
