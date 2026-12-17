"""Offline certificate generator for unconditional resolution of n_min^PI(2) = 19.

Uses floating-point LP/SDP solvers (HiGHS, Clarabel) and high-precision Newton
iteration (mpmath) to discover dual certificates and the explicit ((19,2,5))
code anchor, then rounds them into exact rational / integer certificates saved
under certs/.  Verification is performed independently with ZERO floats in
scripts/verify_zero_float.py and with rigorous 90-dps interval arithmetic in
scripts/verify_mpmath_iv.py.
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

import cvxpy as cp
import mpmath as mp
import numpy as np
import scipy.sparse as sp
from scipy.linalg import qr
from scipy.optimize import linprog

REPO_ROOT = Path(__file__).resolve().parent.parent
CERTS_DIR = REPO_ROOT / "certs"
CERTS_DIR.mkdir(parents=True, exist_ok=True)

FACT = [factorial(k) for k in range(140)]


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


def racah_M_exact(n: int) -> list[list[Fraction]]:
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
    return M


def exact_ldlt_pd(mat_q: list[list[Fraction]]) -> tuple[bool, float]:
    m = len(mat_q)
    L = [[Fraction(0)] * m for _ in range(m)]
    D = [Fraction(0)] * m
    for j in range(m):
        s = mat_q[j][j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        if s <= 0:
            return False, float(s)
        D[j] = s
        L[j][j] = Fraction(1)
        for i in range(j + 1, m):
            s2 = mat_q[i][j]
            for k in range(j):
                s2 -= L[i][k] * L[j][k] * D[k]
            L[i][j] = s2 / D[j]
    return True, min(float(x) for x in D)


def round_dyadic_pair(v: float, bits: int) -> tuple[int, int]:
    """Return exact dyadic pair (mantissa, shift) representing mantissa * 2**shift."""
    if v == 0.0:
        return (0, 0)
    m_f, e_f = math.frexp(float(v))
    num = int(round(m_f * (1 << bits)))
    if num == 0:
        return (0, 0)
    shift = e_f - bits
    while (num & 1) == 0:
        num >>= 1
        shift += 1
    return (num, shift)


def dyadic_to_frac(pair: tuple[int, int]) -> Fraction:
    num, shift = pair
    if num == 0:
        return Fraction(0)
    return Fraction(num << shift, 1) if shift >= 0 else Fraction(num, 1 << (-shift))


def build_rational_system(n: int, K: int, d_dist: int):
    """Build exact rationalized 3-copy SU(2) x S_3 primal constraints on parity-split blocks."""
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
        sgn_L = -1 if (((3 * n + tL) // 2) & 1) else 1
        U_hat = [
            [
                Fraction(sgn_L) * w_vec[i] * w6j_rat(n, n, 2 * a_list[i], n, tL, 2 * a_list[k])
                for k in range(m)
            ]
            for i in range(m)
        ]
        F12_diag = [1 if ((n - a) % 2 == 0) else -1 for a in a_list]
        F23_hat = [
            [sum(U_hat[i][r] * F12_diag[r] * U_hat[r][k] for r in range(m)) for k in range(m)]
            for i in range(m)
        ]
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

    eq_rows = []
    ub_rows = []

    # 1. F23 symmetry: (F23_hat X_hat F23_hat^T - X_hat)_{p,q} = 0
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
                    eq_rows.append((f"F23_{tL}_{p}_{q}", r, Fraction(0)))

    # 2. Rank-2 alternating projection P_alt_hat X_hat = 0 (since rank(P) = K = 2 < 3)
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
                        eq_rows.append((f"Palt_{tL}_{p}_{q}", r, Fraction(0)))

    # 3. Trace(X) = K^3
    d_tr = {}
    for tL in tL_list:
        B = full_blocks[tL]
        for i in range(B["m"]):
            d_tr[(tL, i, i)] = Fraction(tL + 1) / B["w"][i]
    eq_rows.append(("trace_K3", make_row(d_tr), Fraction(K**3)))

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
            eq_rows.append((f"p2eq_{a}", r_diff, Fraction(0)))
        S_rows.append(make_row({key: val / (K * K) for key, val in d_diag.items()}))

    # 5. A_a and B_b from Racah M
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

    eq_rows.append(("A0", A_rows[0], Fraction(1, n + 1)))
    for b in range(1, d_dist):
        eq_rows.append(
            (f"KL2_{b}", lincomb_rows([Fraction(1), Fraction(-1)], [B_rows[b], A_rows[b]]), Fraction(0))
        )
    for a in range(n + 1):
        ub_rows.append((f"A_nn_{a}", A_rows[a]))
    for b in range(d_dist, n + 1):
        ub_rows.append(
            (f"BA_nn_{b}", lincomb_rows([Fraction(1), Fraction(-1)], [B_rows[b], A_rows[b]]))
        )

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
                        eq_rows.append((f"KL3_{b}_{c}_{cp_}", r_kl, Fraction(0)))

    # 7. PT3 linear maps per parity block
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

    return tL_list, full_blocks, par_blocks, var_index, var_info, eq_rows, ub_rows, pt_maps


def generate_farkas_certs():
    print("[1/3] Generating 44 exact integer Farkas certificates...")
    cases = []
    for n in range(3, 7):
        cases.append((n, 2, 3, False))
    for n in range(5, 18):
        cases.append((n, 2, 5, False))
    cases.append((18, 2, 5, True))
    for n in range(7, 33):
        cases.append((n, 2, 7, False))

    out = []
    for n, K, d_dist, force_tri in cases:
        M = racah_M_exact(n)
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

        n_eq, n_ge = len(eq_rows_q), len(ge_rows_q)
        A_eq_f = np.array([[float(x) for x in r] for r in eq_rows_q])
        b_eq_f = np.array([float(x) for x in b_eq_q])
        A_ge_f = np.array([[float(x) for x in r] for r in ge_rows_q])

        c_obj = np.zeros(n_eq + n_ge + 1)
        c_obj[-1] = -1.0
        A_ub = np.hstack([-A_eq_f.T, A_ge_f.T, np.ones((n + 1, 1))])
        b_ub = np.zeros(n + 1)
        A_eq_d = np.zeros((1, n_eq + n_ge + 1))
        A_eq_d[0, :n_eq] = b_eq_f
        b_eq_d = np.array([-1.0])
        bounds = [(-1e4, 1e4)] * n_eq + [(0.0, 1e4)] * n_ge + [(-10.0, 10.0)]
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq_d, b_eq=b_eq_d, bounds=bounds, method="highs")
        assert res.success and res.x[-1] > 0
        y_f = res.x[:n_eq]
        u_f = np.maximum(res.x[n_eq : n_eq + n_ge], 0.0)
        found = None
        for D in (10, 100, 1000, 10000, 10**6):
            y_i = [int(round(v * D)) for v in y_f]
            u_i = [max(0, int(round(v * D))) for v in u_f]
            rhs_q = sum(Fraction(y_i[j]) * b_eq_q[j] for j in range(n_eq))
            if rhs_q >= 0:
                continue
            c_q = [
                sum(Fraction(y_i[j]) * eq_rows_q[j][a] for j in range(n_eq))
                - sum(Fraction(u_i[j]) * ge_rows_q[j][a] for j in range(n_ge))
                for a in range(n + 1)
            ]
            if all(x >= 0 for x in c_q):
                g = 0
                for v in y_i + u_i:
                    g = math.gcd(g, abs(v))
                if g > 1:
                    y_i = [v // g for v in y_i]
                    u_i = [v // g for v in u_i]
                    rhs_q = rhs_q / g
                found = {
                    "n": n,
                    "K": K,
                    "d": d_dist,
                    "force_tri": force_tri,
                    "y_eq": y_i,
                    "u_ge": u_i,
                    "rhs_num": rhs_q.numerator,
                    "rhs_den": rhs_q.denominator,
                }
                break
        assert found is not None, f"Failed integer Farkas for n={n}, d={d_dist}"
        out.append(found)
    path = CERTS_DIR / "farkas_certs.json"
    path.write_text(json.dumps({"count": len(out), "certificates": out}, indent=2), encoding="utf-8")
    print(f"  Saved {len(out)} Farkas certificates to {path} ({path.stat().st_size} bytes)")


def generate_dual_sdp_cert(n: int, K: int, d_dist: int, bits: int, filename: str):
    t0 = time.time()
    print(f"[2/3] Generating exact rational 3-copy dual SDP certificate for n={n}, K={K}, d={d_dist} (bits={bits})...")
    tL_list, full_blocks, par_blocks, var_index, var_info, eq_rows, ub_rows, pt_maps = build_rational_system(
        n, K, d_dist
    )
    n_vars = len(var_info)
    scale = np.array(
        [
            math.sqrt(float(par_blocks[bid]["w_sub"][ii])) * math.sqrt(float(par_blocks[bid]["w_sub"][kk]))
            for (bid, ii, kk, _, _, _) in var_info
        ]
    )
    A_eq_norm = np.zeros((len(eq_rows), n_vars))
    row_scales = np.zeros(len(eq_rows))
    b_eq_orig = np.array([float(rhs) for (_, _, rhs) in eq_rows])
    for ridx, (name, rdict, rhs) in enumerate(eq_rows):
        if not rdict:
            continue
        v_tmp = {vid: float(val) * scale[vid] for vid, val in rdict.items()}
        nrm = math.sqrt(sum(x * x for x in v_tmp.values()))
        if nrm > 0.0:
            row_scales[ridx] = nrm
            for vid, x in v_tmp.items():
                A_eq_norm[ridx, vid] = x / nrm
    nz_rows = np.where(row_scales > 0)[0]
    rhs_nz = [idx for idx, (_, _, rhs) in enumerate(eq_rows) if rhs != 0]
    other_nz = [int(i) for i in nz_rows if i not in rhs_nz]
    Q_rhs, _ = np.linalg.qr(A_eq_norm[rhs_nz, :].T, mode="reduced")
    A_rem = A_eq_norm[other_nz, :]
    A_rem_perp = A_rem - (A_rem @ Q_rhs) @ Q_rhs.T
    _, R_qr, piv = qr(A_rem_perp.T, pivoting=True, mode="economic")
    rk_rem = int(np.sum(np.abs(np.diag(R_qr)) > 1e-9))
    sel_eq_idx = list(rhs_nz) + [other_nz[int(piv[j])] for j in range(rk_rem)]
    rk = len(sel_eq_idx)

    pt_scales = []
    for pb in par_blocks:
        tLp = pb["tL"]
        s_vec = np.array(
            [
                math.sqrt(float(Fraction(2 * a + 1) * delta_sq(n, n, 2 * a) / delta_sq(2 * a, n, tLp)))
                for a in pb["a_sub"]
            ]
        )
        pt_scales.append(s_vec)

    y_var = cp.Variable(rk)
    lam_var = cp.Variable(len(ub_rows), nonneg=True)
    tau_var = cp.Variable()
    Z_vars = [cp.Variable((pb["m"], pb["m"]), symmetric=True) for pb in par_blocks]
    W_vars = [cp.Variable((pb["m"], pb["m"]), symmetric=True) for pb in par_blocks]

    z_vecs, w_vecs = [], []
    for bid, pb in enumerate(par_blocks):
        ms = pb["m"]
        rows_m, cols_m, vals_m = [], [], []
        idx = 0
        for ii in range(ms):
            for kk in range(ii, ms):
                if ii == kk:
                    rows_m.append(idx); cols_m.append(ii * ms + ii); vals_m.append(1.0)
                else:
                    rows_m.append(idx); cols_m.append(ii * ms + kk); vals_m.append(1.0)
                    rows_m.append(idx); cols_m.append(kk * ms + ii); vals_m.append(1.0)
                idx += 1
        M_tri = sp.csc_matrix((vals_m, (rows_m, cols_m)), shape=(idx, ms * ms))
        z_vecs.append(M_tri @ cp.vec(Z_vars[bid], order="C"))
        w_vecs.append(M_tri @ cp.vec(W_vars[bid], order="C"))
    z_flat = cp.hstack(z_vecs)
    w_flat = cp.hstack(w_vecs)

    A_sel_T = sp.csc_matrix(A_eq_norm[sel_eq_idx, :].T)
    b_sel_scaled = b_eq_orig[sel_eq_idx] / row_scales[sel_eq_idx]

    G_orth = np.zeros((len(ub_rows), n_vars))
    for u, (_, rdict) in enumerate(ub_rows):
        for vid, val in rdict.items():
            G_orth[u, vid] = float(val) * scale[vid]
    G_orth_T = sp.csc_matrix(G_orth.T)

    P_rows, P_cols, P_vals = [], [], []
    idx_p = 0
    for bid_p, pb in enumerate(par_blocks):
        ms = pb["m"]
        s_pt = pt_scales[bid_p]
        entries = pt_maps[bid_p]
        for ii in range(ms):
            for kk in range(ii, ms):
                rdict = entries[(ii, kk)]
                inv_spt = 1.0 / (s_pt[ii] * s_pt[kk])
                for vid, val in rdict.items():
                    P_rows.append(vid); P_cols.append(idx_p)
                    P_vals.append(float(val) * scale[vid] * inv_spt)
                idx_p += 1
    P_orth_T = sp.csc_matrix((P_vals, (P_rows, P_cols)), shape=(n_vars, n_vars))

    tr_ZW = sum(cp.trace(Z_vars[bid]) + cp.trace(W_vars[bid]) for bid in range(len(par_blocks)))
    cons = [
        A_sel_T @ y_var == z_flat + P_orth_T @ w_flat + G_orth_T @ lam_var,
        b_sel_scaled @ y_var == -1.0,
        tr_ZW <= 1e6,
    ]
    for bid, pb in enumerate(par_blocks):
        ms = pb["m"]
        cons.append(Z_vars[bid] >> tau_var * np.eye(ms))
        cons.append(W_vars[bid] >> tau_var * np.eye(ms))

    prob = cp.Problem(cp.Maximize(tau_var), cons)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-10, tol_gap_rel=1e-10, tol_feas=1e-10)
    assert prob.status in ("optimal", "optimal_inaccurate") and tau_var.value > 0

    y_orig_float = y_var.value / row_scales[sel_eq_idx]
    lam_float = np.maximum(lam_var.value, 0.0)

    y_pairs = [round_dyadic_pair(val, bits) for val in y_orig_float]
    lam_pairs = [round_dyadic_pair(val, bits) for val in lam_float]
    W_pairs = []
    W_hat_q = []
    for bid, pb in enumerate(par_blocks):
        ms = pb["m"]
        inv_s = 1.0 / pt_scales[bid]
        W_h = (inv_s[:, None] * W_vars[bid].value) * inv_s[None, :]
        W_h = 0.5 * (W_h + W_h.T)
        blk_pairs = []
        W_q = [[Fraction(0)] * ms for _ in range(ms)]
        for i in range(ms):
            for k in range(i, ms):
                pr = round_dyadic_pair(W_h[i, k], bits)
                blk_pairs.append(list(pr))
                fq = dyadic_to_frac(pr)
                W_q[i][k] = fq
                W_q[k][i] = fq
        ok, _ = exact_ldlt_pd(W_q)
        assert ok, f"W_hat[{bid}] failed exact LDL^T"
        W_pairs.append({"tL": pb["tL"], "par": pb["par"], "m": ms, "upper_dyadic": blk_pairs})
        W_hat_q.append(W_q)

    y_q = [dyadic_to_frac(pr) for pr in y_pairs]
    lam_q = [dyadic_to_frac(pr) for pr in lam_pairs]
    dual_obj_q = sum(y_q[j] * eq_rows[sel_eq_idx[j]][2] for j in range(rk))
    assert dual_obj_q < 0

    z_hat_vec = [Fraction(0)] * n_vars
    for j, ridx in enumerate(sel_eq_idx):
        yj = y_q[j]
        if yj == 0:
            continue
        for vid, val in eq_rows[ridx][1].items():
            z_hat_vec[vid] += yj * val
    for u, (_, rdict) in enumerate(ub_rows):
        lu = lam_q[u]
        if lu == 0:
            continue
        for vid, val in rdict.items():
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
        ok, _ = exact_ldlt_pd(Z_hat_q[bid])
        assert ok, f"Z_hat[{bid}] failed exact LDL^T"

    payload = {
        "n": n,
        "K": K,
        "d": d_dist,
        "bits": bits,
        "num_blocks": len(par_blocks),
        "num_vars": n_vars,
        "num_selected_eq": rk,
        "num_ub": len(ub_rows),
        "dual_obj_num": dual_obj_q.numerator,
        "dual_obj_den": dual_obj_q.denominator,
        "y_entries": [
            [eq_rows[sel_eq_idx[j]][0], y_pairs[j][0], y_pairs[j][1]]
            for j in range(rk)
            if y_pairs[j][0] != 0
        ],
        "lam_entries": [
            [ub_rows[u][0], lam_pairs[u][0], lam_pairs[u][1]]
            for u in range(len(ub_rows))
            if lam_pairs[u][0] != 0
        ],
        "W_blocks": W_pairs,
    }
    path = CERTS_DIR / filename
    path.write_text(json.dumps(payload, separators=(",", ":")), encoding="utf-8")
    print(
        f"  Saved {filename} ({path.stat().st_size} bytes, exact dual_obj={float(dual_obj_q):.10f}, {time.time()-t0:.2f}s)"
    )


def generate_n19_krawczyk_cert():
    """Generate 90-digit anchor in binomial-rescaled coordinates a_l = c_l / sqrt(C(19,2l)),
    the 9 exact integer pivot quadratic forms, and exact Q-linear reduction of all 44 nonzero
    KL quadratic forms across all 34 non-identity weight<=4 spin monomials."""
    print("[3/3] Generating exact binomial-rescaled ((19, 2, 5)) Krawczyk certificate...")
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

    forms = []
    for deg in range(1, 5):
        for p in range(deg + 1):
            for q in range(deg - p + 1):
                r = deg - p - q
                M = matmul_q(matmul_q(matpow_q(Jp, p), matpow_q(Jz, q)), matpow_q(Jm, r))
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
                        forms.append((f"Jp^{p}Jz^{q}Jm^{r}:{kind}", Qs, vec))

    piv_indices = []
    basis_vecs = []
    basis_cols = []
    for fidx, (lbl, Qs, vec) in enumerate(forms):
        v = list(vec)
        for brow, bcol in zip(basis_vecs, basis_cols):
            fac = v[bcol]
            if fac != 0:
                for c in range(len(v)):
                    v[c] -= fac * brow[c]
        pcol = next((c for c, val in enumerate(v) if val != 0), None)
        if pcol is not None:
            inv_p = Fraction(1) / v[pcol]
            v = [val * inv_p for val in v]
            piv_indices.append(fidx)
            basis_vecs.append(v)
            basis_cols.append(pcol)

    assert len(piv_indices) == 9, f"Expected rank 9, got {len(piv_indices)}"

    P9 = [[forms[pi][2][c] for pi in piv_indices] for c in basis_cols]
    aug = [P9[i] + [Fraction(1 if i == j else 0) for j in range(9)] for i in range(9)]
    for col in range(9):
        prow = next(r for r in range(col, 9) if aug[r][col] != 0)
        aug[col], aug[prow] = aug[prow], aug[col]
        inv_p = Fraction(1) / aug[col][col]
        aug[col] = [x * inv_p for x in aug[col]]
        for r in range(9):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][k] - fac * aug[col][k] for k in range(18)]
    P9_inv = [row[9:] for row in aug]

    reduction_coeffs = {}
    for lbl, _, vec in forms:
        rhs9 = [vec[c] for c in basis_cols]
        coeffs = [sum(P9_inv[i][j] * rhs9[j] for j in range(9)) for i in range(9)]
        for m_i in range(len(monoms)):
            rec = sum(coeffs[j] * forms[piv_indices[j]][2][m_i] for j in range(9))
            assert rec == vec[m_i], f"Reduction failed for {lbl} at monom {m_i}"
        reduction_coeffs[lbl] = [[c.numerator, c.denominator] for c in coeffs]

    mp.mp.dps = 115
    c_init = [
        0.35128794, -0.21142487, 0.3695381, 0.24242392, 0.45468049,
        -0.17821948, -0.02564526, 0.27680858, -0.3966141, -0.40433723,
    ]
    a_init = [mp.mpf(c_init[l]) / mp.sqrt(comb(n, 2 * l)) for l in range(10)]
    u_cur = mp.matrix([a_init[l] / a_init[0] for l in range(1, 10)])

    piv_Q_mp = []
    piv_Q_int = []
    piv_labels = []
    for pi in piv_indices:
        lbl, Qs, _ = forms[pi]
        piv_labels.append(lbl)
        den_lcm = 1
        for i in range(10):
            for k in range(10):
                den_lcm = math.lcm(den_lcm, Qs[i][k].denominator)
        Q_int = [[int(Qs[i][k] * den_lcm) for k in range(10)] for i in range(10)]
        piv_Q_int.append({"label": lbl, "scale_den": den_lcm, "Q_int": Q_int})
        piv_Q_mp.append(mp.matrix([[mp.mpf(Q_int[i][k]) for k in range(10)] for i in range(10)]))

    def eval_FJ(u_vec):
        a = mp.matrix([mp.mpf(1)] + [u_vec[i] for i in range(9)])
        F = mp.zeros(9, 1)
        J = mp.zeros(9, 9)
        for r, Qm in enumerate(piv_Q_mp):
            Qa = Qm * a
            F[r] = (a.T * Qa)[0]
            for k in range(9):
                J[r, k] = 2 * Qa[k + 1]
        return F, J

    for it in range(15):
        F, J = eval_FJ(u_cur)
        if max(abs(F[r]) for r in range(9)) < mp.mpf("1e-100"):
            break
        u_cur = u_cur + mp.lu_solve(J, -F)

    F_fin, J_fin = eval_FJ(u_cur)
    max_res = max(abs(F_fin[r]) for r in range(9))
    assert max_res < mp.mpf("1e-95"), f"Newton failed: {max_res}"
    Y_pt = J_fin ** (-1)

    a0_strs = ["1"] + [mp.nstr(u_cur[i], 90) for i in range(9)]
    a_full = [mp.mpf(1)] + [u_cur[i] for i in range(9)]
    norm_sq = sum(comb(n, 2 * l) * a_full[l] ** 2 for l in range(10))
    norm_val = mp.sqrt(norm_sq)
    c_norm_strs = [mp.nstr(mp.sqrt(comb(n, 2 * l)) * a_full[l] / norm_val, 50) for l in range(10)]

    payload = {
        "n": 19,
        "K": 2,
        "d": 5,
        "total_nonzero_kl_forms": len(forms),
        "exact_q_rank": 9,
        "pivot_labels": piv_labels,
        "pivot_Q_int": piv_Q_int,
        "a0_decimal_90dps": a0_strs,
        "c_normalized_50dps": c_norm_strs,
        "krawczyk_box_radius": "1e-75",
        "preconditioner_Y_90dps": [[mp.nstr(Y_pt[i, k], 90) for k in range(9)] for i in range(9)],
        "exact_q_reduction_matrix": reduction_coeffs,
    }
    path = CERTS_DIR / "n19_code_krawczyk.json"
    path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"  Saved {path} ({path.stat().st_size} bytes, Newton residual={mp.nstr(max_res, 4)})")


if __name__ == "__main__":
    generate_farkas_certs()
    generate_dual_sdp_cert(6, 2, 3, bits=12, filename="n6_dual_sdp_cert.json")
    generate_dual_sdp_cert(18, 2, 5, bits=16, filename="n18_dual_sdp_cert.json")
    generate_n19_krawczyk_cert()
    print("ALL CERTIFICATES GENERATED SUCCESSFULLY!")
