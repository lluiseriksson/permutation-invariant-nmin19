"""Generate R2 evidence artifacts on OVH:
  1. certs/n18_odd_bound_cert.json   : Exact rational Farkas-type dual proving sum_{odd a} A_a >= 209/1000 at n=18, d=5.
  2. certs/soundness_witnesses.json  : Explicit complex witnesses:
       - ((8, 2, 3)) complex non-real non-TRI code (even n, d=3)
       - n=18 complex non-real non-TRI rank-2 projector (exact n=18 code-independent rows)
       - ((19, 2, 5)) certified code (d=5, exercises KL3 b=1,2,3,4)
       - ((20, 2, 5)) complex non-real non-TRI code (even n AND d=5, exercises ALL even-n & b=1..4 phases!)
  3. certs/ablation_report.json      : Reproducible 4-way ablation at n=18 + n=19 negative control.
"""

from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

import cvxpy as cp
import numpy as np
import scipy.sparse as sp
from scipy.linalg import qr
from scipy.optimize import least_squares, linprog

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))
from verify_zero_float import build_rational_system_exact, delta_sq, racah_M_exact

CERTS_DIR = REPO_ROOT / "certs"


def generate_n18_odd_bound_cert():
    print("[1/3] Generating exact rational dual certificate for sum_{odd a} A_a >= 209/1000 at n=18, d=5...")
    n, K, d_dist = 18, 2, 5
    M = racah_M_exact(n)
    signs = [-1 if (a & 1) else 1 for a in range(n + 1)]
    eq_rows_q = []
    b_eq_q = []
    eq_rows_q.append([Fraction(1 if a == 0 else 0) for a in range(n + 1)])
    b_eq_q.append(Fraction(1, n + 1))
    eq_rows_q.append([Fraction(K) * M[0][a] for a in range(n + 1)])
    b_eq_q.append(Fraction(1, n + 1))
    for b in range(1, d_dist):
        eq_rows_q.append([Fraction(K) * M[b][a] - Fraction(1 if a == b else 0) for a in range(n + 1)])
        b_eq_q.append(Fraction(0))
    ge_rows_q = []
    for b in range(d_dist, n + 1):
        ge_rows_q.append([Fraction(K) * M[b][a] - Fraction(1 if a == b else 0) for a in range(n + 1)])
    for b in range(n + 1):
        ge_rows_q.append([Fraction(K * signs[a]) * M[b][a] for a in range(n + 1)])

    # Dual problem: maximize b_eq^T y subject to A_eq^T y + A_ge^T u <= c_odd, u >= 0
    # Wait: primal min c_odd^T A s.t. A_eq A = b_eq, A_ge A >= 0, A >= 0.
    # Weak duality: if u >= 0 and A_eq^T y + A_ge^T u <= c_odd entrywise, then
    #   c_odd^T A >= (A_eq^T y + A_ge^T u)^T A = b_eq^T y + u^T (A_ge A) >= b_eq^T y!
    c_odd = [Fraction(1 if (a & 1) else 0) for a in range(n + 1)]
    n_eq, n_ge = len(eq_rows_q), len(ge_rows_q)
    A_eq_f = np.array([[float(x) for x in r] for r in eq_rows_q])
    b_eq_f = np.array([float(x) for x in b_eq_q])
    A_ge_f = np.array([[float(x) for x in r] for r in ge_rows_q])
    c_odd_f = np.array([float(x) for x in c_odd])

    c_dual = np.concatenate([-b_eq_f, np.zeros(n_ge)])
    A_ub = np.hstack([A_eq_f.T, A_ge_f.T])
    b_ub = c_odd_f
    bounds = [(-1e4, 1e4)] * n_eq + [(0.0, 1e4)] * n_ge
    res = linprog(c_dual, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    assert res.success and (-res.fun) > 0.209
    y_f = res.x[:n_eq]
    u_f = np.maximum(res.x[n_eq:], 0.0)

    # Round to exact integers over common denominator D, shift y_0 slightly if needed to keep exact <= c_odd!
    found = None
    for D in (1000, 10000, 100000, 10**6):
        y_i = [int(round(v * D)) for v in y_f]
        u_i = [max(0, int(round(v * D))) for v in u_f]
        # Compute max excess over c_odd_a * D: if excess > 0, reduce y_1 (since row 1 is K*M[0][a] = 2/19 > 0 for all a!)
        lhs_q = [
            sum(Fraction(y_i[j], D) * eq_rows_q[j][a] for j in range(n_eq))
            + sum(Fraction(u_i[k], D) * ge_rows_q[k][a] for k in range(n_ge))
            for a in range(n + 1)
        ]
        max_exc = max(lhs_q[a] - c_odd[a] for a in range(n + 1))
        if max_exc > 0:
            # Row 1 has constant entry 2/19 on EVERY a! Subtract ceil(max_exc * 19 / 2 * D) from y_1!
            delta = math.ceil(float(max_exc * Fraction(19, 2) * D)) + 1
            y_i[1] -= delta
            lhs_q = [
                sum(Fraction(y_i[j], D) * eq_rows_q[j][a] for j in range(n_eq))
                + sum(Fraction(u_i[k], D) * ge_rows_q[k][a] for k in range(n_ge))
                for a in range(n + 1)
            ]
        assert all(lhs_q[a] <= c_odd[a] for a in range(n + 1))
        bound_q = sum(Fraction(y_i[j], D) * b_eq_q[j] for j in range(n_eq))
        if bound_q >= Fraction(209, 1000):
            s0_ub_q = Fraction(1, 19) * (1 - 4 * bound_q)
            found = {
                "n": 18,
                "K": 2,
                "d": 5,
                "denom": D,
                "y_eq_num": y_i,
                "u_ge_num": u_i,
                "odd_sum_lower_num": bound_q.numerator,
                "odd_sum_lower_den": bound_q.denominator,
                "s0_upper_num": s0_ub_q.numerator,
                "s0_upper_den": s0_ub_q.denominator,
            }
            print(f"  Certified exact Q bound (D={D}): sum_odd A_a >= {bound_q} = {float(bound_q):.8f}, S_0 <= {s0_ub_q} = {float(s0_ub_q):.8f} < 1/19")
            break
    assert found is not None
    (CERTS_DIR / "n18_odd_bound_cert.json").write_text(json.dumps(found, indent=2) + "\n", encoding="utf-8")


def find_complex_code(n: int, d_dist: int, seed: int = 1234, max_starts: int = 40, parity_support: bool = False):
    """Find a genuinely complex, non-real, non-TRI ((n, 2, d_dist)) PI code via least_squares."""
    dim = n + 1
    j = n / 2.0
    m_vals = np.array([j - k for k in range(dim)])
    Jz = np.diag(m_vals)
    Jp = np.zeros((dim, dim), dtype=complex)
    for k in range(dim - 1):
        m = m_vals[k + 1]
        Jp[k, k + 1] = math.sqrt(j * (j + 1) - m * (m + 1))
    ops = []
    for deg in range(1, d_dist):
        for p in range(deg + 1):
            q = deg - p
            ops.append(np.linalg.matrix_power(Jp, p) @ np.linalg.matrix_power(Jz, q))

    rng = np.random.default_rng(seed)
    ev_idx = list(range(0, dim, 2))
    od_idx = list(range(1, dim, 2))
    n_ev, n_od = len(ev_idx), len(od_idx)

    for attempt in range(max_starts):
        if parity_support:
            x0 = rng.normal(size=2 * (n_ev + n_od))
        else:
            x0 = rng.normal(size=4 * dim)

        def unpack(x):
            if parity_support:
                u = np.zeros(dim, dtype=complex)
                v = np.zeros(dim, dtype=complex)
                u[ev_idx] = x[:n_ev] + 1j * x[n_ev : 2 * n_ev]
                off = 2 * n_ev
                v[od_idx] = x[off : off + n_od] + 1j * x[off + n_od : off + 2 * n_od]
                u /= np.linalg.norm(u)
                v /= np.linalg.norm(v)
                return u, v
            u = x[:dim] + 1j * x[dim : 2 * dim]
            v = x[2 * dim : 3 * dim] + 1j * x[3 * dim : 4 * dim]
            u = u / np.linalg.norm(u)
            v = v - np.vdot(u, v) * u
            v = v / np.linalg.norm(v)
            return u, v

        def res(x):
            u, v = unpack(x)
            out = []
            for M in ops:
                diff = np.vdot(u, M @ u) - np.vdot(v, M @ v)
                c1 = np.vdot(u, M @ v)
                c2 = np.vdot(v, M @ u)
                out.extend([diff.real, diff.imag, c1.real, c1.imag, c2.real, c2.imag])
            return out

        r = least_squares(res, x0, method="trf", ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=800)
        nrm = float(np.linalg.norm(r.fun))
        if nrm < 1e-12:
            u, v = unpack(r.x)
            P = np.outer(u, u.conj()) + np.outer(v, v.conj())
            Uy = np.zeros((dim, dim))
            for k in range(dim):
                Uy[dim - 1 - k, k] = -1.0 if ((dim - 1 - k) & 1) else 1.0
            Ptilde = Uy @ P.T @ Uy.T
            tri_diff = float(np.linalg.norm(P - Ptilde))
            if tri_diff > 1e-2:
                return u, v, nrm, tri_diff
    raise RuntimeError(f"Could not find non-TRI complex (({n}, 2, {d_dist})) code")


def cg_float(j1: Fraction, j2: Fraction, J: Fraction, m1: Fraction, m2: Fraction, M: Fraction) -> float:
    if m1 + m2 != M or abs(m1) > j1 or abs(m2) > j2 or abs(M) > J or J < abs(j1 - j2) or J > j1 + j2:
        return 0.0
    t1 = int(j1 + j2 - J)
    t2 = int(j1 - j2 + J)
    t3 = int(-j1 + j2 + J)
    t4 = int(j1 + j2 + J + 1)
    log_pref = 0.5 * (
        math.log(float(2 * J + 1))
        + math.lgamma(t1 + 1) + math.lgamma(t2 + 1) + math.lgamma(t3 + 1) - math.lgamma(t4 + 1)
        + math.lgamma(int(j1 + m1) + 1) + math.lgamma(int(j1 - m1) + 1)
        + math.lgamma(int(j2 + m2) + 1) + math.lgamma(int(j2 - m2) + 1)
        + math.lgamma(int(J + M) + 1) + math.lgamma(int(J - M) + 1)
    )
    kmin = max(0, int(j2 - J - m1), int(j1 - J + m2))
    kmax = min(int(j1 + j2 - J), int(j1 - m1), int(j2 + m2))
    # Exact Fraction sum inside log-scaled? For n<=20 factorials fit in Python int cleanly!
    pref = math.exp(log_pref)
    s = 0.0
    for k in range(kmin, kmax + 1):
        den = (
            factorial(k)
            * factorial(int(j1 + j2 - J) - k)
            * factorial(int(j1 - m1) - k)
            * factorial(int(j2 + m2) - k)
            * factorial(int(J - j2 + m1) + k)
            * factorial(int(J - j1 - m2) + k)
        )
        term = 1.0 / den
        s = s - term if (k & 1) else s + term
    return pref * s


def test_witness_on_3copy(n: int, d_dist: int, u: np.ndarray, v: np.ndarray, code_only_rows: bool = True) -> dict:
    r"""Project P^{\otimes 3} (where P = |u><u| + |v><v|) onto coupled SU(2) basis,
    take Re(X_orth), scale to x_hat, and verify ALL rows (or code-independent rows if code_only_rows=False)."""
    t0 = time.time()
    K = 2
    dim = n + 1
    jf = Fraction(n, 2)
    key = (n, K, d_dist)
    if key not in _SYS_CACHE:
        _SYS_CACHE[key] = build_rational_system_exact(n, K, d_dist)
    par_blocks, var_info, eq_map, ub_map, pt_maps = _SYS_CACHE[key]

    states = [u, v]
    ov2 = {}
    for a in range(n + 1):
        for ma in range(-a, a + 1):
            s_uv = [0j, 0j, 0j, 0j]
            for i1 in range(dim):
                m1 = jf - i1
                m2 = Fraction(ma) - m1
                i2 = int(jf - m2)
                if 0 <= i2 < dim:
                    c2 = cg_float(jf, jf, Fraction(a), m1, m2, Fraction(ma))
                    if c2 != 0.0:
                        u1, v1 = u[i1], v[i1]
                        u2, v2 = u[i2], v[i2]
                        s_uv[0] += c2 * u1 * u2
                        s_uv[1] += c2 * u1 * v2
                        s_uv[2] += c2 * v1 * u2
                        s_uv[3] += c2 * v1 * v2
            ov2[(a, ma)] = s_uv

    X_orth_real = {}
    max_imag = 0.0
    min_x_eig = 1e99
    for bid, pb in enumerate(par_blocks):
        tL = pb["tL"]
        L = Fraction(tL, 2)
        a_sub = pb["a_sub"]
        ms = pb["m"]
        acc = np.zeros((ms, ms), dtype=complex)
        for tM in range(-tL, tL + 1, 2):
            M = Fraction(tM, 2)
            O = np.zeros((ms, 8), dtype=complex)
            for ii, a in enumerate(a_sub):
                for i3 in range(dim):
                    m3 = jf - i3
                    ma = M - m3
                    if abs(ma) <= a and ma.denominator == 1:
                        c3 = cg_float(Fraction(a), jf, L, ma, m3, M)
                        if c3 == 0.0:
                            continue
                        o2 = ov2[(a, int(ma))]
                        u3, v3 = u[i3], v[i3]
                        O[ii, 0] += c3 * o2[0] * u3
                        O[ii, 1] += c3 * o2[0] * v3
                        O[ii, 2] += c3 * o2[1] * u3
                        O[ii, 3] += c3 * o2[1] * v3
                        O[ii, 4] += c3 * o2[2] * u3
                        O[ii, 5] += c3 * o2[2] * v3
                        O[ii, 6] += c3 * o2[3] * u3
                        O[ii, 7] += c3 * o2[3] * v3
            acc += O @ O.conj().T
        acc /= (tL + 1)
        max_imag = max(max_imag, float(np.max(np.abs(acc.imag))))
        A_re = 0.5 * (acc.real + acc.real.T)
        min_x_eig = min(min_x_eig, float(np.min(np.linalg.eigvalsh(A_re))))
        X_orth_real[bid] = A_re

    x_hat = np.zeros(len(var_info), dtype=float)
    for vid, (bid, ii, kk, _, _, _) in enumerate(var_info):
        pb = par_blocks[bid]
        s_ik = math.sqrt(float(pb["w_sub"][ii])) * math.sqrt(float(pb["w_sub"][kk]))
        x_hat[vid] = s_ik * X_orth_real[bid][ii, kk]

    max_eq_rel = 0.0
    max_kl3_rel = 0.0
    n_eq_checked = 0
    n_kl3_checked = 0
    for name, (rdict, rhs) in eq_map.items():
        if not code_only_rows and (name.startswith("KL2_") or name.startswith("KL3_")):
            continue
        lhs = sum(float(val) * x_hat[vid] for vid, val in rdict.items())
        # Normalize residual by L1 row scale so tiny w_i scales are measured relatively!
        row_scale = max(abs(float(rhs)), sum(abs(float(val) * x_hat[vid]) for vid, val in rdict.items()), 1e-30)
        rel = abs(lhs - float(rhs)) / row_scale
        if rel > max_eq_rel:
            max_eq_rel = rel
        n_eq_checked += 1
        if name.startswith("KL3_"):
            n_kl3_checked += 1
            if rel > max_kl3_rel:
                max_kl3_rel = rel

    min_ub = 1e99
    for name, rdict in ub_map.items():
        val = sum(float(c) * x_hat[vid] for vid, c in rdict.items())
        min_ub = min(min_ub, val)

    min_pt3_eig = 1e99
    for bid_p, pb in enumerate(par_blocks):
        ms = pb["m"]
        tLp = pb["tL"]
        s_pt = np.array([math.sqrt(float(Fraction(2 * a + 1) * delta_sq(n, n, 2 * a) / delta_sq(2 * a, n, tLp))) for a in pb["a_sub"]])
        M_pt = np.zeros((ms, ms))
        entries = pt_maps[bid_p]
        for ii in range(ms):
            for kk in range(ii, ms):
                val = sum(float(c) * x_hat[vid] for vid, c in entries[(ii, kk)].items())
                vo = val / (s_pt[ii] * s_pt[kk])
                M_pt[ii, kk] = vo
                M_pt[kk, ii] = vo
        min_pt3_eig = min(min_pt3_eig, float(np.min(np.linalg.eigvalsh(M_pt))))

    return {
        "n": n,
        "d": d_dist,
        "code_rows_included": code_only_rows,
        "num_blocks": len(par_blocks),
        "num_eq_checked": n_eq_checked,
        "num_kl3_checked": n_kl3_checked,
        "max_imag_X": max_imag,
        "max_eq_rel_err": max_eq_rel,
        "max_kl3_rel_err": max_kl3_rel,
        "min_ub_val": min_ub,
        "min_X_eig": min_x_eig,
        "min_PT3_eig": min_pt3_eig,
        "elapsed_s": round(time.time() - t0, 2),
    }


def generate_soundness_witnesses():
    print("[2/3] Generating & verifying comprehensive multi-parity / multi-distance soundness witnesses...")
    # 1. Complex non-real non-TRI ((8, 2, 3))
    u8, v8, kl8, tri8 = find_complex_code(8, 3, seed=1234)
    res8 = test_witness_on_3copy(8, 3, u8, v8, code_only_rows=True)
    print(f"  ((8,2,3)) complex non-TRI: eq_rel={res8['max_eq_rel_err']:.2e}, kl3_rel={res8['max_kl3_rel_err']:.2e}, min_PT3={res8['min_PT3_eig']:.2e}, max_Im={res8['max_imag_X']:.2e}")

    # 2. Random complex non-real non-TRI rank-2 projector at n=18 itself (exact certificate length!)
    rng = np.random.default_rng(20261216)
    u18 = rng.normal(size=19) + 1j * rng.normal(size=19)
    v18 = rng.normal(size=19) + 1j * rng.normal(size=19)
    u18 /= np.linalg.norm(u18)
    v18 -= np.vdot(u18, v18) * u18
    v18 /= np.linalg.norm(v18)
    res18 = test_witness_on_3copy(18, 5, u18, v18, code_only_rows=False)
    print(f"  n=18 complex rank-2 projector (all code-indep rows): eq_rel={res18['max_eq_rel_err']:.2e}, min_PT3={res18['min_PT3_eig']:.2e}, max_Im={res18['max_imag_X']:.2e}")

    # 3. Certified ((19, 2, 5)) code plugged into build_rational_system_exact(19, 2, 5)!
    n19_cert = json.loads((CERTS_DIR / "n19_code_krawczyk.json").read_text())
    c19 = [float(s) for s in n19_cert["c_normalized_50dps"]]
    u19 = np.zeros(20, dtype=complex)
    v19 = np.zeros(20, dtype=complex)
    for l in range(10):
        u19[2 * l] = c19[l]
        v19[19 - 2 * l] = c19[l]
    res19 = test_witness_on_3copy(19, 5, u19, v19, code_only_rows=True)
    print(f"  ((19,2,5)) certified code (b=1..4): eq_rel={res19['max_eq_rel_err']:.2e}, kl3_rel={res19['max_kl3_rel_err']:.2e}, min_PT3={res19['min_PT3_eig']:.2e}")

    # 4. Complex non-real non-TRI ((20, 2, 5)) code (EVEN n AND d=5!)
    u20, v20, kl20, tri20 = find_complex_code(20, 5, seed=77, max_starts=30, parity_support=True)
    res20 = test_witness_on_3copy(20, 5, u20, v20, code_only_rows=True)
    print(f"  ((20,2,5)) complex non-TRI even-n d=5: eq_rel={res20['max_eq_rel_err']:.2e}, kl3_rel={res20['max_kl3_rel_err']:.2e}, min_PT3={res20['min_PT3_eig']:.2e}, max_Im={res20['max_imag_X']:.2e}")

    def enc_vec(z):
        return [[float(x.real), float(x.imag)] for x in z]

    out = {
        "n8_complex_d3": {"u": enc_vec(u8), "v": enc_vec(v8), "kl_norm": kl8, "tri_diff": tri8, "metrics": res8},
        "n18_complex_rank2_projector": {"u": enc_vec(u18), "v": enc_vec(v18), "metrics": res18},
        "n19_certified_d5": {"metrics": res19},
        "n20_complex_even_d5": {"u": enc_vec(u20), "v": enc_vec(v20), "kl_norm": kl20, "tri_diff": tri20, "metrics": res20},
    }
    (CERTS_DIR / "soundness_witnesses.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")


_SYS_CACHE = {}
def solve_ablation_case(n: int, K: int, d_dist: int, use_pt3: bool, use_kl3: bool) -> dict:
    t0 = time.time()
    key = (n, K, d_dist)
    if key not in _SYS_CACHE:
        _SYS_CACHE[key] = build_rational_system_exact(n, K, d_dist)
    par_blocks, var_info, eq_map, ub_map, pt_maps = _SYS_CACHE[key]
    n_vars = len(var_info)
    eq_rows = [(name, rd, rhs) for name, (rd, rhs) in eq_map.items() if use_kl3 or not name.startswith("KL3_")]
    ub_rows = list(ub_map.items())
    scale = np.array([
        math.sqrt(float(par_blocks[bid]["w_sub"][ii])) * math.sqrt(float(par_blocks[bid]["w_sub"][kk]))
        for (bid, ii, kk, _, _, _) in var_info
    ])
    A_eq_norm = np.zeros((len(eq_rows), n_vars))
    row_scales = np.zeros(len(eq_rows))
    b_eq_orig = np.array([float(rhs) for (_, _, rhs) in eq_rows])
    for ridx, (_, rdict, _) in enumerate(eq_rows):
        if not rdict: continue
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

    # Solve primal feasibility maximizing minimum eigenvalue slack s_min (X_b >> s_min I, PT3_b >> s_min I)
    X_vars = [cp.Variable((pb["m"], pb["m"]), symmetric=True) for pb in par_blocks]
    s_var = cp.Variable()
    x_entries = []
    for bid, pb in enumerate(par_blocks):
        ms = pb["m"]
        rows_m, cols_m, vals_m = [], [], []
        idx = 0
        for ii in range(ms):
            for kk in range(ii, ms):
                rows_m.append(idx); cols_m.append(ii * ms + kk); vals_m.append(1.0); idx += 1
        M_ext = sp.csc_matrix((vals_m, (rows_m, cols_m)), shape=(idx, ms * ms))
        x_entries.append(M_ext @ cp.vec(X_vars[bid], order="C"))
    x_orth = cp.hstack(x_entries)

    A_sel = sp.csc_matrix(A_eq_norm[sel_eq_idx, :])
    b_sel = b_eq_orig[sel_eq_idx] / row_scales[sel_eq_idx]
    G_orth = np.zeros((len(ub_rows), n_vars))
    for u, (_, rdict) in enumerate(ub_rows):
        for vid, val in rdict.items():
            G_orth[u, vid] = float(val) * scale[vid]

    cons = [A_sel @ x_orth == b_sel, sp.csc_matrix(G_orth) @ x_orth >= 0]
    for bid, pb in enumerate(par_blocks):
        cons.append(X_vars[bid] >> s_var * np.eye(pb["m"]))

    if use_pt3:
        for bid_p, pb in enumerate(par_blocks):
            ms = pb["m"]; tLp = pb["tL"]
            s_pt = np.array([math.sqrt(float(Fraction(2 * a + 1) * delta_sq(n, n, 2 * a) / delta_sq(2 * a, n, tLp))) for a in pb["a_sub"]])
            entries = pt_maps[bid_p]
            # Build sparse map x_orth -> vec(PT3_orth)
            pr, pc, pv = [], [], []
            for ii in range(ms):
                for kk in range(ii, ms):
                    inv_s = 1.0 / (s_pt[ii] * s_pt[kk])
                    for vid, val in entries[(ii, kk)].items():
                        c_val = float(val) * scale[vid] * inv_s
                        pr.append(ii * ms + kk); pc.append(vid); pv.append(c_val)
                        if ii != kk:
                            pr.append(kk * ms + ii); pc.append(vid); pv.append(c_val)
            P_mat = sp.csc_matrix((pv, (pr, pc)), shape=(ms * ms, n_vars))
            PT_blk = cp.reshape(P_mat @ x_orth, (ms, ms), order="C")
            cons.append(PT_blk >> s_var * np.eye(ms))

    # Bound s_var <= 1 to prevent unboundedness
    cons.append(s_var <= 1.0)
    prob = cp.Problem(cp.Maximize(s_var), cons)
    try:
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8, max_iter=500)
    except Exception:
        prob.solve(solver=cp.SCS, eps=1e-7, max_iters=20000)
    s_val = None if s_var.value is None else float(s_var.value)
    return {
        "n": n, "K": K, "d": d_dist, "use_pt3": use_pt3, "use_kl3": use_kl3,
        "status": prob.status, "primal_max_min_eig": s_val,
        "feasible": bool(s_val is not None and s_val >= -1e-7),
        "elapsed_s": round(time.time() - t0, 2),
    }


def generate_ablation_report():
    print("[3/3] Running reproducible 4-way ablation at n=18 + n=19 negative control...")
    rows = [
        solve_ablation_case(18, 2, 5, use_pt3=False, use_kl3=False),
        solve_ablation_case(18, 2, 5, use_pt3=True, use_kl3=False),
        solve_ablation_case(18, 2, 5, use_pt3=False, use_kl3=True),
        solve_ablation_case(18, 2, 5, use_pt3=True, use_kl3=True),
        solve_ablation_case(19, 2, 5, use_pt3=True, use_kl3=True),
        solve_ablation_case(6, 2, 3, use_pt3=True, use_kl3=True),
    ]
    for r in rows:
        print(f"  n={r['n']} d={r['d']} pt3={r['use_pt3']} kl3={r['use_kl3']}: status={r['status']}, max_min_eig={r['primal_max_min_eig']}")
    (CERTS_DIR / "ablation_report.json").write_text(json.dumps({"ablation": rows}, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    generate_n18_odd_bound_cert()
    generate_soundness_witnesses()
    generate_ablation_report()
    print("ALL R2 EVIDENCE ARTIFACTS GENERATED!")
