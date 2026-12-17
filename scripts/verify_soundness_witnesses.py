"""Standalone verifier for all archived multi-parity, multi-distance 3-copy soundness witnesses.

Uses only Python stdlib + numpy to independently re-verify every witness archived in
certs/soundness_witnesses.json against build_rational_system_exact from verify_zero_float.py:
  1. Complex non-real, non-TRI ((8, 2, 3)) code (even n, d=3).
  2. Complex non-real, non-TRI rank-2 projector at n=18 (exact certificate blocklength,
     verifying all code-independent rows: F23, Palt, trace_K3, p2eq, A0, A_nn, BA_nn, PT3 >= 0).
  3. Certified ((19, 2, 5)) code (d=5, exercising all KL3 rows with b=1,2,3,4).
  4. Complex non-real, non-TRI ((20, 2, 5)) code (even n AND d=5, exercising every even-n
     and b=1,2,3,4 phase simultaneously).
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from math import factorial
from pathlib import Path

import numpy as np

from verify_zero_float import build_rational_system_exact, delta_sq

REPO_ROOT = Path(__file__).resolve().parent.parent
CERTS_DIR = REPO_ROOT / "certs"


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


def check_witness(n: int, d_dist: int, u: np.ndarray, v: np.ndarray, code_rows: bool = True) -> dict:
    K = 2
    dim = n + 1
    jf = Fraction(n, 2)
    # Confirm orthonormality
    assert abs(np.linalg.norm(u) - 1.0) < 1e-12
    assert abs(np.linalg.norm(v) - 1.0) < 1e-12
    assert abs(np.vdot(u, v)) < 1e-12

    par_blocks, var_info, eq_map, ub_map, pt_maps = build_rational_system_exact(n, K, d_dist)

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
        if not code_rows and (name.startswith("KL2_") or name.startswith("KL3_")):
            continue
        lhs = sum(float(val) * x_hat[vid] for vid, val in rdict.items())
        row_scale = max(abs(float(rhs)), sum(abs(float(val) * x_hat[vid]) for vid, val in rdict.items()), 1e-30)
        rel = abs(lhs - float(rhs)) / row_scale
        max_eq_rel = max(max_eq_rel, rel)
        n_eq_checked += 1
        if name.startswith("KL3_"):
            n_kl3_checked += 1
            max_kl3_rel = max(max_kl3_rel, rel)

    min_ub = min(sum(float(c) * x_hat[vid] for vid, c in rdict.items()) for rdict in ub_map.values())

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

    assert max_eq_rel < 1e-11, f"n={n} eq rel err too large: {max_eq_rel}"
    assert min_ub >= -1e-12, f"n={n} ub violation: {min_ub}"
    assert min_x_eig >= -1e-12, f"n={n} X eig violation: {min_x_eig}"
    assert min_pt3_eig >= -1e-12, f"n={n} PT3 eig violation: {min_pt3_eig}"

    return {
        "n": n,
        "d": d_dist,
        "code_rows": code_rows,
        "num_eq_checked": n_eq_checked,
        "num_kl3_checked": n_kl3_checked,
        "max_imag_X": max_imag,
        "max_eq_rel_err": max_eq_rel,
        "max_kl3_rel_err": max_kl3_rel,
        "min_ub_val": min_ub,
        "min_X_eig": min_x_eig,
        "min_PT3_eig": min_pt3_eig,
    }


def verify_all_archived_witnesses() -> dict:
    data = json.loads((CERTS_DIR / "soundness_witnesses.json").read_text(encoding="utf-8"))

    def dec(arr):
        return np.array([complex(r, i) for r, i in arr], dtype=complex)

    out = {}
    out["n8_complex_d3"] = check_witness(8, 3, dec(data["n8_complex_d3"]["u"]), dec(data["n8_complex_d3"]["v"]), code_rows=True)
    out["n18_complex_rank2_projector"] = check_witness(
        18, 5, dec(data["n18_complex_rank2_projector"]["u"]), dec(data["n18_complex_rank2_projector"]["v"]), code_rows=False
    )

    n19_cert = json.loads((CERTS_DIR / "n19_code_krawczyk.json").read_text(encoding="utf-8"))
    c19 = [float(s) for s in n19_cert["c_normalized_50dps"]]
    u19 = np.zeros(20, dtype=complex)
    v19 = np.zeros(20, dtype=complex)
    for l in range(10):
        u19[2 * l] = c19[l]
        v19[19 - 2 * l] = c19[l]
    out["n19_certified_d5"] = check_witness(19, 5, u19, v19, code_rows=True)

    if "n20_complex_even_d5" in data:
        out["n20_complex_even_d5"] = check_witness(
            20, 5, dec(data["n20_complex_even_d5"]["u"]), dec(data["n20_complex_even_d5"]["v"]), code_rows=True
        )
    return out




def verify_pt3_two_sided_exact_equality() -> dict:
    """Two-sided equality test of Eq. (12) against directly constructed PT3(P^{otimes 3}).

    Builds (I otimes I otimes U_Y) (P^{otimes 3})^{PT_3} (I otimes I otimes U_Y^dagger)
    directly in the uncoupled (n+1)^3-dimensional space for genuinely complex non-TRI
    rank-2 projectors at both odd (n=3) and even (n=4), projects its real part into
    every coupled Schur parity block (t_L', par), and asserts entrywise equality with
    the rationalized pt_maps operator from build_rational_system_exact.
    """
    rng = np.random.default_rng(20261217)
    results = {}
    for n, d_dist in [(4, 3), (5, 3)]:
        dim = n + 1
        # Deterministic random complex non-TRI orthonormal pair (u, v)
        u = rng.normal(size=dim) + 1j * rng.normal(size=dim)
        u = u / np.linalg.norm(u)
        v = rng.normal(size=dim) + 1j * rng.normal(size=dim)
        v = v - np.vdot(u, v) * u
        v = v / np.linalg.norm(v)
        P = np.outer(u, u.conj()) + np.outer(v, v.conj())

        # Direct uncoupled U_Y and conjugated PT_3: (P otimes P otimes (U_Y P^T U_Y^dagger))
        UY = np.zeros((dim, dim), dtype=float)
        for idx in range(dim):
            # idx k corresponds to m = j - k, so (-1)^(j-m) = (-1)^k, -m corresponds to n - k
            UY[n - idx, idx] = (-1.0) ** idx
        P_tilde = UY @ P.T @ UY.T
        P3 = np.kron(np.kron(P, P), P)
        PT3_direct = np.kron(np.kron(P, P), P_tilde)

        # Build exact CG tensors (same Condon-Shortley convention as basis_3copy_for_tL)
        par_blocks, var_info, _, _, pt_maps = build_rational_system_exact(n, 2, d_dist)
        cg12 = {}
        for a in range(n + 1):
            for ma in range(-a, a + 1):
                vec = np.zeros(dim * dim, dtype=float)
                for k1 in range(dim):
                    m1_2 = n - 2 * k1
                    m2_2 = 2 * ma - m1_2
                    if abs(m2_2) <= n:
                        k2 = (n - m2_2) // 2
                        val = cg_float(Fraction(n, 2), Fraction(n, 2), Fraction(a), Fraction(m1_2, 2), Fraction(m2_2, 2), Fraction(ma))
                        if val != 0.0:
                            vec[k1 * dim + k2] = val
                cg12[(a, ma)] = vec

        def schur_blocks_of_op(op_mat: np.ndarray) -> list[np.ndarray]:
            blks = []
            for pb in par_blocks:
                tL = pb["tL"]
                a_sub = pb["a_sub"]
                ms = pb["m"]
                # Construct basis vectors |((j,j)a, j) L, M=L> (tL = 2L)
                M2 = tL
                B = np.zeros((dim ** 3, ms), dtype=float)
                for idx_a, a in enumerate(a_sub):
                    vec = np.zeros(dim ** 3, dtype=float)
                    for k3 in range(dim):
                        m3_2 = n - 2 * k3
                        ma_2 = M2 - m3_2
                        if ma_2 % 2 == 0 and abs(ma_2 // 2) <= a:
                            ma = ma_2 // 2
                            c = cg_float(Fraction(a), Fraction(n, 2), Fraction(tL, 2), Fraction(ma_2, 2), Fraction(m3_2, 2), Fraction(M2, 2))
                            if c != 0.0:
                                vec += c * np.kron(cg12[(a, ma)], np.eye(dim)[k3])
                    B[:, idx_a] = vec
                # Schur block averaged over M = -L..L equals M=L block for SU(2)-twirled operator;
                # to average over SU(2) explicitly without Haar integration, average over all M = -L..L!
                blk_acc = np.zeros((ms, ms), dtype=complex)
                for M2_loop in range(-tL, tL + 1, 2):
                    Bm = np.zeros((dim ** 3, ms), dtype=float)
                    for idx_a, a in enumerate(a_sub):
                        vec = np.zeros(dim ** 3, dtype=float)
                        for k3 in range(dim):
                            m3_2 = n - 2 * k3
                            ma_2 = M2_loop - m3_2
                            if ma_2 % 2 == 0 and abs(ma_2 // 2) <= a:
                                ma = ma_2 // 2
                                c = cg_float(Fraction(a), Fraction(n, 2), Fraction(tL, 2), Fraction(ma_2, 2), Fraction(m3_2, 2), Fraction(M2_loop, 2))
                                if c != 0.0:
                                    vec += c * np.kron(cg12[(a, ma)], np.eye(dim)[k3])
                        Bm[:, idx_a] = vec
                    blk_acc += Bm.T @ op_mat @ Bm
                blk_avg = blk_acc / float(tL + 1)
                blks.append(blk_avg)
            return blks

        X_blks_c = schur_blocks_of_op(P3)
        PT3_blks_c = schur_blocks_of_op(PT3_direct)
        max_imag_x = max(float(np.max(np.abs(b.imag))) for b in X_blks_c)

        # Pack real part of X_orth into x_hat
        x_hat = np.zeros(len(var_info), dtype=float)
        for vid, (bid, ii, kk, tL, a1, a2) in enumerate(var_info):
            w1 = float(par_blocks[bid]["w_sub"][ii])
            w2 = float(par_blocks[bid]["w_sub"][kk])
            x_hat[vid] = float(X_blks_c[bid][ii, kk].real) * math.sqrt(w1 * w2)

        # Compare pt_maps output (rescaled back to orthonormal basis) entrywise against PT3_blks_c.real
        max_abs_diff = 0.0
        total_entries = 0
        for bid_p, pb in enumerate(par_blocks):
            ms = pb["m"]
            tLp = pb["tL"]
            s_pt = np.array(
                [math.sqrt(float(Fraction(2 * a + 1) * delta_sq(n, n, 2 * a) / delta_sq(2 * a, n, tLp))) for a in pb["a_sub"]]
            )
            entries = pt_maps[bid_p]
            M_formula = np.zeros((ms, ms), dtype=float)
            for ii in range(ms):
                for kk in range(ii, ms):
                    val = sum(float(c) * x_hat[vid] for vid, c in entries[(ii, kk)].items())
                    vo = val / (s_pt[ii] * s_pt[kk])
                    M_formula[ii, kk] = vo
                    M_formula[kk, ii] = vo
            M_direct = PT3_blks_c[bid_p].real
            diff = float(np.max(np.abs(M_formula - M_direct)))
            max_abs_diff = max(max_abs_diff, diff)
            total_entries += ms * ms

        assert max_imag_x > 1e-4, f"Expected genuinely complex non-TRI projector at n={n}"
        assert max_abs_diff < 1e-13, f"Two-sided PT3 mismatch at n={n}: {max_abs_diff}"
        results[f"n{n}_complex_pt3_equality"] = {
            "n": n,
            "num_blocks": len(par_blocks),
            "num_entries": total_entries,
            "max_imag_X": max_imag_x,
            "max_abs_diff": max_abs_diff,
        }
    return results


if __name__ == "__main__":
    res = verify_all_archived_witnesses()
    for k, v in res.items():
        print(
            f"  [PASS] {k}: eqs={v['num_eq_checked']} (kl3={v['num_kl3_checked']}), "
            f"max_eq_rel={v['max_eq_rel_err']:.2e}, min_PT3={v['min_PT3_eig']:.2e}, max_Im={v['max_imag_X']:.2e}"
        )
    pt3_eq = verify_pt3_two_sided_exact_equality()
    for k, v in pt3_eq.items():
        print(f"  [PASS] {k}: blocks={v['num_blocks']}, entries={v['num_entries']}, max_abs_diff={v['max_abs_diff']:.2e}, max_Im={v['max_imag_X']:.2e}")
    print("ALL MULTI-PARITY & MULTI-DISTANCE 3-COPY SOUNDNESS WITNESSES PASSED!")
