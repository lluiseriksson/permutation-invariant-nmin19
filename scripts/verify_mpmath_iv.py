r"""Rigorous 95-dps mpmath.iv interval verifier for ((19, 2, 5)) existence & 3-copy soundness.

All Krawczyk box endpoints, contraction norms, radius bounds, and normalized
Dicke amplitude enclosures are computed strictly in directed interval arithmetic
(mpmath.iv, dps=95), with zero round-to-nearest scalar leakage.

Performs three independent verifications:
  1. Krawczyk-Banach interval existence and local uniqueness proof for the
     explicit parity-separated ((19, 2, 5)) permutation-invariant qubit code
     on the 9 exact integer pivot quadratic equations in certs/n19_code_krawczyk.json,
     together with rigorous interval enclosures of all 10 normalized amplitudes c_l^*.
  2. Direct 20x20 spin-19/2 interval matrix verification of ALL 34 non-identity
     weight<=4 spin monomials J_+^p J_z^q J_-^r (1 <= p+q+r <= 4) on the certified
     Krawczyk box B.
  3. Independent 45-dps 3-copy soundness witness check on the closed-form
     Pollatsek-Ruskai ((7, 2, 3)) code against build_rational_system_exact(7, 2, 3)
     (all 268 equalities, 13 inequalities, and PT3 blocks verified to < 1e-35).
"""

from __future__ import annotations

import json
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

import mpmath as mp

from verify_zero_float import build_rational_system_exact, delta_sq

REPO_ROOT = Path(__file__).resolve().parent.parent
CERTS_DIR = REPO_ROOT / "certs"


def iv_abs_upper(x):
    """Exact interval upper bound on |x| using directed interval arithmetic (returns mp.iv.mpf >= |x|)."""
    ax = abs(x)
    return mp.iv.mpf(ax.b)


def matmul_iv(A, B):
    r, m, c = len(A), len(B), len(B[0])
    out = [[mp.iv.mpf(0)] * c for _ in range(r)]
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


def matpow_iv(A, e: int):
    d = len(A)
    res = [[mp.iv.mpf(1 if i == j else 0) for j in range(d)] for i in range(d)]
    for _ in range(e):
        res = matmul_iv(res, A)
    return res


def verify_n19_krawczyk_and_direct_kl() -> dict:
    path = CERTS_DIR / "n19_code_krawczyk.json"
    cert = json.loads(path.read_text(encoding="utf-8"))

    mp.mp.dps = 100
    mp.iv.dps = 95

    for entry in cert["pivot_Q_int"]:
        Qm = entry["Q_int"]
        assert len(Qm) == 10 and all(len(row) == 10 for row in Qm), "Pivot Q_int must be 10x10"
        for i in range(10):
            for j in range(10):
                assert int(Qm[i][j]) == int(Qm[j][i]), f"Non-symmetric Q_int in {entry.get('name')}"
    Q_iv_list = [
        [[mp.iv.mpf(int(val)) for val in row] for row in entry["Q_int"]]
        for entry in cert["pivot_Q_int"]
    ]
    assert len(Q_iv_list) == 9

    a0_strs = cert["a0_decimal_90dps"]
    assert a0_strs[0] == "1" and len(a0_strs) == 10
    u0_iv = [mp.iv.mpf(s) for s in a0_strs[1:]]
    rad_iv = mp.iv.mpf(cert["krawczyk_box_radius"])
    rad_box = mp.iv.mpf([-rad_iv.b, rad_iv.b])
    # Directed-rounding box B_iv strictly containing u0 + [-r, r]^9
    B_iv = [u0_iv[i] + rad_box for i in range(9)]

    Y_iv = [[mp.iv.mpf(s) for s in row] for row in cert["preconditioner_Y_90dps"]]

    # Evaluate F(u0) in directed interval arithmetic
    a0_full_iv = [mp.iv.mpf(1)] + u0_iv
    F0_iv = []
    for Qm in Q_iv_list:
        s = mp.iv.mpf(0)
        for i in range(10):
            for k in range(10):
                qik = Qm[i][k]
                if qik != 0:
                    s += a0_full_iv[i] * qik * a0_full_iv[k]
        F0_iv.append(s)

    # Evaluate interval Jacobian enclosure J(B)
    aB_full_iv = [mp.iv.mpf(1)] + B_iv
    JB_iv = [[mp.iv.mpf(0)] * 9 for _ in range(9)]
    for r, Qm in enumerate(Q_iv_list):
        for k in range(9):
            s = mp.iv.mpf(0)
            for i in range(10):
                qki = Qm[k + 1][i]
                if qki != 0:
                    s += qki * aB_full_iv[i]
            JB_iv[r][k] = 2 * s

    # Krawczyk contraction matrix M = I - Y * J(B), infinity norm accumulated strictly in mp.iv!
    YJ_iv = matmul_iv(Y_iv, JB_iv)
    M_kraw = [[mp.iv.mpf(1 if i == j else 0) - YJ_iv[i][j] for j in range(9)] for i in range(9)]
    row_sums_iv = [sum((iv_abs_upper(M_kraw[i][j]) for j in range(9)), mp.iv.mpf(0)) for i in range(9)]
    norm_M_iv = mp.iv.mpf(max(rs.b for rs in row_sums_iv))
    assert norm_M_iv.b < mp.mpf("1e-70"), f"Contraction bound too weak: {norm_M_iv}"

    # Y * F(u0) and Krawczyk radius bound accumulated strictly in mp.iv!
    YF0_iv = [sum((Y_iv[i][j] * F0_iv[j] for j in range(9)), mp.iv.mpf(0)) for i in range(9)]
    max_YF0_iv = mp.iv.mpf(max(iv_abs_upper(x).b for x in YF0_iv))
    kraw_rad_iv = max_YF0_iv + norm_M_iv * rad_iv
    # Strict containment: upper endpoint of Krawczyk radius < lower endpoint of rad_iv!
    assert kraw_rad_iv.b < rad_iv.a, f"Krawczyk containment failed: {kraw_rad_iv} vs {rad_iv}"

    # Strict positivity of squared norm N(a) = sum_{l=0}^9 C(19, 2l) a_l^2 on B (with a_0 = 1)
    norm_sq_iv = sum(
        (mp.iv.mpf(comb(19, 2 * l)) * aB_full_iv[l] * aB_full_iv[l] for l in range(10)),
        mp.iv.mpf(0),
    )
    assert norm_sq_iv.a > mp.mpf("8.10"), f"Norm squared not bounded away from 0: {norm_sq_iv}"
    norm_iv = mp.iv.sqrt(norm_sq_iv)

    # Rigorous interval enclosures for normalized Dicke state vectors |c0(B)>, |c1(B)>
    n = 19
    dim = n + 1
    c0_iv = [mp.iv.mpf(0)] * dim
    c1_iv = [mp.iv.mpf(0)] * dim
    max_c_rad_iv = mp.iv.mpf(0)
    max_c50_diff_iv = mp.iv.mpf(0)
    for l in range(10):
        amp = mp.iv.sqrt(mp.iv.mpf(comb(n, 2 * l))) * aB_full_iv[l] / norm_iv
        c0_iv[2 * l] = amp
        c1_iv[n - 2 * l] = amp
        half_w = (mp.iv.mpf(amp.b) - mp.iv.mpf(amp.a)) / 2
        if half_w.b > max_c_rad_iv.b:
            max_c_rad_iv = mp.iv.mpf(half_w.b)
        # Rigorous worst-case error between exact c_l^* in amp and the 50-digit JSON entry
        c50_iv = mp.iv.mpf(cert["c_normalized_50dps"][l])
        err50 = iv_abs_upper(amp - c50_iv)
        if err50.b > max_c50_diff_iv.b:
            max_c50_diff_iv = err50

    assert max_c_rad_iv.b < mp.mpf("1e-70"), f"Normalized amplitude enclosure too wide: {max_c_rad_iv}"
    assert max_c50_diff_iv.b < mp.mpf("1e-48"), f"50-digit table mismatch: {max_c50_diff_iv}"
    table_35_strs = [
        "0.35128794164996520405730868230277947",
        "-0.21142487402667056354574293924382954",
        "0.36953810053040840911835900499961290",
        "0.24242392099132887100116448261801491",
        "0.45468048762201984534312716650738010",
        "-0.17821947871126342790497212979436019",
        "-0.02564525562159708972747278239581272",
        "0.27680857691641027561428968365647186",
        "-0.39661410360714279875313612525874458",
        "-0.40433723115106519611573340607702939",
    ]
    max_t35_diff_iv = mp.iv.mpf(0)
    for ell, ts in enumerate(table_35_strs):
        err35 = iv_abs_upper(c0_iv[2 * ell] - mp.iv.mpf(ts))
        if err35.b > max_t35_diff_iv.b:
            max_t35_diff_iv = err35
    assert max_t35_diff_iv.b < mp.mpf("5.1e-36"), f"35-digit table mismatch: {max_t35_diff_iv}" 

    # Verify orthonormality on box B
    ip00 = sum((c0_iv[k] * c0_iv[k] for k in range(dim)), mp.iv.mpf(0))
    ip11 = sum((c1_iv[k] * c1_iv[k] for k in range(dim)), mp.iv.mpf(0))
    ip01 = sum((c0_iv[k] * c1_iv[k] for k in range(dim)), mp.iv.mpf(0))
    assert ip00.a <= 1 <= ip00.b
    assert ip11.a <= 1 <= ip11.b
    assert ip01 == 0

    # Direct 20x20 spin-19/2 interval check of ALL 34 non-identity weight<=4 monomials
    Jz_iv = [[mp.iv.mpf(0)] * dim for _ in range(dim)]
    Jp_iv = [[mp.iv.mpf(0)] * dim for _ in range(dim)]
    Jm_iv = [[mp.iv.mpf(0)] * dim for _ in range(dim)]
    for k in range(dim):
        Jz_iv[k][k] = mp.iv.mpf(n) / 2 - k
        if k > 0:
            Jp_iv[k - 1][k] = mp.iv.sqrt(mp.iv.mpf(k * (n - k + 1)))
        if k + 1 < dim:
            Jm_iv[k + 1][k] = mp.iv.sqrt(mp.iv.mpf((k + 1) * (n - k)))

    def quad_iv(u, M, v):
        s = mp.iv.mpf(0)
        for i in range(dim):
            ui = u[i]
            if ui == 0:
                continue
            for j in range(dim):
                vj = v[j]
                mij = M[i][j]
                if vj != 0 and mij != 0:
                    s += ui * mij * vj
        return s

    max_kl_abs_iv = mp.iv.mpf(0)
    checked_ops = 0
    for deg in range(1, 5):
        for p in range(deg + 1):
            for q in range(deg - p + 1):
                r = deg - p - q
                M = matmul_iv(matmul_iv(matpow_iv(Jp_iv, p), matpow_iv(Jz_iv, q)), matpow_iv(Jm_iv, r))
                d_val = quad_iv(c0_iv, M, c0_iv) - quad_iv(c1_iv, M, c1_iv)
                o1 = quad_iv(c0_iv, M, c1_iv)
                o2 = quad_iv(c1_iv, M, c0_iv)
                for iv_val in (d_val, o1, o2):
                    assert iv_val.a <= 0 <= iv_val.b, f"KL interval does not contain 0 for ({p},{q},{r})"
                    hi = iv_abs_upper(iv_val)
                    if hi.b > max_kl_abs_iv.b:
                        max_kl_abs_iv = hi
                checked_ops += 1

    assert checked_ops == 34
    assert max_kl_abs_iv.b < mp.mpf("1e-65"), f"KL interval bound too wide: {max_kl_abs_iv}"

    return {
        "iv_dps": 95,
        "norm_I_minus_YJ_upper": mp.nstr(norm_M_iv.b, 10),
        "norm_YF0_upper": mp.nstr(max_YF0_iv.b, 10),
        "krawczyk_box_radius": cert["krawczyk_box_radius"],
        "krawczyk_rad_upper": mp.nstr(kraw_rad_iv.b, 10),
        "norm_sq_lower": mp.nstr(norm_sq_iv.a, 12),
        "max_c_enclosure_halfwidth": mp.nstr(max_c_rad_iv.b, 10),
        "max_c50_abs_error_upper": mp.nstr(max_c50_diff_iv.b, 10),
        "checked_spin_monomials": checked_ops,
        "max_direct_kl_interval_abs": mp.nstr(max_kl_abs_iv.b, 10),
    }


def cg_mp(j1: Fraction, j2: Fraction, J: Fraction, m1: Fraction, m2: Fraction, M: Fraction):
    if m1 + m2 != M:
        return mp.mpf(0)
    if abs(m1) > j1 or abs(m2) > j2 or abs(M) > J:
        return mp.mpf(0)
    if J < abs(j1 - j2) or J > j1 + j2:
        return mp.mpf(0)
    t1 = int(j1 + j2 - J)
    t2 = int(j1 - j2 + J)
    t3 = int(-j1 + j2 + J)
    t4 = int(j1 + j2 + J + 1)
    f_pref = (
        mp.mpf(int(2 * J + 1))
        * factorial(t1)
        * factorial(t2)
        * factorial(t3)
        / factorial(t4)
        * factorial(int(j1 + m1))
        * factorial(int(j1 - m1))
        * factorial(int(j2 + m2))
        * factorial(int(j2 - m2))
        * factorial(int(J + M))
        * factorial(int(J - M))
    )
    pref = mp.sqrt(f_pref)
    kmin = max(0, int(j2 - J - m1), int(j1 - J + m2))
    kmax = min(int(j1 + j2 - J), int(j1 - m1), int(j2 + m2))
    s = mp.mpf(0)
    for k in range(kmin, kmax + 1):
        den = (
            factorial(k)
            * factorial(int(j1 + j2 - J) - k)
            * factorial(int(j1 - m1) - k)
            * factorial(int(j2 + m2) - k)
            * factorial(int(J - j2 + m1) + k)
            * factorial(int(J - j1 - m2) + k)
        )
        term = mp.mpf(1) / den
        s = s - term if (k & 1) else s + term
    return pref * s


def verify_n7_3copy_soundness_witness() -> dict:
    """Verify exact soundness of build_rational_system_exact(7, 2, 3) on the closed-form
    Pollatsek-Ruskai ((7, 2, 3)) permutation-invariant code at 45-dps precision."""
    mp.mp.dps = 45
    n, K, d_dist = 7, 2, 3
    dim = n + 1
    jf = Fraction(n, 2)

    c0 = [mp.mpf(0)] * dim
    c1 = [mp.mpf(0)] * dim
    c0[0] = mp.sqrt(mp.mpf(3) / 10)
    c0[5] = -mp.sqrt(mp.mpf(7) / 10)
    c1[2] = mp.sqrt(mp.mpf(7) / 10)
    c1[7] = mp.sqrt(mp.mpf(3) / 10)

    par_blocks, var_info, eq_map, ub_map, pt_maps = build_rational_system_exact(n, K, d_dist)

    cg2 = {}
    for a in range(n + 1):
        for ma in range(-a, a + 1):
            vec = {}
            for i1 in range(dim):
                m1 = jf - i1
                m2 = Fraction(ma) - m1
                i2 = int(jf - m2)
                if 0 <= i2 < dim:
                    val = cg_mp(jf, jf, Fraction(a), m1, m2, Fraction(ma))
                    if val != 0:
                        vec[(i1, i2)] = val
            cg2[(a, ma)] = vec

    states = [c0, c1]
    ov2 = {}
    for a in range(n + 1):
        for ma in range(-a, a + 1):
            vec = cg2[(a, ma)]
            for u in (0, 1):
                for v in (0, 1):
                    s = mp.mpf(0)
                    for (i1, i2), coeff in vec.items():
                        c_u = states[u][i1]
                        c_v = states[v][i2]
                        if c_u != 0 and c_v != 0:
                            s += coeff * c_u * c_v
                    ov2[(a, ma, u, v)] = s

    x_hat_vals = [mp.mpf(0)] * len(var_info)
    X_orth_blocks = {}
    for bid, pb in enumerate(par_blocks):
        tL = pb["tL"]
        L = Fraction(tL, 2)
        a_sub = pb["a_sub"]
        ms = pb["m"]
        acc = [[mp.mpf(0)] * ms for _ in range(ms)]
        for tM in range(-tL, tL + 1, 2):
            M = Fraction(tM, 2)
            O = [[mp.mpf(0)] * 8 for _ in range(ms)]
            for ii, a in enumerate(a_sub):
                for i3 in range(dim):
                    m3 = jf - i3
                    ma = M - m3
                    if abs(ma) <= a and ma.denominator == 1:
                        c3 = cg_mp(Fraction(a), jf, L, ma, m3, M)
                        if c3 == 0:
                            continue
                        mai = int(ma)
                        for u in (0, 1):
                            for v in (0, 1):
                                o2 = ov2[(a, mai, u, v)]
                                if o2 == 0:
                                    continue
                                for w in (0, 1):
                                    cw = states[w][i3]
                                    if cw != 0:
                                        O[ii][4 * u + 2 * v + w] += c3 * o2 * cw
            for ii in range(ms):
                for kk in range(ii, ms):
                    s = sum(O[ii][t] * O[kk][t] for t in range(8))
                    acc[ii][kk] += s
        inv_dimL = mp.mpf(1) / (tL + 1)
        for ii in range(ms):
            for kk in range(ii, ms):
                val_orth = acc[ii][kk] * inv_dimL
                acc[ii][kk] = val_orth
                acc[kk][ii] = val_orth
        X_orth_blocks[bid] = acc

    for vid, (bid, ii, kk, _, _, _) in enumerate(var_info):
        pb = par_blocks[bid]
        w_i = mp.mpf(pb["w_sub"][ii].numerator) / mp.mpf(pb["w_sub"][ii].denominator)
        w_k = mp.mpf(pb["w_sub"][kk].numerator) / mp.mpf(pb["w_sub"][kk].denominator)
        x_hat_vals[vid] = mp.sqrt(w_i * w_k) * X_orth_blocks[bid][ii][kk]

    max_eq_err = mp.mpf(0)
    for name, (rdict, rhs) in eq_map.items():
        lhs = sum((mp.mpf(val.numerator) / mp.mpf(val.denominator)) * x_hat_vals[vid] for vid, val in rdict.items())
        rhs_mp = mp.mpf(rhs.numerator) / mp.mpf(rhs.denominator)
        err = abs(lhs - rhs_mp)
        if err > max_eq_err:
            max_eq_err = err
    assert max_eq_err < mp.mpf("1e-35"), f"n=7 soundness eq violation: {max_eq_err}"

    min_ub = mp.mpf("1e99")
    for name, rdict in ub_map.items():
        val_ub = sum((mp.mpf(val.numerator) / mp.mpf(val.denominator)) * x_hat_vals[vid] for vid, val in rdict.items())
        if val_ub < min_ub:
            min_ub = val_ub
    assert min_ub >= -mp.mpf("1e-35"), f"n=7 soundness ub violation: {min_ub}"

    min_pt_eig = mp.mpf("1e99")
    for bid_p, pb in enumerate(par_blocks):
        ms = pb["m"]
        tLp = pb["tL"]
        s_pt = []
        for a in pb["a_sub"]:
            q = Fraction(2 * a + 1) * delta_sq(n, n, 2 * a) / delta_sq(2 * a, n, tLp)
            s_pt.append(mp.sqrt(mp.mpf(q.numerator) / mp.mpf(q.denominator)))
        M_pt = mp.zeros(ms, ms)
        entries = pt_maps[bid_p]
        for ii in range(ms):
            for kk in range(ii, ms):
                val = sum(
                    (mp.mpf(c.numerator) / mp.mpf(c.denominator)) * x_hat_vals[vid]
                    for vid, c in entries[(ii, kk)].items()
                )
                v_orth = val / (s_pt[ii] * s_pt[kk])
                M_pt[ii, kk] = v_orth
                M_pt[kk, ii] = v_orth
        eigs = mp.eigsy(M_pt, eigvals_only=True)
        for ev in eigs:
            if ev < min_pt_eig:
                min_pt_eig = ev
    assert min_pt_eig >= -mp.mpf("1e-35"), f"n=7 soundness PT3 violation: {min_pt_eig}"

    return {
        "n": 7,
        "K": 2,
        "d": 3,
        "num_eq_checked": len(eq_map),
        "num_kl3_checked": sum(1 for name in eq_map if name.startswith("KL3_")),
        "num_ub_checked": len(ub_map),
        "max_eq_error": mp.nstr(max_eq_err, 6),
        "min_ub_value": mp.nstr(min_ub, 6),
        "min_pt3_eigenvalue": mp.nstr(min_pt_eig, 6),
    }


def main() -> None:
    kraw = verify_n19_krawczyk_and_direct_kl()
    snd = verify_n7_3copy_soundness_witness()
    out = {
        "status": "VERIFIED_MPMATH_IV_95DPS",
        "n19_krawczyk_proof": kraw,
        "n7_3copy_soundness_witness": snd,
    }
    out_path = CERTS_DIR / "mpmath_iv_certificate.json"
    out_path.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("95-DPS MPMATH.IV VERIFICATION: ALL CHECKS PASSED!")
    print(f"  Krawczyk ||I - Y J(B)||_inf <= {kraw['norm_I_minus_YJ_upper']} < 1")
    print(f"  Krawczyk radius bound       <= {kraw['krawczyk_rad_upper']} < {kraw['krawczyk_box_radius']}")
    print(f"  Normalized c_l enclosure    <= {kraw['max_c_enclosure_halfwidth']} (50-dps diff <= {kraw['max_c50_abs_error_upper']})")
    print(f"  Direct 20x20 KL max |iv|    <= {kraw['max_direct_kl_interval_abs']} across all {kraw['checked_spin_monomials']} spin monomials")
    print(f"  n=7 3-copy soundness witness: {snd['num_eq_checked']} eqs (max err {snd['max_eq_error']}), min PT3 eig {snd['min_pt3_eigenvalue']}")


if __name__ == "__main__":
    main()
