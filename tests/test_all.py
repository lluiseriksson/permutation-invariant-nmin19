"""Pytest verification suite for unconditional resolution of n_min^PI(2) = 19."""

from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import check_ast_zero_float
import verify_mpmath_iv
import verify_soundness_witnesses
import verify_zero_float


def test_ast_zero_float_strict() -> None:
    target = REPO_ROOT / "scripts" / "verify_zero_float.py"
    assert check_ast_zero_float.audit_file(target) == (0, 0, 0)


def test_farkas_44_certificates_exact_q() -> None:
    res = verify_zero_float.verify_farkas_certificates()
    assert res["verified_count"] == 44
    assert res["breakdown"] == {"d3": 4, "d5": 13, "d5_tri": 1, "d7": 26}


def test_n18_odd_bound_exact_q() -> None:
    res = verify_zero_float.verify_n18_odd_bound_certificate()
    assert res["odd_sum_lower_exact"] == "397107/1900000"
    assert res["s0_upper_exact"] == "77893/9025000"


def test_n6_3copy_dual_sdp_exact_q() -> None:
    res = verify_zero_float.verify_dual_sdp_certificate("n6_dual_sdp_cert.json")
    assert res["n"] == 6 and res["d"] == 3
    assert res["all_W_strict_pd"] and res["all_Z_strict_pd"]


def test_n18_3copy_dual_sdp_exact_q() -> None:
    res = verify_zero_float.verify_dual_sdp_certificate("n18_dual_sdp_cert.json")
    assert res["n"] == 18 and res["K"] == 2 and res["d"] == 5
    assert res["num_blocks"] == 54 and res["num_vars"] == 1000
    assert res["num_y_active"] == 830 and res["max_mantissa_bits"] <= 16
    assert res["all_W_strict_pd"] and res["all_Z_strict_pd"]


def test_n19_exact_kl_span_reduction_q() -> None:
    res = verify_zero_float.verify_n19_exact_kl_reduction()
    assert res["operator_space_dim"] == 25
    assert res["total_nonzero_kl_forms"] == 44
    assert res["exact_q_rank"] == 9
    assert res["all_44_forms_reduced_in_Q"] is True


def test_n19_krawczyk_95dps_and_direct_kl() -> None:
    res = verify_mpmath_iv.verify_n19_krawczyk_and_direct_kl()
    assert res["iv_dps"] == 95
    assert res["checked_spin_monomials"] == 34


def test_n7_3copy_soundness_witness_45dps() -> None:
    res = verify_mpmath_iv.verify_n7_3copy_soundness_witness()
    assert res["n"] == 7 and res["d"] == 3
    assert res["num_eq_checked"] > 100


def test_multi_parity_complex_soundness_witnesses() -> None:
    res = verify_soundness_witnesses.verify_all_archived_witnesses()
    assert "n8_complex_d3" in res
    assert "n18_complex_rank2_projector" in res
    assert "n19_certified_d5" in res
    assert res["n19_certified_d5"]["num_kl3_checked"] > 200
    assert "n20_complex_even_d5" in res
    assert res["n20_complex_even_d5"]["num_kl3_checked"] > 400


def test_pt3_two_sided_block_equality_odd_and_even() -> None:
    res = verify_soundness_witnesses.verify_pt3_two_sided_exact_equality()
    assert res["n5_complex_pt3_equality"]["max_abs_diff"] < 1e-13
    assert res["n4_complex_pt3_equality"]["max_abs_diff"] < 1e-13
