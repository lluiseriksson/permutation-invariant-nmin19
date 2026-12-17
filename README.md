# The Minimal Blocklength of Two-Error Permutation-Invariant Qubit Codes Is Nineteen

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**License:** MIT  

This repository contains the complete LaTeX monograph, exact rational certificates, zero-float Python verifier (`AST=(0,0,0)`), 95-digit directed-rounding interval arithmetic verifier (`mpmath.iv`), archived multi-parity complex soundness witnesses, reproducible constraint ablation report, and pure-`Init` Lean 4.36.0 formalization establishing unconditionally over all complex two-dimensional subspaces of $\operatorname{Sym}^n(\mathbb{C}^2)$:

$$n_{\min}^{\mathrm{PI}}(2) = 19, \qquad n_{\min}^{\mathrm{PI}}(3) \ge 33.$$

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.tex` | Self-contained monograph proving Theorems 1--3, the main theorem $n_{\min}^{\mathrm{PI}}(2) = 19$, and Appendix A first-principles derivations of all phases and normalizations. |
| `certs/farkas_certs.json` | 44 exact integer Farkas certificates ($d=3$: $n=3..6$; $d=5$: $n=5..17$ + $n=18$ TRI; $d=7$: $n=7..32$). |
| `certs/n18_odd_bound_cert.json` | Exact rational dual certificate for the $n = 18$, $d = 5$ odd-weight lower bound $\sum_{\text{odd } a} A_a(P) \ge 397{,}107/1{,}900{,}000$ ($S_0(P) \le 77{,}893/9{,}025{,}000$). |
| `certs/n18_dual_sdp_cert.json` | Exact rational 3-copy $\mathrm{SU}(2) \times S_3$ rank-2 dual SDP certificate ruling out $((18,2,5))$ ($\langle y, b \rangle = -622{,}601/622{,}592 < 0$, 830 active $y$ multipliers, 33 $\lambda \ge 0$, $\le 16$-bit mantissas, 54 $W$-blocks + 54 $Z$-blocks strictly PD). |
| `certs/n6_dual_sdp_cert.json` | Benchmark exact rational 3-copy dual SDP certificate ruling out $((6,2,3))$ ($\langle y, b \rangle = -57{,}347/57{,}344 < 0$, 18 $W$-blocks + 18 $Z$-blocks strictly PD). |
| `certs/n19_code_krawczyk.json` | 90-digit anchor, preconditioner, 9 exact integer pivot equations, and exact $\mathbb{Q}$-linear reduction of all 44 nonzero Knill--Laflamme forms across all 34 non-identity weight-$\le 4$ spin monomials on $\operatorname{Sym}^{19}(\mathbb{C}^2)$. |
| `certs/soundness_witnesses.json` | Three archived complex non-TRI soundness witnesses: $((8,2,3))$, $n = 18$ rank-2 projector, and numerical $((20,2,5))$ test fixture (verified alongside the certified $((19,2,5))$ code and closed-form $((7,2,3))$ code, plus two-sided $\widetilde{\mathrm{PT}}_3(P^{\otimes 3})$ block-equality tests at $n = 4, 5$). |
| `certs/ablation_report.json` | Reproducible Clarabel constraint ablation across $n = 18$ (base, $\mathrm{PT}_3$ only, $\mathrm{KL}_3$ only, full), $n = 19$ negative control, and $n = 6$ benchmark. |
| `scripts/verify_zero_float.py` | Pure stdlib zero-float exact-$\mathbb{Q}$ verifier (`AST=(0,0,0)`, strict integer-only JSON parser). |
| `scripts/check_ast_zero_float.py` | Static AST auditor enforcing `(0, 0, 0)` float literals, calls, and imports on `verify_zero_float.py`. |
| `scripts/verify_mpmath_iv.py` | 95-dps directed-rounding `mpmath.iv` Krawczyk--Banach existence proof for $((19,2,5))$, direct $20 \times 20$ interval check of all 34 spin monomials, and 45-dps $((7,2,3))$ Pollatsek--Ruskai 3-copy soundness witness. |
| `scripts/verify_soundness_witnesses.py` | Verifier checking all four archived complex/multi-parity witnesses in `certs/soundness_witnesses.json` directly against `build_rational_system_exact`. |
| `scripts/generate_certificates.py` | Offline LP/SDP/Newton generator used to discover the certificates in `certs/`. |
| `scripts/build_r2_evidence.py` | Offline generator for `certs/n18_odd_bound_cert.json`, `certs/soundness_witnesses.json`, and `certs/ablation_report.json`. |
| `scripts/export_lean_certs.py` | Deterministic exporter generating the Lean 4.36.0 certificate modules from `certs/*.json`. |
| `lean/PIN19/` | Zero-Mathlib pure-`Init` Lean 4.36.0 formalization (`0 sorry`, `0 Classical.choice`, `0 native_decide`). |
| `tests/test_all.py` | Pytest verification suite (`pytest -W error`). |

## Quick Verification

```bash
# 1. Static AST zero-float audit + exact rational Q verification (pure stdlib)
python3 scripts/check_ast_zero_float.py
python3 scripts/verify_zero_float.py

# 2. 95-dps directed-rounding interval Krawczyk proof + 5 soundness witnesses + pytest
pip install mpmath numpy pytest
python3 scripts/verify_mpmath_iv.py
python3 scripts/verify_soundness_witnesses.py
pytest -W error -v tests/test_all.py

# 3. Pure-Init Lean 4.36.0 build + axiom audit (zero Mathlib)
cd lean
lake build --wfail
lake env lean PIN19/AuditAxioms.lean
```

## Verification Scope Boundary

- **Encoding soundness (Appendix A + 5 witnesses + two-sided $\widetilde{\mathrm{PT}}_3$ tests):** The $\mathrm{SU}(2)$ shadow identity (Theorem 1) and all six families of rationalized three-copy constraints (including Wigner $6j$ phases and normalizations) are derived from first principles in Appendix A of `paper/main.tex` and independently tested across five multi-parity, multi-distance witnesses plus direct two-sided $\widetilde{\mathrm{PT}}_3(P^{\otimes 3})$ block-equality checks at $n = 4, 5$ by `scripts/verify_mpmath_iv.py` and `scripts/verify_soundness_witnesses.py`.
- **Zero-float exact-$\mathbb{Q}$ Python (`scripts/verify_zero_float.py`, `AST=(0,0,0)`):** Independently derives all Racah and Wigner $6j$ operators from integer factorials (rejecting any floating-point or `NaN`/`Infinity` JSON token via `parse_float` and `parse_constant`) and verifies all 44 Farkas certificates, the exact rational $n = 18$ odd-weight bound (`n18_odd_bound_cert.json`), the complete 159,645-term exact rational adjoint identity $\mathcal{A}_{\mathrm{eq}}^* y - \mathcal{A}_{\mathrm{ub}}^* \lambda - \mathrm{PT}_3^* W = Z$ and objective $\langle y, b \rangle = -622{,}601/622{,}592$ at $n = 18$ together with exact $\mathbb{Q}$ $LDL^T$ strict positive definiteness on all 108 blocks, the $n = 6$ benchmark (36 blocks), and the rank-25 operator algebra and 44-to-9 exact $\mathbb{Q}$ span reduction at $n = 19$.
- **Lean 4.36.0 pure-`Init` (`lean/PIN19/`):** Constructively proves over any `OrdCommRing` instance (instantiated on `Int` in Lean; satisfied by $\mathbb{Z}, \mathbb{Q}, \mathbb{R}$) with zero `Classical.choice` and zero `native_decide`: congruence-SDD PSD pairing (`frobInner_congruence_sdd_nonneg`), universal Farkas infeasibility (`farkas_infeasible`), universal multi-block $\mathrm{PT}$-SDP weak duality (`block_sdp_infeasible`), the real-embedding specialization $v = 0$ (`complex_to_real_averaging`), parity-block splitting (`parity_block_vanish`, `principal_submatrix_psd`), and quadratic-form span reduction (`kl_span_reduction`). Directly kernel-verifies (`decide`) all 44 Racah-shadow Farkas certificates from exact binomial formulas (`RacahLP.lean`, with `cert_d5_n18_tri` instantiated with `farkas_infeasible`), all 34 spin-$19/2$ monomials and 44 KL reductions (`N19KLSpan.lean`), and positive semidefiniteness of the 108 exported integer-cleared dual blocks (54 $W$-blocks + 54 $Z$-blocks, via congruence-SDD `offAbs <= S_pp`), $\lambda \ge 0$, and the exported objective numerator $-622{,}601 < 0$ at $n = 18$ (`N18DualCert.lean`). `block_sdp_infeasible` is not instantiated on the $n = 18$ system inside Lean: the binding of $(y, \lambda, W) \mapsto Z$ through the 159,645-term Wigner $6j$ adjoint and objective evaluation are verified solely in `scripts/verify_zero_float.py`.
- **95-dps directed-rounding interval arithmetic (`scripts/verify_mpmath_iv.py`):** Rigorously certifies existence and local uniqueness of the $((19,2,5))$ code via the Krawczyk--Banach operator ($\|I - Y J_F(B)\|_\infty \le 3.8572 \times 10^{-71} < 1$, Krawczyk radius bound $\le 1.5775 \times 10^{-92} \ll 10^{-75}$, squared norm $N(1, u) \ge 8.1035 > 0$, normalized Dicke amplitude enclosures half-width $\le 1.44 \times 10^{-73}$) and directly evaluates all 34 non-identity spin monomials as $20 \times 20$ interval matrices (max magnitude $\le 5.26 \times 10^{-69}$).
