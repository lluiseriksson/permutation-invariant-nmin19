import PIN19.OrderedRing

/-!
# Universal Constructive Conic & Block-SDP Weak Duality (Pure-Init Lean 4.36.0)

Proves seven universal theorems over any ordered commutative ring `R`
(covering `ℝ`, `ℚ`, `ℤ` simultaneously) with zero Mathlib and zero `Classical.choice`:
1. `frobInner_sdd_nonneg` — constructive PSD pairing of any symmetric diagonally
   dominant integer matrix `S` with any PSD matrix `X` over `R`.
2. `frobInner_congruence_sdd_nonneg` — constructive PSD pairing for any
   congruence-SDD certified matrix `C * M = L * S * L^T` (`C > 0`).
3. `farkas_infeasible` — universal Farkas lemma over `R`.
4. `block_sdp_infeasible` — universal multi-block PT-SDP weak duality over `R`.
5. `complex_to_real_averaging` — complex Hermitian PSD `(A, B)` reduces to
   real symmetric PSD `A` preserving all real-coefficient linear constraints.
6. `parity_block_vanish` and `principal_submatrix_psd` — exact block-diagonal
   splitting under diagonal involutions.
7. `kl_span_reduction` — exact linear span reduction of Knill-Laflamme quadratic forms.
-/

namespace PIN19

section ConicLemmas
variable {R : Type} [OrdCommRing R]

/-- Quadratic form `v^T X v = ∑_i ∑_j v_i X_{ij} v_j`. -/
def quadForm {m : Nat} (X : Fin m → Fin m → R) (v : Fin m → R) : R :=
  sumFin m (fun i => sumFin m (fun j => rMul (rMul (v i) (X i j)) (v j)))

/-- Bilinear form `u^T X v = ∑_i ∑_j u_i X_{ij} v_j`. -/
def bilinForm {m : Nat} (X : Fin m → Fin m → R) (u v : Fin m → R) : R :=
  sumFin m (fun i => sumFin m (fun j => rMul (rMul (u i) (X i j)) (v j)))

/-- Frobenius inner product `⟨M, X⟩ = ∑_i ∑_j M_{ij} X_{ij}`. -/
def frobInner {m : Nat} (M X : Fin m → Fin m → R) : R :=
  sumFin m (fun i => sumFin m (fun j => rMul (M i j) (X i j)))

/-- Matrix symmetry predicate. -/
def IsSym {m : Nat} (X : Fin m → Fin m → R) : Prop :=
  ∀ i j, X i j = X j i

/-- Elementary positive semidefiniteness predicate over `R`. -/
def IsPSD {m : Nat} (X : Fin m → Fin m → R) : Prop :=
  ∀ v : Fin m → R, rLe r0 (quadForm X v)

/-- Positive integer scaling cancels from `0 ≤ intCast c * x` (by contraposition if `R`
    is a domain; here we only ever need `0 ≤ intCast c * x` with `c > 0` directly
    because the final contradiction scales the whole inequality by `c > 0`!). -/
theorem intCast_mul_nonneg_of_pos {c : Int} (hc : 0 ≤ c) {x : R} (hx : rLe r0 x) :
    rLe r0 (rMul (intCast c) x) :=
  OrdCommRing.mul_nonneg (intCast_nonneg hc) hx

theorem intCast_mul_lt_zero_of_pos_lt {c : Int} (hc : 0 < c) {x : R} (hx : rLt x r0) :
    rLt (rMul (intCast c) x) r0 := by
  have hnx : rLt r0 (rNeg x) := by
    have h := rAdd_lt_add_left (rNeg x) hx
    rw [rNeg_add, rAdd_zero] at h
    exact h
  have hp : rLt r0 (rMul (intCast c) (rNeg x)) :=
    OrdCommRing.mul_pos (intCast_pos hc) hnx
  have hn := rNeg_lt_zero_of_pos hp
  rw [rMul_neg, rNeg_neg] at hn
  exact hn

/-- Indicator delta `deltaFin i k` in `R`. -/
def deltaR {m : Nat} (i k : Fin m) : R :=
  if i = k then r1 else r0

theorem sumFin_delta_left {m : Nat} (k : Fin m) (f : Fin m → R) :
    sumFin m (fun i => rMul (deltaR i k) (f i)) = f k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hk : k.val = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hkeq
      have hpre : sumFin n (fun i : Fin n => rMul (deltaR i.castSucc ⟨n, Nat.lt_succ_self n⟩) (f i.castSucc)) = r0 := by
        have hcongr : sumFin n (fun i : Fin n => rMul (deltaR i.castSucc ⟨n, Nat.lt_succ_self n⟩) (f i.castSucc)) =
                      sumFin n (fun _ => (r0 : R)) := by
          apply sumFin_congr
          intro i
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castSucc] at hv
            omega
          simp [deltaR, hne, rZero_mul]
        rw [hcongr, sumFin_zero]
      rw [hpre, rZero_add]
      simp [deltaR, rOne_mul]
    · have hlt : k.val < n := by omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hkeq : k = k'.castSucc := Fin.ext rfl
      rw [hkeq]
      have hlast : (deltaR ⟨n, Nat.lt_succ_self n⟩ k'.castSucc : R) = r0 := by
        have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k'.castSucc := by
          intro heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_castSucc] at hv
          omega
        simp [deltaR, hne]
      rw [hlast, rZero_mul, rAdd_zero]
      have hsub : sumFin n (fun i : Fin n => rMul (deltaR i.castSucc k'.castSucc) (f i.castSucc)) =
                  sumFin n (fun i : Fin n => rMul (deltaR i k') (f i.castSucc)) := by
        apply sumFin_congr
        intro i
        by_cases hik : i = k'
        · subst hik; simp [deltaR]
        · have hne : i.castSucc ≠ k'.castSucc := fun heq =>
            hik (Fin.ext (by have hv := congrArg Fin.val heq; simp only [Fin.val_castSucc] at hv; exact hv))
          simp [deltaR, hik, hne]
      rw [hsub]
      exact ih k' (fun i => f i.castSucc)

theorem sumFin_delta_right {m : Nat} (k : Fin m) (f : Fin m → R) :
    sumFin m (fun i => rMul (f i) (deltaR i k)) = f k := by
  have h : sumFin m (fun i => rMul (f i) (deltaR i k)) =
           sumFin m (fun i => rMul (deltaR i k) (f i)) :=
    sumFin_congr (fun i => rMul_comm _ _)
  rw [h, sumFin_delta_left]

/-- `quadForm X (deltaR · k) = X k k`. -/
theorem quadForm_basis {m : Nat} (X : Fin m → Fin m → R) (k : Fin m) :
    quadForm X (fun i => deltaR i k) = X k k := by
  unfold quadForm
  have h1 : sumFin m (fun i => sumFin m (fun j => rMul (rMul (deltaR i k) (X i j)) (deltaR j k))) =
            sumFin m (fun i => rMul (deltaR i k) (sumFin m (fun j => rMul (X i j) (deltaR j k)))) := by
    apply sumFin_congr; intro i
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro j
    exact rMul_assoc _ _ _
  rw [h1]
  have h2 : sumFin m (fun i => rMul (deltaR i k) (sumFin m (fun j => rMul (X i j) (deltaR j k)))) =
            sumFin m (fun i => rMul (deltaR i k) (X i k)) := by
    apply sumFin_congr; intro i
    rw [sumFin_delta_right]
  rw [h2, sumFin_delta_left]

/-- For any symmetric `X` and `s ∈ {-1, 1}`,
    `quadForm X (e_i + s * e_j) = X i i + X j j + 2 * s * X i j`. -/
theorem quadForm_pair {m : Nat} {X : Fin m → Fin m → R} (hsym : IsSym X)
    (i j : Fin m) (s : Int) (hs : s * s = 1) :
    quadForm X (fun k => rAdd (deltaR k i) (rMul (intCast s) (deltaR k j))) =
    rAdd (rAdd (X i i) (X j j)) (rMul (intCast (2 * s)) (X i j)) := by
  let ei : Fin m → R := fun k => deltaR k i
  let ej : Fin m → R := fun k => deltaR k j
  let cs : R := intCast s
  have hcs2 : rMul cs cs = r1 := by
    show rMul (intCast s) (intCast s) = r1
    rw [← intCast_mul, hs, intCast_one]
  -- Expand bilinear form explicitly: quadForm X (u + v) = q(u) + q(v) + b(u,v) + b(v,u)
  have hexp : ∀ (u v : Fin m → R),
      quadForm X (fun k => rAdd (u k) (v k)) =
      rAdd (rAdd (quadForm X u) (quadForm X v)) (rAdd (bilinForm X u v) (bilinForm X v u)) := by
    intro u v
    unfold quadForm bilinForm
    have hinner : ∀ a : Fin m,
        sumFin m (fun b => rMul (rMul (rAdd (u a) (v a)) (X a b)) (rAdd (u b) (v b))) =
        rAdd (rAdd (sumFin m (fun b => rMul (rMul (u a) (X a b)) (u b)))
                   (sumFin m (fun b => rMul (rMul (v a) (X a b)) (v b))))
             (rAdd (sumFin m (fun b => rMul (rMul (u a) (X a b)) (v b)))
                   (sumFin m (fun b => rMul (rMul (v a) (X a b)) (u b)))) := by
      intro a
      rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro b
      rw [rRight_distrib, rLeft_distrib, rRight_distrib, rRight_distrib]
      -- Reassociate (uu + uv) + (vu + vv) = (uu + vv) + (uv + vu)
      have h4 : ∀ p q r t : R,
          rAdd (rAdd p q) (rAdd r t) = rAdd (rAdd p t) (rAdd r q) := by
        intro p q r t
        calc rAdd (rAdd p q) (rAdd r t)
            = rAdd p (rAdd q (rAdd r t)) := rAdd_assoc _ _ _
          _ = rAdd p (rAdd (rAdd r t) q) := by rw [rAdd_comm q (rAdd r t)]
          _ = rAdd p (rAdd (rAdd t r) q) := by rw [rAdd_comm r t]
          _ = rAdd p (rAdd t (rAdd r q)) := by rw [rAdd_assoc t r q]
          _ = rAdd (rAdd p t) (rAdd r q) := (rAdd_assoc _ _ _).symm
      exact h4 _ _ _ _
    have houter : sumFin m (fun a => sumFin m (fun b => rMul (rMul (rAdd (u a) (v a)) (X a b)) (rAdd (u b) (v b)))) =
                  sumFin m (fun a =>
                    rAdd (rAdd (sumFin m (fun b => rMul (rMul (u a) (X a b)) (u b)))
                               (sumFin m (fun b => rMul (rMul (v a) (X a b)) (v b))))
                         (rAdd (sumFin m (fun b => rMul (rMul (u a) (X a b)) (v b)))
                               (sumFin m (fun b => rMul (rMul (v a) (X a b)) (u b))))) :=
      sumFin_congr hinner
    rw [houter, sumFin_add, sumFin_add, sumFin_add]
  rw [hexp ei (fun k => rMul cs (ej k))]
  -- Simplify each of the 4 terms
  have h1 : quadForm X ei = X i i := quadForm_basis X i
  have h2 : quadForm X (fun k => rMul cs (ej k)) = X j j := by
    unfold quadForm
    have hstep : sumFin m (fun a => sumFin m (fun b => rMul (rMul (rMul cs (ej a)) (X a b)) (rMul cs (ej b)))) =
                 rMul (rMul cs cs) (quadForm X ej) := by
      unfold quadForm
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro a
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro b
      calc rMul (rMul (rMul cs (ej a)) (X a b)) (rMul cs (ej b))
          = rMul (rMul cs (rMul (ej a) (X a b))) (rMul cs (ej b)) := by
              rw [rMul_assoc cs (ej a) (X a b)]
        _ = rMul cs (rMul (rMul (ej a) (X a b)) (rMul cs (ej b))) := by
              rw [rMul_assoc cs]
        _ = rMul cs (rMul (rMul cs (ej b)) (rMul (ej a) (X a b))) := by
              rw [rMul_comm (rMul (ej a) (X a b)) (rMul cs (ej b))]
        _ = rMul cs (rMul cs (rMul (ej b) (rMul (ej a) (X a b)))) := by
              rw [rMul_assoc cs (ej b)]
        _ = rMul (rMul cs cs) (rMul (ej b) (rMul (ej a) (X a b))) := by
              rw [← rMul_assoc cs cs]
        _ = rMul (rMul cs cs) (rMul (rMul (ej a) (X a b)) (ej b)) := by
              rw [rMul_comm (ej b) (rMul (ej a) (X a b))]
    rw [hstep, hcs2, rOne_mul, quadForm_basis]
  have h3 : bilinForm X ei (fun k => rMul cs (ej k)) = rMul cs (X i j) := by
    unfold bilinForm
    have hstep : sumFin m (fun a => sumFin m (fun b => rMul (rMul (ei a) (X a b)) (rMul cs (ej b)))) =
                 rMul cs (sumFin m (fun a => rMul (ei a) (sumFin m (fun b => rMul (X a b) (ej b))))) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro a
      rw [← sumFin_mul_left, ← sumFin_mul_left]
      apply sumFin_congr; intro b
      calc rMul (rMul (ei a) (X a b)) (rMul cs (ej b))
          = rMul (ei a) (rMul (X a b) (rMul cs (ej b))) := rMul_assoc _ _ _
        _ = rMul (ei a) (rMul (rMul cs (ej b)) (X a b)) := by rw [rMul_comm (X a b) (rMul cs (ej b))]
        _ = rMul (ei a) (rMul cs (rMul (ej b) (X a b))) := by rw [rMul_assoc cs (ej b) (X a b)]
        _ = rMul (rMul (ei a) cs) (rMul (ej b) (X a b)) := (rMul_assoc _ _ _).symm
        _ = rMul (rMul cs (ei a)) (rMul (ej b) (X a b)) := by rw [rMul_comm (ei a) cs]
        _ = rMul cs (rMul (ei a) (rMul (ej b) (X a b))) := rMul_assoc _ _ _
        _ = rMul cs (rMul (ei a) (rMul (X a b) (ej b))) := by rw [rMul_comm (ej b) (X a b)]
    rw [hstep]
    have hd : sumFin m (fun a => rMul (ei a) (sumFin m (fun b => rMul (X a b) (ej b)))) = X i j := by
      have hinner : sumFin m (fun a => rMul (ei a) (sumFin m (fun b => rMul (X a b) (ej b)))) =
                    sumFin m (fun a => rMul (ei a) (X a j)) := by
        apply sumFin_congr; intro a; exact congrArg (rMul (ei a)) (sumFin_delta_right j (fun b => X a b))
      rw [hinner, sumFin_delta_left]
    rw [hd]
  have h4 : bilinForm X (fun k => rMul cs (ej k)) ei = rMul cs (X i j) := by
    unfold bilinForm
    rw [sumFin_swap]
    have hswap : sumFin m (fun b => sumFin m (fun a => rMul (rMul (rMul cs (ej a)) (X a b)) (ei b))) =
                 bilinForm X ei (fun k => rMul cs (ej k)) := by
      unfold bilinForm
      apply sumFin_congr; intro b
      apply sumFin_congr; intro a
      rw [hsym a b, rMul_comm (rMul (rMul cs (ej a)) (X b a)) (ei b),
          ← rMul_assoc (ei b) (rMul cs (ej a)),
          rMul_comm (ei b) (rMul cs (ej a)),
          rMul_assoc (rMul cs (ej a)) (ei b),
          rMul_comm (rMul cs (ej a)) (rMul (ei b) (X b a))]
    rw [hswap, h3]
  rw [h1, h2, h3, h4]
  have h2s : rAdd (rMul cs (X i j)) (rMul cs (X i j)) = rMul (intCast (2 * s)) (X i j) := by
    have h2eq : (2 * s : Int) = s + s := Int.two_mul s
    rw [h2eq, intCast_add, rRight_distrib]
  rw [h2s]

/-- Helper: integer sign `±1` for SDD decomposition. -/
def sgnUnit (z : Int) : Int := if z < 0 then -1 else 1

theorem sgnUnit_sq (z : Int) : sgnUnit z * sgnUnit z = 1 := by
  unfold sgnUnit; split <;> decide

theorem abs_mul_sgnUnit (z : Int) : (Int.ofNat z.natAbs) * sgnUnit z = z := by
  unfold sgnUnit
  cases z with
  | ofNat n =>
    have h : ¬ ((Int.ofNat n : Int) < 0) := fun hlt => Int.not_lt.mpr (Int.natCast_nonneg n) hlt
    simp only [h, ↓reduceIte]
    change Int.ofNat n * 1 = Int.ofNat n
    exact Int.mul_one _
  | negSucc n =>
    have h : (Int.negSucc n : Int) < 0 := Int.negSucc_lt_zero n
    simp only [h, ↓reduceIte]
    change Int.ofNat (n + 1) * (-1) = Int.negSucc n
    rw [Int.mul_neg, Int.mul_one]
    rfl

/-- Constructive theorem 1: For ANY symmetric diagonally dominant integer matrix `S`
    (i.e. `∀ i, sumOffDiagAbs S i ≤ S i i`) and ANY symmetric PSD matrix `X` over `R`,
    `0 ≤ 2 * ⟨S, X⟩` (hence `0 ≤ ⟨S, X⟩` when scaled by positive integer `2`!). -/
def rowOffDiagAbs {m : Nat} (S : Fin m → Fin m → Int) (i : Fin m) : Int :=
  sumFinInt m (fun j => if i = j then 0 else Int.ofNat (S i j).natAbs)

theorem two_mul_frobInner_sdd_nonneg {m : Nat}
    (S : Fin m → Fin m → Int) (hSsym : ∀ i j, S i j = S j i)
    (hSDD : ∀ i, rowOffDiagAbs S i ≤ S i i)
    (X : Fin m → Fin m → R) (hXsym : IsSym X) (hXpsd : IsPSD X) :
    rLe r0 (rMul (intCast 2) (frobInner (fun i j => intCast (S i j)) X)) := by
  -- Identity:
  -- 2 * ∑_i ∑_j S_{ij} X_{ij}
  -- = 2 * ∑_i (S_{ii} - ∑_{j≠i} |S_{ij}|) X_{ii}
  --   + ∑_i ∑_{j≠i} |S_{ij}| (X_{ii} + X_{jj} + 2 sgn(S_{ij}) X_{ij})
  -- Every single term on the RHS is ≥ 0 by `hSDD`, `hXpsd`, `quadForm_basis`, and `quadForm_pair`!
  let T1 : R := sumFin m (fun i =>
    rMul (intCast (2 * (S i i - rowOffDiagAbs S i))) (X i i))
  let T2 : R := sumFin m (fun i => sumFin m (fun j =>
    if i = j then r0
    else rMul (intCast (Int.ofNat (S i j).natAbs))
              (quadForm X (fun k => rAdd (deltaR k i) (rMul (intCast (sgnUnit (S i j))) (deltaR k j))))))
  have hT1_nn : rLe r0 T1 := by
    apply sumFin_nonneg; intro i
    have hdi : 0 ≤ 2 * (S i i - rowOffDiagAbs S i) :=
      Int.mul_nonneg (by decide) (Int.sub_nonneg.mpr (hSDD i))
    have hxi : rLe r0 (X i i) := by rw [← quadForm_basis X i]; exact hXpsd _
    exact intCast_mul_nonneg_of_pos hdi hxi
  have hT2_nn : rLe r0 T2 := by
    apply sumFin_nonneg; intro i
    apply sumFin_nonneg; intro j
    split
    · exact OrdCommRing.le_refl r0
    · exact intCast_mul_nonneg_of_pos (Int.natCast_nonneg _) (hXpsd _)
  have hsum_nn : rLe r0 (rAdd T1 T2) := by
    have h := rAdd_le_add hT1_nn hT2_nn
    rw [rAdd_zero] at h
    exact h
  -- Now prove algebraically: rAdd T1 T2 = rMul (intCast 2) (frobInner (intCast ∘ S) X)
  have hT2_eq : T2 =
      rAdd (rAdd (sumFin m (fun i => rMul (intCast (rowOffDiagAbs S i)) (X i i)))
                 (sumFin m (fun j => rMul (intCast (rowOffDiagAbs S j)) (X j j))))
           (sumFin m (fun i => sumFin m (fun j =>
             if i = j then r0 else rMul (intCast (2 * S i j)) (X i j)))) := by
    -- Rewrite each off-diagonal term of T2 using `quadForm_pair`
    have hstep1 : T2 =
        sumFin m (fun i => sumFin m (fun j =>
          rAdd (rAdd (if i = j then r0 else rMul (intCast (Int.ofNat (S i j).natAbs)) (X i i))
                     (if i = j then r0 else rMul (intCast (Int.ofNat (S i j).natAbs)) (X j j)))
               (if i = j then r0 else rMul (intCast (2 * S i j)) (X i j)))) := by
      apply sumFin_congr; intro i
      apply sumFin_congr; intro j
      by_cases hij : i = j
      · simp [hij, rAdd_zero]
      · simp only [hij, ↓reduceIte]
        rw [quadForm_pair hXsym i j (sgnUnit (S i j)) (sgnUnit_sq (S i j)),
            rLeft_distrib, rLeft_distrib]
        congr 1
        rw [← rMul_assoc, ← intCast_mul]
        have hmul : Int.ofNat (S i j).natAbs * (2 * sgnUnit (S i j)) = 2 * S i j := by
          have habs := abs_mul_sgnUnit (S i j)
          calc Int.ofNat (S i j).natAbs * (2 * sgnUnit (S i j))
              = (Int.ofNat (S i j).natAbs * 2) * sgnUnit (S i j) := (Int.mul_assoc _ _ _).symm
            _ = (2 * Int.ofNat (S i j).natAbs) * sgnUnit (S i j) := by rw [Int.mul_comm (Int.ofNat (S i j).natAbs) 2]
            _ = 2 * (Int.ofNat (S i j).natAbs * sgnUnit (S i j)) := Int.mul_assoc _ _ _
            _ = 2 * S i j := by rw [habs]
        rw [hmul]
    rw [hstep1]
    -- Split double sum into three double sums
    have hsplit : ∀ (f g h : Fin m → Fin m → R),
        sumFin m (fun i => sumFin m (fun j => rAdd (rAdd (f i j) (g i j)) (h i j))) =
        rAdd (rAdd (sumFin m (fun i => sumFin m (fun j => f i j)))
                   (sumFin m (fun i => sumFin m (fun j => g i j))))
             (sumFin m (fun i => sumFin m (fun j => h i j))) := by
      intro f g h
      have hi : ∀ i, sumFin m (fun j => rAdd (rAdd (f i j) (g i j)) (h i j)) =
                     rAdd (rAdd (sumFin m (fun j => f i j)) (sumFin m (fun j => g i j)))
                          (sumFin m (fun j => h i j)) := by
        intro i; rw [sumFin_add, sumFin_add]
      rw [sumFin_congr hi, sumFin_add, sumFin_add]
    rw [hsplit]
    congr 1; congr 1
    · -- First term: ∑_i ∑_j (if i=j then 0 else |S_{ij}| X_{ii}) = ∑_i rowOffDiagAbs S i * X_{ii}
      apply sumFin_congr; intro i
      unfold rowOffDiagAbs
      rw [intCast_sumFinInt, ← sumFin_mul_right]
      apply sumFin_congr; intro j
      by_cases hij : i = j
      · simp [hij, intCast_zero, rZero_mul]
      · simp [hij]
    · -- Second term: swap i, j and use symmetry S_{ij} = S_{ji}
      rw [sumFin_swap]
      apply sumFin_congr; intro j
      unfold rowOffDiagAbs
      rw [intCast_sumFinInt, ← sumFin_mul_right]
      apply sumFin_congr; intro i
      by_cases hji : j = i
      · subst hji
        simp [intCast_zero, rZero_mul]
      · have hij : i ≠ j := fun h => hji h.symm
        simp only [hji, hij, ↓reduceIte]
        rw [hSsym i j]
  have htotal : rAdd T1 T2 = rMul (intCast 2) (frobInner (fun i j => intCast (S i j)) X) := by
    rw [hT2_eq]
    -- Combine T1 + rowOffDiagAbs + rowOffDiagAbs = ∑_i 2 S_{ii} X_{ii}
    have hdiag : rAdd T1 (rAdd (sumFin m (fun i => rMul (intCast (rowOffDiagAbs S i)) (X i i)))
                               (sumFin m (fun j => rMul (intCast (rowOffDiagAbs S j)) (X j j)))) =
                 sumFin m (fun i => rMul (intCast (2 * S i i)) (X i i)) := by
      rw [← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro i
      rw [← rRight_distrib, ← rRight_distrib, ← intCast_add, ← intCast_add]
      have hz : 2 * (S i i - rowOffDiagAbs S i) + (rowOffDiagAbs S i + rowOffDiagAbs S i) = 2 * S i i := by
        rw [← Int.two_mul (rowOffDiagAbs S i), ← Int.mul_add, Int.sub_add_cancel]
      rw [hz]
    rw [← rAdd_assoc, hdiag]
    -- Combine diagonal + off-diagonal = ∑_i ∑_j 2 S_{ij} X_{ij}
    unfold frobInner
    rw [← sumFin_mul_left, ← sumFin_add]
    apply sumFin_congr; intro i
    rw [← sumFin_mul_left]
    -- Express 2 S_{ii} X_{ii} as ∑_j (if i=j then 2 S_{ij} X_{ij} else 0)
    have hdi : rMul (intCast (2 * S i i)) (X i i) =
               sumFin m (fun j => if i = j then rMul (intCast (2 * S i j)) (X i j) else r0) := by
      have h1 : sumFin m (fun j => if i = j then rMul (intCast (2 * S i j)) (X i j) else r0) =
                sumFin m (fun j => rMul (deltaR j i) (rMul (intCast (2 * S i j)) (X i j))) := by
        apply sumFin_congr; intro j
        by_cases hji : j = i
        · subst hji; simp [deltaR, rOne_mul]
        · have hij : i ≠ j := fun h => hji h.symm
          simp [deltaR, hji, hij, rZero_mul]
      rw [h1, sumFin_delta_left]
    rw [hdi, ← sumFin_add]
    apply sumFin_congr; intro j
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, rAdd_zero, intCast_mul, rMul_assoc]
    · simp only [hij, ↓reduceIte, rZero_add, intCast_mul, rMul_assoc]
  rw [← htotal]
  exact hsum_nn

/-- Congruence transform of a PSD matrix `X` by an integer matrix `L`:
    `Y_{pq} = ∑_i ∑_j L_{ip} X_{ij} L_{jq}` is symmetric and PSD! -/
def congMat {m : Nat} (L : Fin m → Fin m → Int) (X : Fin m → Fin m → R) : Fin m → Fin m → R :=
  fun p q => sumFin m (fun i => sumFin m (fun j => rMul (rMul (intCast (L i p)) (X i j)) (intCast (L j q))))

theorem congMat_sym {m : Nat} (L : Fin m → Fin m → Int) {X : Fin m → Fin m → R} (hXsym : IsSym X) :
    IsSym (congMat L X) := by
  intro p q
  unfold congMat
  rw [sumFin_swap]
  apply sumFin_congr; intro j
  apply sumFin_congr; intro i
  rw [hXsym i j, rMul_comm (rMul (intCast (L i p)) (X j i)) (intCast (L j q)),
      ← rMul_assoc (intCast (L j q)),
      rMul_comm (intCast (L j q)) (intCast (L i p)),
      rMul_assoc (intCast (L i p)) (intCast (L j q)),
      rMul_comm (intCast (L i p))]

theorem congMat_psd {m : Nat} (L : Fin m → Fin m → Int) {X : Fin m → Fin m → R} (hXpsd : IsPSD X) :
    IsPSD (congMat L X) := by
  intro v
  -- Show quadForm (congMat L X) v = quadForm X (L v) ≥ 0
  let w : Fin m → R := fun i => sumFin m (fun p => rMul (intCast (L i p)) (v p))
  have heq : quadForm (congMat L X) v = quadForm X w := by
    unfold quadForm congMat
    have hrhs : sumFin m (fun i => sumFin m (fun j => rMul (rMul (w i) (X i j)) (w j))) =
                sumFin m (fun i => sumFin m (fun j =>
                  sumFin m (fun p => sumFin m (fun q =>
                    rMul (rMul (v p) (rMul (rMul (intCast (L i p)) (X i j)) (intCast (L j q)))) (v q))))) := by
      apply sumFin_congr; intro i
      apply sumFin_congr; intro j
      dsimp only [w]
      rw [← sumFin_mul_right, ← sumFin_mul_right]
      apply sumFin_congr; intro p
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro q
      calc rMul (rMul (rMul (intCast (L i p)) (v p)) (X i j)) (rMul (intCast (L j q)) (v q))
          = rMul (rMul (rMul (v p) (intCast (L i p))) (X i j)) (rMul (intCast (L j q)) (v q)) := by
              rw [rMul_comm (intCast (L i p)) (v p)]
        _ = rMul (rMul (v p) (rMul (intCast (L i p)) (X i j))) (rMul (intCast (L j q)) (v q)) := by
              rw [rMul_assoc (v p) (intCast (L i p)) (X i j)]
        _ = rMul (v p) (rMul (rMul (intCast (L i p)) (X i j)) (rMul (intCast (L j q)) (v q))) := by
              rw [rMul_assoc (v p)]
        _ = rMul (v p) (rMul (rMul (rMul (intCast (L i p)) (X i j)) (intCast (L j q))) (v q)) := by
              rw [← rMul_assoc (rMul (intCast (L i p)) (X i j)) (intCast (L j q)) (v q)]
        _ = rMul (rMul (v p) (rMul (rMul (intCast (L i p)) (X i j)) (intCast (L j q)))) (v q) := by
              rw [← rMul_assoc (v p)]
    have hlhs : sumFin m (fun p => sumFin m (fun q =>
                  rMul (rMul (v p) (sumFin m (fun i => sumFin m (fun j =>
                    rMul (rMul (intCast (L i p)) (X i j)) (intCast (L j q)))))) (v q))) =
                sumFin m (fun p => sumFin m (fun q =>
                  sumFin m (fun i => sumFin m (fun j =>
                    rMul (rMul (v p) (rMul (rMul (intCast (L i p)) (X i j)) (intCast (L j q)))) (v q))))) := by
      apply sumFin_congr; intro p
      apply sumFin_congr; intro q
      rw [← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_congr; intro i
      rw [← sumFin_mul_left, ← sumFin_mul_right]
    rw [hlhs, hrhs]
    have hswap : ∀ f : Fin m → Fin m → Fin m → Fin m → R,
        sumFin m (fun p => sumFin m (fun q => sumFin m (fun i => sumFin m (fun j => f p q i j)))) =
        sumFin m (fun i => sumFin m (fun j => sumFin m (fun p => sumFin m (fun q => f p q i j)))) := by
      intro f
      have s1 : sumFin m (fun p => sumFin m (fun q => sumFin m (fun i => sumFin m (fun j => f p q i j)))) =
                sumFin m (fun p => sumFin m (fun i => sumFin m (fun q => sumFin m (fun j => f p q i j)))) :=
        sumFin_congr (fun p => sumFin_swap m m (fun q i => sumFin m (fun j => f p q i j)))
      rw [s1, sumFin_swap]
      apply sumFin_congr; intro i
      have s2 : sumFin m (fun p => sumFin m (fun q => sumFin m (fun j => f p q i j))) =
                sumFin m (fun p => sumFin m (fun j => sumFin m (fun q => f p q i j))) :=
        sumFin_congr (fun p => sumFin_swap m m (fun q j => f p q i j))
      rw [s2, sumFin_swap]
    exact hswap _
  rw [heq]
  exact hXpsd w

/-- Constructive theorem 2: Congruence-SDD PSD pairing.
    If `C * M = L * S * L^T` over `Int` with `C > 0` and `S` symmetric diagonally dominant,
    then `0 ≤ 2 * C * ⟨M, X⟩` for every symmetric PSD `X` over `R`! -/
theorem frobInner_congruence_sdd_nonneg {m : Nat}
    (C : Int) (M L S : Fin m → Fin m → Int)
    (hSsym : ∀ p q, S p q = S q p)
    (hSDD : ∀ p, rowOffDiagAbs S p ≤ S p p)
    (hEq : ∀ i j, C * M i j = sumFinInt m (fun p => sumFinInt m (fun q => L i p * S p q * L j q)))
    (X : Fin m → Fin m → R) (hXsym : IsSym X) (hXpsd : IsPSD X) :
    rLe r0 (rMul (intCast (2 * C)) (frobInner (fun i j => intCast (M i j)) X)) := by
  have hbase := two_mul_frobInner_sdd_nonneg S hSsym hSDD (congMat L X) (congMat_sym L hXsym) (congMat_psd L hXpsd)
  -- Show frobInner S (congMat L X) = C * frobInner M X
  have heq : frobInner (fun p q => intCast (S p q)) (congMat L X) =
             rMul (intCast C) (frobInner (fun i j => intCast (M i j)) X) := by
    unfold frobInner congMat
    rw [← sumFin_mul_left]
    have h1 : sumFin m (fun p => sumFin m (fun q =>
                rMul (intCast (S p q))
                     (sumFin m (fun i => sumFin m (fun j => rMul (rMul (intCast (L i p)) (X i j)) (intCast (L j q))))))) =
              sumFin m (fun p => sumFin m (fun q =>
                sumFin m (fun i => sumFin m (fun j =>
                  rMul (intCast (L i p * S p q * L j q)) (X i j))))) := by
      apply sumFin_congr; intro p
      apply sumFin_congr; intro q
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro i
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro j
      rw [intCast_mul, intCast_mul]
      -- S_{pq} * ((L_{ip} * X_{ij}) * L_{jq}) = ((L_{ip} * S_{pq}) * L_{jq}) * X_{ij}
      rw [rMul_comm (intCast (L i p)) (X i j),
          rMul_assoc (X i j) (intCast (L i p)) (intCast (L j q)),
          rMul_comm (intCast (S p q)),
          rMul_assoc (X i j),
          rMul_comm (X i j),
          rMul_comm (rMul (intCast (L i p)) (intCast (L j q))) (intCast (S p q)),
          ← rMul_assoc (intCast (S p q)) (intCast (L i p)),
          rMul_comm (intCast (S p q)) (intCast (L i p))]
    rw [h1]
    -- Swap (p, q) with (i, j) via 4 elementary sumFin_swap steps
    have hswap1 : ∀ f : Fin m → Fin m → Fin m → Fin m → R,
        sumFin m (fun p => sumFin m (fun q => sumFin m (fun i => sumFin m (fun j => f p q i j)))) =
        sumFin m (fun i => sumFin m (fun j => sumFin m (fun p => sumFin m (fun q => f p q i j)))) := by
      intro f
      have s1 : sumFin m (fun p => sumFin m (fun q => sumFin m (fun i => sumFin m (fun j => f p q i j)))) =
                sumFin m (fun p => sumFin m (fun i => sumFin m (fun q => sumFin m (fun j => f p q i j)))) :=
        sumFin_congr (fun p => sumFin_swap m m (fun q i => sumFin m (fun j => f p q i j)))
      rw [s1, sumFin_swap]
      apply sumFin_congr; intro i
      have s2 : sumFin m (fun p => sumFin m (fun q => sumFin m (fun j => f p q i j))) =
                sumFin m (fun p => sumFin m (fun j => sumFin m (fun q => f p q i j))) :=
        sumFin_congr (fun p => sumFin_swap m m (fun q j => f p q i j))
      rw [s2, sumFin_swap]
    rw [hswap1]
    apply sumFin_congr; intro i
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro j
    have hfactor : sumFin m (fun p => sumFin m (fun q => rMul (intCast (L i p * S p q * L j q)) (X i j))) =
                   rMul (intCast (C * M i j)) (X i j) := by
      have hp : ∀ p, sumFin m (fun q => rMul (intCast (L i p * S p q * L j q)) (X i j)) =
                     rMul (intCast (sumFinInt m (fun q => L i p * S p q * L j q))) (X i j) := by
        intro p; rw [intCast_sumFinInt, sumFin_mul_right]
      rw [sumFin_congr hp, sumFin_mul_right, ← intCast_sumFinInt, ← hEq i j]
    rw [hfactor, intCast_mul, rMul_assoc]
  rw [intCast_mul, rMul_assoc, ← heq]
  exact hbase

/-- Constructive theorem 3: Universal Farkas Lemma over ANY `OrdCommRing R`. -/
theorem farkas_infeasible {m nEq nGe : Nat}
    (E : Fin nEq → Fin m → Int) (b : Fin nEq → Int)
    (G : Fin nGe → Fin m → Int)
    (y : Fin nEq → Int) (u : Fin nGe → Int)
    (hu_nn : ∀ k, 0 ≤ u k)
    (hc_nn : ∀ a, 0 ≤ sumFinInt nEq (fun j => y j * E j a) - sumFinInt nGe (fun k => u k * G k a))
    (hrhs_neg : sumFinInt nEq (fun j => y j * b j) < 0)
    (A : Fin m → R)
    (hA_nn : ∀ a, rLe r0 (A a))
    (hEq : ∀ j, sumFin m (fun a => rMul (intCast (E j a)) (A a)) = intCast (b j))
    (hGe : ∀ k, rLe r0 (sumFin m (fun a => rMul (intCast (G k a)) (A a)))) :
    False := by
  let c : Fin m → Int := fun a =>
    sumFinInt nEq (fun j => y j * E j a) - sumFinInt nGe (fun k => u k * G k a)
  have hLHS_nn : rLe r0 (sumFin m (fun a => rMul (intCast (c a)) (A a))) :=
    sumFin_nonneg (fun a => intCast_mul_nonneg_of_pos (hc_nn a) (hA_nn a))
  have hLHS_eq : sumFin m (fun a => rMul (intCast (c a)) (A a)) =
      rSub (sumFin nEq (fun j => rMul (intCast (y j)) (sumFin m (fun a => rMul (intCast (E j a)) (A a)))))
           (sumFin nGe (fun k => rMul (intCast (u k)) (sumFin m (fun a => rMul (intCast (G k a)) (A a))))) := by
    have hsplit : sumFin m (fun a => rMul (intCast (c a)) (A a)) =
        rSub (sumFin m (fun a => rMul (intCast (sumFinInt nEq (fun j => y j * E j a))) (A a)))
             (sumFin m (fun a => rMul (intCast (sumFinInt nGe (fun k => u k * G k a))) (A a))) := by
      rw [← sumFin_sub]
      apply sumFin_congr; intro a
      dsimp only [c]; rw [intCast_sub]; unfold rSub; rw [rRight_distrib, rNeg_mul]
    rw [hsplit]
    congr 1
    · have h1 : sumFin m (fun a => rMul (intCast (sumFinInt nEq (fun j => y j * E j a))) (A a)) =
                sumFin m (fun a => sumFin nEq (fun j => rMul (intCast (y j)) (rMul (intCast (E j a)) (A a)))) := by
        apply sumFin_congr; intro a
        rw [intCast_sumFinInt, ← sumFin_mul_right]
        apply sumFin_congr; intro j
        rw [intCast_mul, rMul_assoc]
      rw [h1, sumFin_swap]
      exact sumFin_congr (fun j => (sumFin_mul_left m _ _))
    · have h2 : sumFin m (fun a => rMul (intCast (sumFinInt nGe (fun k => u k * G k a))) (A a)) =
                sumFin m (fun a => sumFin nGe (fun k => rMul (intCast (u k)) (rMul (intCast (G k a)) (A a)))) := by
        apply sumFin_congr; intro a
        rw [intCast_sumFinInt, ← sumFin_mul_right]
        apply sumFin_congr; intro k
        rw [intCast_mul, rMul_assoc]
      rw [h2, sumFin_swap]
      exact sumFin_congr (fun k => (sumFin_mul_left m _ _))
  rw [hLHS_eq] at hLHS_nn
  have heq_val : sumFin nEq (fun j => rMul (intCast (y j)) (sumFin m (fun a => rMul (intCast (E j a)) (A a)))) =
                 intCast (sumFinInt nEq (fun j => y j * b j)) := by
    rw [intCast_sumFinInt]
    apply sumFin_congr; intro j
    rw [hEq j, intCast_mul]
  rw [heq_val] at hLHS_nn
  have huG_nn : rLe r0 (sumFin nGe (fun k => rMul (intCast (u k)) (sumFin m (fun a => rMul (intCast (G k a)) (A a))))) :=
    sumFin_nonneg (fun k => intCast_mul_nonneg_of_pos (hu_nn k) (hGe k))
  have hle_rhs : rLe (rSub (intCast (sumFinInt nEq (fun j => y j * b j)))
                           (sumFin nGe (fun k => rMul (intCast (u k)) (sumFin m (fun a => rMul (intCast (G k a)) (A a))))))
                     (intCast (sumFinInt nEq (fun j => y j * b j))) := by
    unfold rSub
    have hn := rNeg_nonpos_of_nonneg huG_nn
    have hadd := rAdd_le_add_left (intCast (sumFinInt nEq (fun j => y j * b j))) hn
    rw [rAdd_zero] at hadd
    exact hadd
  have hzero_le_neg : rLe r0 (intCast (sumFinInt nEq (fun j => y j * b j))) :=
    OrdCommRing.le_trans hLHS_nn hle_rhs
  have hneg_lt_zero : rLt (intCast (sumFinInt nEq (fun j => y j * b j)) : R) r0 :=
    intCast_neg_lt_zero hrhs_neg
  exact rNot_le_of_lt hneg_lt_zero hzero_le_neg

/-- Constructive theorem 4: Universal Multi-Block PT-SDP Weak Duality over ANY `OrdCommRing R`.
    Uses a common positive scale `C > 0` for congruence-SDD certificates of `W` and `Z`. -/
theorem block_sdp_infeasible {nBlk nEq nUb : Nat}
    (dim : Fin nBlk → Nat)
    -- Linear primal constraints
    (Aeq : Fin nEq → (b : Fin nBlk) → Fin (dim b) → Fin (dim b) → Int)
    (beq : Fin nEq → Int)
    (Aub : Fin nUb → (b : Fin nBlk) → Fin (dim b) → Fin (dim b) → Int)
    -- Linear partial-transpose operator PT_bp(X)_{pq} = ∑_b ∑_{ij} PT_coef(bp,p,q,b,i,j) X_{b,i,j}
    (PT : (bp : Fin nBlk) → Fin (dim bp) → Fin (dim bp) →
          (b : Fin nBlk) → Fin (dim b) → Fin (dim b) → Int)
    -- Integer dual certificate
    (y : Fin nEq → Int) (lam : Fin nUb → Int)
    (W Z : (b : Fin nBlk) → Fin (dim b) → Fin (dim b) → Int)
    (CW CZ : Int) (hCW : 0 < CW) (hCZ : 0 < CZ)
    (LW SW LZ SZ : (b : Fin nBlk) → Fin (dim b) → Fin (dim b) → Int)
    (hlam_nn : ∀ u, 0 ≤ lam u)
    (hSW_sym : ∀ b p q, SW b p q = SW b q p)
    (hSW_sdd : ∀ b p, rowOffDiagAbs (SW b) p ≤ SW b p p)
    (hW_eq : ∀ b i j, CW * W b i j =
      sumFinInt (dim b) (fun p => sumFinInt (dim b) (fun q => LW b i p * SW b p q * LW b j q)))
    (hSZ_sym : ∀ b p q, SZ b p q = SZ b q p)
    (hSZ_sdd : ∀ b p, rowOffDiagAbs (SZ b) p ≤ SZ b p p)
    (hZ_eq : ∀ b i j, CZ * Z b i j =
      sumFinInt (dim b) (fun p => sumFinInt (dim b) (fun q => LZ b i p * SZ b p q * LZ b j q)))
    -- Exact adjoint identity: A_eq^T y - A_ub^T lam - PT^T W = Z
    (hAdj : ∀ b i j,
      sumFinInt nEq (fun r => y r * Aeq r b i j)
      - sumFinInt nUb (fun u => lam u * Aub u b i j)
      - sumFinInt nBlk (fun bp => sumFinInt (dim bp) (fun p => sumFinInt (dim bp) (fun q =>
          W bp p q * PT bp p q b i j)))
      = Z b i j)
    (hObj : sumFinInt nEq (fun r => y r * beq r) < 0)
    -- Primal feasible point X over R
    (X : (b : Fin nBlk) → Fin (dim b) → Fin (dim b) → R)
    (hX_sym : ∀ b, IsSym (X b))
    (hX_psd : ∀ b, IsPSD (X b))
    (hPT_sym : ∀ bp, IsSym (fun p q =>
      sumFin nBlk (fun b => frobInner (fun i j => (intCast (PT bp p q b i j) : R)) (X b))))
    (hPT_psd : ∀ bp, IsPSD (fun p q =>
      sumFin nBlk (fun b => frobInner (fun i j => (intCast (PT bp p q b i j) : R)) (X b))))
    (hPrimalEq : ∀ r, sumFin nBlk (fun b => frobInner (fun i j => intCast (Aeq r b i j)) (X b)) = intCast (beq r))
    (hPrimalUb : ∀ u, rLe r0 (sumFin nBlk (fun b => frobInner (fun i j => intCast (Aub u b i j)) (X b)))) :
    False := by
  let scale : Int := 2 * CW * CZ
  have hscale_pos : 0 < scale := by
    have h1 : 0 < 2 * CW := Int.mul_pos (by decide) hCW
    exact Int.mul_pos h1 hCZ
  -- 1. 0 ≤ scale * ∑_b ⟨Z b, X b⟩
  have hZ_nn : rLe r0 (rMul (intCast scale) (sumFin nBlk (fun b => frobInner (fun i j => intCast (Z b i j)) (X b)))) := by
    rw [← sumFin_mul_left]
    apply sumFin_nonneg; intro b
    have h1 := frobInner_congruence_sdd_nonneg CZ (Z b) (LZ b) (SZ b) (hSZ_sym b) (hSZ_sdd b) (hZ_eq b)
                 (X b) (hX_sym b) (hX_psd b)
    have h2 := intCast_mul_nonneg_of_pos (c := CW) (Int.le_of_lt hCW) h1
    have hsc : rMul (intCast CW) (rMul (intCast (2 * CZ)) (frobInner (fun i j => intCast (Z b i j)) (X b))) =
               rMul (intCast scale) (frobInner (fun i j => intCast (Z b i j)) (X b)) := by
      rw [← rMul_assoc, ← intCast_mul]
      have hz : CW * (2 * CZ) = scale := by dsimp only [scale]; rw [Int.mul_comm CW, Int.mul_assoc, Int.mul_comm CZ, ← Int.mul_assoc]
      rw [hz]
    rw [← hsc]; exact h2
  -- 2. 0 ≤ scale * ∑_bp ⟨W bp, PT_bp(X)⟩
  let PTX : (bp : Fin nBlk) → Fin (dim bp) → Fin (dim bp) → R :=
    fun bp p q => sumFin nBlk (fun b => frobInner (fun i j => intCast (PT bp p q b i j)) (X b))
  have hW_nn : rLe r0 (rMul (intCast scale) (sumFin nBlk (fun bp => frobInner (fun p q => intCast (W bp p q)) (PTX bp)))) := by
    rw [← sumFin_mul_left]
    apply sumFin_nonneg; intro bp
    have h1 := frobInner_congruence_sdd_nonneg CW (W bp) (LW bp) (SW bp) (hSW_sym bp) (hSW_sdd bp) (hW_eq bp)
                 (PTX bp) (hPT_sym bp) (hPT_psd bp)
    have h2 := intCast_mul_nonneg_of_pos (c := CZ) (Int.le_of_lt hCZ) h1
    have hsc : rMul (intCast CZ) (rMul (intCast (2 * CW)) (frobInner (fun p q => intCast (W bp p q)) (PTX bp))) =
               rMul (intCast scale) (frobInner (fun p q => intCast (W bp p q)) (PTX bp)) := by
      rw [← rMul_assoc, ← intCast_mul]
      have hz : CZ * (2 * CW) = scale := by dsimp only [scale]; rw [Int.mul_comm CZ]
      rw [hz]
    rw [← hsc]; exact h2
  -- 3. 0 ≤ scale * ∑_u lam_u * ⟨Aub u, X⟩
  have hUb_nn : rLe r0 (rMul (intCast scale) (sumFin nUb (fun u =>
      rMul (intCast (lam u)) (sumFin nBlk (fun b => frobInner (fun i j => intCast (Aub u b i j)) (X b)))))) := by
    apply intCast_mul_nonneg_of_pos (Int.le_of_lt hscale_pos)
    exact sumFin_nonneg (fun u => intCast_mul_nonneg_of_pos (hlam_nn u) (hPrimalUb u))
  -- 4. Adjoint identity: ∑_b ⟨Z b, X b⟩ + ∑_u lam_u ⟨Aub u, X⟩ + ∑_bp ⟨W bp, PTX bp⟩ = ∑_r y_r beq_r
  have hIdentity :
      rAdd (rAdd (sumFin nBlk (fun b => frobInner (fun i j => intCast (Z b i j)) (X b)))
                 (sumFin nUb (fun u => rMul (intCast (lam u)) (sumFin nBlk (fun b => frobInner (fun i j => intCast (Aub u b i j)) (X b))))))
           (sumFin nBlk (fun bp => frobInner (fun p q => intCast (W bp p q)) (PTX bp)))
      = intCast (sumFinInt nEq (fun r => y r * beq r)) := by
    -- Express each of the 3 terms + RHS as ∑_b ∑_i ∑_j (coeff) * X_{b,i,j}
    have hEqSum : intCast (sumFinInt nEq (fun r => y r * beq r)) =
        sumFin nBlk (fun b => sumFin (dim b) (fun i => sumFin (dim b) (fun j =>
          rMul (intCast (sumFinInt nEq (fun r => y r * Aeq r b i j))) (X b i j)))) := by
      rw [intCast_sumFinInt]
      have h1 : sumFin nEq (fun r => intCast (y r * beq r)) =
                sumFin nEq (fun r => sumFin nBlk (fun b => sumFin (dim b) (fun i => sumFin (dim b) (fun j =>
                  rMul (intCast (y r * Aeq r b i j)) (X b i j))))) := by
        apply sumFin_congr; intro r
        rw [intCast_mul, ← hPrimalEq r, ← sumFin_mul_left]
        apply sumFin_congr; intro b
        unfold frobInner; rw [← sumFin_mul_left]
        apply sumFin_congr; intro i
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro j
        rw [intCast_mul, rMul_assoc]
      rw [h1, sumFin_swap]
      apply sumFin_congr; intro b
      rw [sumFin_swap]
      apply sumFin_congr; intro i
      rw [sumFin_swap]
      apply sumFin_congr; intro j
      rw [intCast_sumFinInt, sumFin_mul_right]
    have hUbSum : sumFin nUb (fun u => rMul (intCast (lam u)) (sumFin nBlk (fun b => frobInner (fun i j => intCast (Aub u b i j)) (X b)))) =
        sumFin nBlk (fun b => sumFin (dim b) (fun i => sumFin (dim b) (fun j =>
          rMul (intCast (sumFinInt nUb (fun u => lam u * Aub u b i j))) (X b i j)))) := by
      have h1 : sumFin nUb (fun u => rMul (intCast (lam u)) (sumFin nBlk (fun b => frobInner (fun i j => intCast (Aub u b i j)) (X b)))) =
                sumFin nUb (fun u => sumFin nBlk (fun b => sumFin (dim b) (fun i => sumFin (dim b) (fun j =>
                  rMul (intCast (lam u * Aub u b i j)) (X b i j))))) := by
        apply sumFin_congr; intro u
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro b
        unfold frobInner; rw [← sumFin_mul_left]
        apply sumFin_congr; intro i
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro j
        rw [intCast_mul, rMul_assoc]
      rw [h1, sumFin_swap]
      apply sumFin_congr; intro b
      rw [sumFin_swap]
      apply sumFin_congr; intro i
      rw [sumFin_swap]
      apply sumFin_congr; intro j
      rw [intCast_sumFinInt, sumFin_mul_right]
    have hWSum : sumFin nBlk (fun bp => frobInner (fun p q => intCast (W bp p q)) (PTX bp)) =
        sumFin nBlk (fun b => sumFin (dim b) (fun i => sumFin (dim b) (fun j =>
          rMul (intCast (sumFinInt nBlk (fun bp => sumFinInt (dim bp) (fun p => sumFinInt (dim bp) (fun q =>
            W bp p q * PT bp p q b i j))))) (X b i j)))) := by
      -- Expand frobInner W PTX
      have h1 : sumFin nBlk (fun bp => frobInner (fun p q => intCast (W bp p q)) (PTX bp)) =
                sumFin nBlk (fun bp => sumFin nBlk (fun b => sumFin (dim b) (fun i => sumFin (dim b) (fun j =>
                  rMul (intCast (sumFinInt (dim bp) (fun p => sumFinInt (dim bp) (fun q =>
                    W bp p q * PT bp p q b i j)))) (X b i j))))) := by
        apply sumFin_congr; intro bp
        dsimp only [frobInner, PTX]
        have hp : sumFin (dim bp) (fun p => sumFin (dim bp) (fun q =>
                    rMul (intCast (W bp p q)) (sumFin nBlk (fun b => sumFin (dim b) (fun i => sumFin (dim b) (fun j =>
                      rMul (intCast (PT bp p q b i j)) (X b i j))))))) =
                  sumFin (dim bp) (fun p => sumFin (dim bp) (fun q =>
                    sumFin nBlk (fun b => sumFin (dim b) (fun i => sumFin (dim b) (fun j =>
                      rMul (intCast (W bp p q * PT bp p q b i j)) (X b i j)))))) := by
          apply sumFin_congr; intro p; apply sumFin_congr; intro q
          rw [← sumFin_mul_left]; apply sumFin_congr; intro b
          rw [← sumFin_mul_left]; apply sumFin_congr; intro i
          rw [← sumFin_mul_left]; apply sumFin_congr; intro j
          rw [intCast_mul, rMul_assoc]
        rw [hp]
        -- Swap (p, q) past (b, i, j)
        have hq : sumFin (dim bp) (fun p => sumFin (dim bp) (fun q =>
                    sumFin nBlk (fun b => sumFin (dim b) (fun i => sumFin (dim b) (fun j =>
                      rMul (intCast (W bp p q * PT bp p q b i j)) (X b i j)))))) =
                  sumFin (dim bp) (fun p => sumFin nBlk (fun b => sumFin (dim b) (fun i => sumFin (dim b) (fun j =>
                    sumFin (dim bp) (fun q => rMul (intCast (W bp p q * PT bp p q b i j)) (X b i j)))))) := by
          apply sumFin_congr; intro p
          rw [sumFin_swap]; apply sumFin_congr; intro b
          rw [sumFin_swap]; apply sumFin_congr; intro i
          rw [sumFin_swap]
        rw [hq, sumFin_swap]; apply sumFin_congr; intro b
        rw [sumFin_swap]; apply sumFin_congr; intro i
        rw [sumFin_swap]; apply sumFin_congr; intro j
        have hinner : sumFin (dim bp) (fun p => sumFin (dim bp) (fun q =>
                        rMul (intCast (W bp p q * PT bp p q b i j)) (X b i j))) =
                      rMul (intCast (sumFinInt (dim bp) (fun p => sumFinInt (dim bp) (fun q =>
                        W bp p q * PT bp p q b i j)))) (X b i j) := by
          have hp2 : ∀ p, sumFin (dim bp) (fun q => rMul (intCast (W bp p q * PT bp p q b i j)) (X b i j)) =
                          rMul (intCast (sumFinInt (dim bp) (fun q => W bp p q * PT bp p q b i j))) (X b i j) := by
            intro p; rw [intCast_sumFinInt, sumFin_mul_right]
          rw [sumFin_congr hp2, sumFin_mul_right, ← intCast_sumFinInt]
        exact hinner
      rw [h1, sumFin_swap]
      apply sumFin_congr; intro b
      rw [sumFin_swap]; apply sumFin_congr; intro i
      rw [sumFin_swap]; apply sumFin_congr; intro j
      rw [intCast_sumFinInt, sumFin_mul_right]
    rw [hEqSum, hUbSum, hWSum]
    unfold frobInner
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro b
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro i
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro j
    rw [← rRight_distrib, ← rRight_distrib, ← intCast_add, ← intCast_add]
    have hcoeff : Z b i j + sumFinInt nUb (fun u => lam u * Aub u b i j) +
        sumFinInt nBlk (fun bp => sumFinInt (dim bp) (fun p => sumFinInt (dim bp) (fun q =>
          W bp p q * PT bp p q b i j))) =
        sumFinInt nEq (fun r => y r * Aeq r b i j) := by
      rw [← hAdj b i j, Int.add_right_comm, Int.sub_add_cancel, Int.sub_add_cancel]
    rw [hcoeff]
  -- 5. Combine: 0 ≤ scale * (Z + Ub + W) = scale * obj < 0, contradiction!
  have hLHS_nn : rLe (r0 : R) (rMul (intCast scale) (intCast (sumFinInt nEq (fun r => y r * beq r)))) := by
    rw [← hIdentity, rLeft_distrib, rLeft_distrib]
    have h12 := rAdd_le_add hZ_nn hUb_nn
    rw [rAdd_zero] at h12
    have h123 := rAdd_le_add h12 hW_nn
    rw [rAdd_zero] at h123
    exact h123
  have hRHS_neg : rLt (rMul (intCast scale) (intCast (sumFinInt nEq (fun r => y r * beq r))) : R) r0 :=
    intCast_mul_lt_zero_of_pos_lt hscale_pos (intCast_neg_lt_zero hObj)
  exact rNot_le_of_lt hRHS_neg hLHS_nn

/-- Constructive theorem 5: Complex-to-Real Averaging.
    A complex Hermitian matrix `H = A + i B` (`A` symmetric, `B` skew-symmetric)
    is Hermitian PSD iff `∀ u v, 0 ≤ u^T A u + v^T A v + 2 u^T B v`.
    Setting `v = 0` immediately yields `IsPSD A` (its real part is real symmetric PSD!). -/
def IsHermPSD {m : Nat} (A B : Fin m → Fin m → R) : Prop :=
  ∀ u v : Fin m → R,
    rLe r0 (rAdd (rAdd (quadForm A u) (quadForm A v)) (rMul (intCast 2) (bilinForm B u v)))

theorem complex_to_real_averaging {m : Nat} {A B : Fin m → Fin m → R}
    (hHerm : IsHermPSD A B) : IsPSD A := by
  intro u
  have h := hHerm u (fun _ => r0)
  have hq0 : quadForm A (fun _ => r0) = r0 := by
    unfold quadForm
    have h1 : ∀ i, sumFin m (fun j => rMul (rMul (r0 : R) (A i j)) r0) = r0 := by
      intro i
      have h2 : sumFin m (fun j => rMul (rMul (r0 : R) (A i j)) r0) = sumFin m (fun _ => (r0 : R)) :=
        sumFin_congr (fun j => by rw [rMul_zero])
      rw [h2, sumFin_zero]
    rw [sumFin_congr h1, sumFin_zero]
  have hb0 : bilinForm B u (fun _ => r0) = r0 := by
    unfold bilinForm
    have h1 : ∀ i, sumFin m (fun j => rMul (rMul (u i) (B i j)) r0) = r0 := by
      intro i
      have h2 : sumFin m (fun j => rMul (rMul (u i) (B i j)) r0) = sumFin m (fun _ => (r0 : R)) :=
        sumFin_congr (fun j => by rw [rMul_zero])
      rw [h2, sumFin_zero]
    rw [sumFin_congr h1, sumFin_zero]
  rw [hq0, hb0, rAdd_zero, rMul_zero, rAdd_zero] at h
  exact h

/-- Constructive theorem 6: Parity-Block Splitting under a diagonal involution `F_i ∈ {-1, 1}`.
    If `F_i * X_{ij} * F_j = X_{ij}` and `F_i ≠ F_j`, then `X_{ij} = 0`; moreover any
    principal submatrix indexed by an injection `idx : Fin k → Fin m` inherits `IsPSD`. -/
theorem parity_block_vanish {m : Nat} (F : Fin m → Int) (hF : ∀ i, F i = 1 ∨ F i = -1)
    {X : Fin m → Fin m → R} (hInv : ∀ i j, rMul (rMul (intCast (F i)) (X i j)) (intCast (F j)) = X i j)
    {i j : Fin m} (hne : F i ≠ F j) : X i j = r0 := by
  have hprod : F i * F j = -1 := by
    rcases hF i with hi | hi <;> rcases hF j with hj | hj
    · exact False.elim (hne (by rw [hi, hj]))
    · rw [hi, hj]; decide
    · rw [hi, hj]; decide
    · exact False.elim (hne (by rw [hi, hj]))
  have hneg : rNeg (X i j) = X i j := by
    have h := hInv i j
    rw [rMul_comm (intCast (F i)) (X i j), rMul_assoc,
        ← intCast_mul, hprod, rMul_comm (X i j)] at h
    have hm1 : (intCast (-1) : R) = rNeg r1 := by rw [intCast_neg, intCast_one]
    rw [hm1, rNeg_mul, rOne_mul] at h
    exact h
  have h2 : rMul (intCast 2) (X i j) = r0 := by
    have h2e : (2 : Int) = 1 + 1 := rfl
    rw [h2e, intCast_add, intCast_one, rRight_distrib, rOne_mul]
    calc rAdd (X i j) (X i j)
        = rAdd (X i j) (rNeg (X i j)) := by rw [hneg]
      _ = r0 := rAdd_neg (X i j)
  exact intCast_pos_mul_eq_zero (c := 2) (by decide) h2

/-- Principal submatrix of a PSD matrix is PSD. -/
theorem principal_submatrix_psd {m k : Nat} (idx : Fin k → Fin m)
    (hinj : ∀ a b, idx a = idx b → a = b)
    {X : Fin m → Fin m → R} (hX : IsPSD X) :
    IsPSD (fun a b => X (idx a) (idx b)) := by
  intro v
  -- Lift v : Fin k → R to w : Fin m → R via w_i = ∑_a deltaR i (idx a) * v_a
  let w : Fin m → R := fun i => sumFin k (fun a => rMul (deltaR i (idx a)) (v a))
  have heq : quadForm (fun a b => X (idx a) (idx b)) v = quadForm X w := by
    unfold quadForm
    have hrhs : sumFin m (fun i => sumFin m (fun j => rMul (rMul (w i) (X i j)) (w j))) =
                sumFin k (fun a => sumFin k (fun b =>
                  rMul (rMul (v a) (X (idx a) (idx b))) (v b))) := by
      have hexp : ∀ i j,
          rMul (rMul (w i) (X i j)) (w j) =
          sumFin k (fun a => sumFin k (fun b =>
            rMul (deltaR i (idx a)) (rMul (deltaR j (idx b)) (rMul (rMul (v a) (X i j)) (v b))))) := by
        intro i j
        dsimp only [w]
        rw [← sumFin_mul_right, ← sumFin_mul_right]
        apply sumFin_congr; intro a
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro b
        calc rMul (rMul (rMul (deltaR i (idx a)) (v a)) (X i j)) (rMul (deltaR j (idx b)) (v b))
            = rMul (deltaR i (idx a)) (rMul (rMul (v a) (X i j)) (rMul (deltaR j (idx b)) (v b))) := by
                rw [rMul_assoc (deltaR i (idx a)) (v a) (X i j), rMul_assoc (deltaR i (idx a))]
          _ = rMul (deltaR i (idx a)) (rMul (deltaR j (idx b)) (rMul (rMul (v a) (X i j)) (v b))) := by
                congr 1
                rw [rMul_comm (rMul (v a) (X i j)) (rMul (deltaR j (idx b)) (v b)),
                    rMul_assoc (deltaR j (idx b)) (v b),
                    rMul_comm (v b) (rMul (v a) (X i j))]
      have h1 : sumFin m (fun i => sumFin m (fun j => rMul (rMul (w i) (X i j)) (w j))) =
                sumFin m (fun i => sumFin m (fun j =>
                  sumFin k (fun a => sumFin k (fun b =>
                    rMul (deltaR i (idx a)) (rMul (deltaR j (idx b)) (rMul (rMul (v a) (X i j)) (v b))))))) :=
        sumFin_congr (fun i => sumFin_congr (fun j => hexp i j))
      rw [h1]
      -- Swap (i, j) inside (a, b)
      have hs1 : sumFin m (fun i => sumFin m (fun j => sumFin k (fun a => sumFin k (fun b =>
                   rMul (deltaR i (idx a)) (rMul (deltaR j (idx b)) (rMul (rMul (v a) (X i j)) (v b))))))) =
                 sumFin k (fun a => sumFin k (fun b => sumFin m (fun i => sumFin m (fun j =>
                   rMul (deltaR i (idx a)) (rMul (deltaR j (idx b)) (rMul (rMul (v a) (X i j)) (v b))))))) := by
        have t1 : sumFin m (fun i => sumFin m (fun j => sumFin k (fun a => sumFin k (fun b =>
                    rMul (deltaR i (idx a)) (rMul (deltaR j (idx b)) (rMul (rMul (v a) (X i j)) (v b))))))) =
                  sumFin m (fun i => sumFin k (fun a => sumFin m (fun j => sumFin k (fun b =>
                    rMul (deltaR i (idx a)) (rMul (deltaR j (idx b)) (rMul (rMul (v a) (X i j)) (v b))))))) :=
          sumFin_congr (fun i => sumFin_swap m k _)
        rw [t1, sumFin_swap]
        apply sumFin_congr; intro a
        have t2 : sumFin m (fun i => sumFin m (fun j => sumFin k (fun b =>
                    rMul (deltaR i (idx a)) (rMul (deltaR j (idx b)) (rMul (rMul (v a) (X i j)) (v b)))))) =
                  sumFin m (fun i => sumFin k (fun b => sumFin m (fun j =>
                    rMul (deltaR i (idx a)) (rMul (deltaR j (idx b)) (rMul (rMul (v a) (X i j)) (v b)))))) :=
          sumFin_congr (fun i => sumFin_swap m k _)
        rw [t2, sumFin_swap]
      rw [hs1]
      apply sumFin_congr; intro a
      apply sumFin_congr; intro b
      have hinner : sumFin m (fun i => sumFin m (fun j =>
                      rMul (deltaR i (idx a)) (rMul (deltaR j (idx b)) (rMul (rMul (v a) (X i j)) (v b))))) =
                    sumFin m (fun i => rMul (deltaR i (idx a)) (rMul (rMul (v a) (X i (idx b))) (v b))) := by
        apply sumFin_congr; intro i
        rw [sumFin_mul_left, sumFin_delta_left]
      rw [hinner, sumFin_delta_left]
    exact hrhs.symm
  let _ := hinj
  rw [heq]
  exact hX w

/-- Constructive theorem 7: Exact linear span reduction of Knill-Laflamme quadratic forms.
    If `a : Fin n → R` vanishes on pivot quadratic forms `Piv_0, ..., Piv_{r-1}`, and
    `d * Q = ∑_k c_k * Piv_k` with `d > 0`, then `quadForm Q a = 0`. -/
theorem kl_span_reduction {n r : Nat}
    (Piv : Fin r → Fin n → Fin n → Int)
    (Q : Fin n → Fin n → Int)
    (d : Int) (hd : 0 < d) (c : Fin r → Int)
    (hSpan : ∀ i j, d * Q i j = sumFinInt r (fun k => c k * Piv k i j))
    (a : Fin n → R)
    (hZero : ∀ k, quadForm (fun i j => intCast (Piv k i j)) a = r0) :
    quadForm (fun i j => intCast (Q i j)) a = r0 := by
  apply intCast_pos_mul_eq_zero hd
  unfold quadForm
  rw [← sumFin_mul_left]
  have h1 : sumFin n (fun i => rMul (intCast d) (sumFin n (fun j => rMul (rMul (a i) (intCast (Q i j))) (a j)))) =
            sumFin r (fun k => rMul (intCast (c k)) (quadForm (fun i j => intCast (Piv k i j)) a)) := by
    have hstep : sumFin n (fun i => rMul (intCast d) (sumFin n (fun j => rMul (rMul (a i) (intCast (Q i j))) (a j)))) =
                 sumFin n (fun i => sumFin n (fun j => sumFin r (fun k =>
                   rMul (intCast (c k)) (rMul (rMul (a i) (intCast (Piv k i j))) (a j))))) := by
      apply sumFin_congr; intro i
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro j
      have hdq : rMul (intCast d) (rMul (rMul (a i) (intCast (Q i j))) (a j)) =
                 rMul (rMul (a i) (intCast (d * Q i j))) (a j) := by
        rw [intCast_mul, ← rMul_assoc, ← rMul_assoc,
            rMul_comm (intCast d) (a i), rMul_assoc (a i) (intCast d)]
      rw [hdq, hSpan i j, intCast_sumFinInt, ← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_congr; intro k
      rw [intCast_mul, ← rMul_assoc, ← rMul_assoc,
          rMul_comm (a i) (intCast (c k)), rMul_assoc (intCast (c k)) (a i),
          rMul_assoc (intCast (c k))]
    rw [hstep]
    have hswap : sumFin n (fun i => sumFin n (fun j => sumFin r (fun k =>
                   rMul (intCast (c k)) (rMul (rMul (a i) (intCast (Piv k i j))) (a j))))) =
                 sumFin r (fun k => sumFin n (fun i => sumFin n (fun j =>
                   rMul (intCast (c k)) (rMul (rMul (a i) (intCast (Piv k i j))) (a j))))) := by
      have t1 : sumFin n (fun i => sumFin n (fun j => sumFin r (fun k =>
                  rMul (intCast (c k)) (rMul (rMul (a i) (intCast (Piv k i j))) (a j))))) =
                sumFin n (fun i => sumFin r (fun k => sumFin n (fun j =>
                  rMul (intCast (c k)) (rMul (rMul (a i) (intCast (Piv k i j))) (a j))))) :=
        sumFin_congr (fun i => sumFin_swap n r _)
      rw [t1, sumFin_swap]
    rw [hswap]
    apply sumFin_congr; intro k
    unfold quadForm
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro i
    rw [← sumFin_mul_left]
  rw [h1]
  have h0 : sumFin r (fun k => rMul (intCast (c k)) (quadForm (fun i j => intCast (Piv k i j)) a)) =
            sumFin r (fun _ => (r0 : R)) :=
    sumFin_congr (fun k => by rw [hZero k, rMul_zero])
  rw [h0, sumFin_zero]

end ConicLemmas
end PIN19
