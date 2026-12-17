import PIN19.RacahLP
set_option maxHeartbeats 800000

/-!
# Congruence-SDD Checker and Bridge Theorem for n = 18, K = 2, d = 5
-/

namespace PIN19.N18DualCert

open PIN19.RacahLP (matGet)

structure CongSDDBlock where
  m : Nat
  C : Int
  M : List (List Int)
  L : List (List Int)
  S : List (List Int)

def checkCongSDD (blk : CongSDDBlock) : Bool :=
  let m := blk.m
  blk.C > 0 &&
  (List.range m).all (fun p =>
    let offAbs := (List.range m).foldl (fun acc q =>
      acc + if decide (p = q) then 0 else Int.ofNat (matGet blk.S p q).natAbs) 0
    offAbs ≤ matGet blk.S p p &&
    (List.range m).all fun q => decide (matGet blk.S p q = matGet blk.S q p)) &&
  (List.range m).all (fun i =>
    (List.range m).all fun j =>
      let rhs := (List.range m).foldl (fun acc p =>
        acc + (List.range m).foldl (fun acc2 q =>
          acc2 + matGet blk.L i p * matGet blk.S p q * matGet blk.L j q) 0) 0
      decide (blk.C * matGet blk.M i j = rhs))

theorem block_psd_pairing_of_check {R : Type} [OrdCommRing R]
    (blk : CongSDDBlock) (hchk : checkCongSDD blk = true)
    (X : Fin blk.m → Fin blk.m → R) (hXsym : IsSym X) (hXpsd : IsPSD X) :
    rLe r0 (rMul (intCast (2 * blk.C)) (frobInner (fun i j => intCast (matGet blk.M i.val j.val)) X)) := by
  unfold checkCongSDD at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_, hS⟩, hEq⟩
  apply frobInner_congruence_sdd_nonneg blk.C
    (fun i j => matGet blk.M i.val j.val)
    (fun i j => matGet blk.L i.val j.val)
    (fun i j => matGet blk.S i.val j.val)
    ?_ ?_ ?_ X hXsym hXpsd
  · intro p q
    have hp := List.all_eq_true.mp hS p.val (List.mem_range.mpr p.isLt)
    simp only [Bool.and_eq_true] at hp
    have hpq := List.all_eq_true.mp hp.2 q.val (List.mem_range.mpr q.isLt)
    exact decide_eq_true_eq.mp hpq
  · intro p
    have hp := List.all_eq_true.mp hS p.val (List.mem_range.mpr p.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    unfold rowOffDiagAbs
    rw [PIN19.RacahLP.sumFinInt_eq_foldl]
    have hgen : ∀ (l : List Nat) (acc : Int), (∀ x ∈ l, x < blk.m) →
        l.foldl (fun acc q => acc + if h : q < blk.m then (if p = ⟨q, h⟩ then 0 else Int.ofNat (matGet blk.S p.val q).natAbs) else 0) acc =
        l.foldl (fun acc q => acc + if p.val = q then 0 else Int.ofNat (matGet blk.S p.val q).natAbs) acc := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons x xs ihx =>
        intro acc hmem
        have hxm : x < blk.m := hmem x List.mem_cons_self
        simp only [List.foldl_cons, hxm, ↓reduceDIte]
        cases decEq p.val x with
        | isTrue hpx =>
          have hpeq : p = ⟨x, hxm⟩ := Fin.ext hpx
          have hstep : (if p = ⟨x, hxm⟩ then (0 : Int) else Int.ofNat (matGet blk.S p.val x).natAbs) =
                       (if p.val = x then 0 else Int.ofNat (matGet blk.S p.val x).natAbs) := by
            simp only [hpeq, ↓reduceIte]
          rw [hstep]
          exact ihx _ (fun y hy => hmem y (List.mem_cons_of_mem x hy))
        | isFalse hpx =>
          have hpne : p ≠ ⟨x, hxm⟩ := fun h => hpx (congrArg Fin.val h)
          simp only [hpne, hpx, ↓reduceIte]
          exact ihx _ (fun y hy => hmem y (List.mem_cons_of_mem x hy))
    rw [hgen (List.range blk.m) 0 (fun x hx => List.mem_range.mp hx)]
    exact hp.1
  · intro i j
    have hi := List.all_eq_true.mp hEq i.val (List.mem_range.mpr i.isLt)
    have hij := List.all_eq_true.mp hi j.val (List.mem_range.mpr j.isLt)
    have heq := decide_eq_true_eq.mp hij
    rw [heq, PIN19.RacahLP.sumFinInt_eq_foldl]
    have hinner : ∀ (p : Fin blk.m),
        sumFinInt blk.m (fun q => matGet blk.L i.val p.val * matGet blk.S p.val q.val * matGet blk.L j.val q.val) =
        (List.range blk.m).foldl (fun acc2 q => acc2 + matGet blk.L i.val p.val * matGet blk.S p.val q * matGet blk.L j.val q) 0 := by
      intro p; rw [PIN19.RacahLP.sumFinInt_eq_foldl]
      exact PIN19.RacahLP.foldl_dite_range blk.m (fun q => matGet blk.L i.val p.val * matGet blk.S p.val q * matGet blk.L j.val q)
    have hgen : ∀ (l : List Nat) (acc : Int), (∀ x ∈ l, x < blk.m) →
        l.foldl (fun acc p => acc + if _h : p < blk.m then sumFinInt blk.m (fun q => matGet blk.L i.val p * matGet blk.S p q.val * matGet blk.L j.val q.val) else 0) acc =
        l.foldl (fun acc p => acc + (List.range blk.m).foldl (fun acc2 q => acc2 + matGet blk.L i.val p * matGet blk.S p q * matGet blk.L j.val q) 0) acc := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons x xs ihx =>
        intro acc hmem
        have hxm : x < blk.m := hmem x List.mem_cons_self
        simp only [List.foldl_cons, hxm, ↓reduceDIte]
        rw [hinner ⟨x, hxm⟩]
        exact ihx _ (fun y hy => hmem y (List.mem_cons_of_mem x hy))
    rw [hgen (List.range blk.m) 0 (fun x hx => List.mem_range.mp hx)]

end PIN19.N18DualCert
