/-!
# Ordered Commutative Rings and Finite Sums (Pure-Init Lean 4.36.0)

Constructive foundation for universal Farkas duality, multi-block conic/SDP
weak duality, complex-to-real averaging, parity splitting, and Knill-Laflamme
quadratic-form span reduction over any ordered commutative ring `R` (covering
`ℝ`, `ℚ`, and `ℤ` simultaneously) with zero Mathlib and zero `Classical.choice`.
-/

namespace PIN19

/-- An ordered commutative integral ring with `0 < 1`. -/
class OrdCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ {a b} c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  zero_lt_one : lt zero one
  add_lt_add_left : ∀ {a b} c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)
  mul_eq_zero_of_pos : ∀ {c x}, lt zero c → mul c x = zero → x = zero

section RingLemmas
variable {R : Type} [OrdCommRing R]

abbrev r0 : R := OrdCommRing.zero
abbrev r1 : R := OrdCommRing.one
abbrev rAdd (a b : R) : R := OrdCommRing.add a b
abbrev rNeg (a : R) : R := OrdCommRing.neg a
abbrev rSub (a b : R) : R := OrdCommRing.add a (OrdCommRing.neg b)
abbrev rMul (a b : R) : R := OrdCommRing.mul a b
abbrev rLe (a b : R) : Prop := OrdCommRing.le a b
abbrev rLt (a b : R) : Prop := OrdCommRing.lt a b

theorem rAdd_comm (a b : R) : rAdd a b = rAdd b a := OrdCommRing.add_comm a b
theorem rAdd_assoc (a b c : R) : rAdd (rAdd a b) c = rAdd a (rAdd b c) := OrdCommRing.add_assoc a b c
theorem rZero_add (a : R) : rAdd r0 a = a := OrdCommRing.zero_add a
theorem rAdd_neg (a : R) : rAdd a (rNeg a) = r0 := OrdCommRing.add_neg a
theorem rMul_comm (a b : R) : rMul a b = rMul b a := OrdCommRing.mul_comm a b
theorem rMul_assoc (a b c : R) : rMul (rMul a b) c = rMul a (rMul b c) := OrdCommRing.mul_assoc a b c
theorem rOne_mul (a : R) : rMul r1 a = a := OrdCommRing.one_mul a
theorem rLeft_distrib (a b c : R) : rMul a (rAdd b c) = rAdd (rMul a b) (rMul a c) := OrdCommRing.left_distrib a b c
theorem rAdd_le_add_left {a b : R} (c : R) (h : rLe a b) : rLe (rAdd c a) (rAdd c b) := OrdCommRing.add_le_add_left c h
theorem rAdd_lt_add_left {a b : R} (c : R) (h : rLt a b) : rLt (rAdd c a) (rAdd c b) := OrdCommRing.add_lt_add_left c h
theorem rLt_iff_le_not_le (a b : R) : rLt a b ↔ rLe a b ∧ ¬ rLe b a := OrdCommRing.lt_iff_le_not_le a b
theorem rZero_lt_one : rLt (r0 : R) r1 := OrdCommRing.zero_lt_one

theorem rAdd_zero (a : R) : rAdd a r0 = a := by
  rw [rAdd_comm, rZero_add]

theorem rNeg_add (a : R) : rAdd (rNeg a) a = r0 := by
  rw [rAdd_comm, rAdd_neg]

theorem rMul_one (a : R) : rMul a r1 = a := by
  rw [rMul_comm, rOne_mul]

theorem rRight_distrib (a b c : R) : rMul (rAdd a b) c = rAdd (rMul a c) (rMul b c) := by
  rw [rMul_comm, rLeft_distrib, rMul_comm c a, rMul_comm c b]

theorem rAdd_left_cancel {a b c : R} (h : rAdd c a = rAdd c b) : a = b := by
  have h1 : rAdd (rNeg c) (rAdd c a) = rAdd (rNeg c) (rAdd c b) := congrArg (rAdd (rNeg c)) h
  rw [← rAdd_assoc, ← rAdd_assoc, rNeg_add, rZero_add, rZero_add] at h1
  exact h1

theorem rMul_zero (a : R) : rMul a r0 = r0 := by
  have h : rAdd (rMul a r0) (rMul a r0) = rAdd (rMul a r0) r0 := by
    rw [← rLeft_distrib, rAdd_zero, rAdd_zero]
  exact rAdd_left_cancel h

theorem rZero_mul (a : R) : rMul r0 a = r0 := by
  rw [rMul_comm, rMul_zero]

theorem rNeg_neg (a : R) : rNeg (rNeg a) = a := by
  apply rAdd_left_cancel (c := rNeg a)
  rw [rAdd_neg, rNeg_add]

theorem rNeg_zero : rNeg (r0 : R) = r0 := by
  apply rAdd_left_cancel (c := (r0 : R))
  rw [rAdd_neg, rAdd_zero]

theorem rNeg_add_distrib (a b : R) : rNeg (rAdd a b) = rAdd (rNeg a) (rNeg b) := by
  apply rAdd_left_cancel (c := rAdd a b)
  rw [rAdd_neg]
  have h : rAdd (rAdd a b) (rAdd (rNeg a) (rNeg b)) =
           rAdd (rAdd a (rNeg a)) (rAdd b (rNeg b)) := by
    rw [rAdd_assoc, ← rAdd_assoc b (rNeg a),
        rAdd_comm b (rNeg a), rAdd_assoc (rNeg a) b,
        ← rAdd_assoc a (rNeg a)]
  rw [h, rAdd_neg, rAdd_neg, rAdd_zero]

theorem rMul_neg (a b : R) : rMul a (rNeg b) = rNeg (rMul a b) := by
  apply rAdd_left_cancel (c := rMul a b)
  rw [← rLeft_distrib, rAdd_neg, rMul_zero, rAdd_neg]

theorem rNeg_mul (a b : R) : rMul (rNeg a) b = rNeg (rMul a b) := by
  rw [rMul_comm, rMul_neg, rMul_comm]

theorem rAdd_le_add {a b c d : R} (h1 : rLe a b) (h2 : rLe c d) : rLe (rAdd a c) (rAdd b d) := by
  have ha : rLe (rAdd a c) (rAdd a d) := OrdCommRing.add_le_add_left a h2
  have hb : rLe (rAdd a d) (rAdd b d) := by
    rw [rAdd_comm a d, rAdd_comm b d]
    exact OrdCommRing.add_le_add_left d h1
  exact OrdCommRing.le_trans ha hb

theorem rLe_of_lt {a b : R} (h : rLt a b) : rLe a b :=
  ((OrdCommRing.lt_iff_le_not_le a b).mp h).1

theorem rNot_le_of_lt {a b : R} (h : rLt a b) : ¬ rLe b a :=
  ((OrdCommRing.lt_iff_le_not_le a b).mp h).2

theorem rLt_of_le_of_lt {a b c : R} (h1 : rLe a b) (h2 : rLt b c) : rLt a c := by
  rw [rLt_iff_le_not_le]
  refine ⟨OrdCommRing.le_trans h1 (rLe_of_lt h2), ?_⟩
  intro hca
  exact rNot_le_of_lt h2 (OrdCommRing.le_trans hca h1)

theorem rNeg_nonpos_of_nonneg {a : R} (h : rLe r0 a) : rLe (rNeg a) r0 := by
  have h1 := rAdd_le_add_left (rNeg a) h
  rw [rAdd_zero, rNeg_add] at h1
  exact h1

theorem rNeg_lt_zero_of_pos {a : R} (h : rLt r0 a) : rLt (rNeg a) r0 := by
  have h1 := rAdd_lt_add_left (rNeg a) h
  rw [rAdd_zero, rNeg_add] at h1
  exact h1

theorem rZero_le_one : rLe (r0 : R) r1 := rLe_of_lt OrdCommRing.zero_lt_one

/-- Embedding `Nat → R`. -/
def natCast : Nat → R
  | 0 => r0
  | n + 1 => rAdd (natCast n) r1

theorem natCast_zero : (natCast 0 : R) = r0 := rfl
theorem natCast_succ (n : Nat) : (natCast (n + 1) : R) = rAdd (natCast n) r1 := rfl

theorem natCast_add (m n : Nat) : (natCast (m + n) : R) = rAdd (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, rAdd_zero]
  | succ k ih =>
    rw [Nat.add_succ, natCast_succ, ih, natCast_succ, rAdd_assoc]

theorem natCast_mul (m n : Nat) : (natCast (m * n) : R) = rMul (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, rMul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCast_add, ih, natCast_succ, rLeft_distrib, rMul_one]

theorem natCast_nonneg (n : Nat) : rLe (r0 : R) (natCast n) := by
  induction n with
  | zero => exact OrdCommRing.le_refl r0
  | succ k ih =>
    rw [natCast_succ]
    have h := rAdd_le_add ih rZero_le_one
    rw [rAdd_zero] at h
    exact h

theorem natCast_pos {n : Nat} (hn : 0 < n) : rLt (r0 : R) (natCast n) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k =>
    rw [natCast_succ]
    have h1 : rLe (r0 : R) (natCast k) := natCast_nonneg k
    have h2 : rLt (natCast k : R) (rAdd (natCast k) r1) := by
      have h := rAdd_lt_add_left (natCast k : R) (rZero_lt_one (R := R))
      rw [rAdd_zero] at h
      exact h
    exact rLt_of_le_of_lt h1 h2

/-- Embedding `Int → R`. -/
def intCast : Int → R
  | Int.ofNat n => natCast n
  | Int.negSucc n => rNeg (natCast (n + 1))

theorem intCast_ofNat (n : Nat) : (intCast (Int.ofNat n) : R) = natCast n := rfl
theorem intCast_zero : (intCast 0 : R) = r0 := rfl

theorem intCast_one : (intCast 1 : R) = r1 := by
  change rAdd r0 r1 = r1
  exact rZero_add r1

theorem intCast_neg (z : Int) : (intCast (-z) : R) = rNeg (intCast z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact rNeg_zero.symm
    | succ k => rfl
  | negSucc n =>
    change (natCast (n + 1) : R) = rNeg (rNeg (natCast (n + 1)))
    exact (rNeg_neg _).symm

theorem intCast_sub_nat (m n : Nat) :
    (intCast (Int.subNatNat m n) : R) = rSub (natCast m) (natCast n) := by
  unfold Int.subNatNat
  cases h : n - m with
  | zero =>
    have hle : n ≤ m := Nat.le_of_sub_eq_zero h
    have hmn : m = n + (m - n) := (Nat.add_sub_of_le hle).symm
    show (natCast (m - n) : R) = rAdd (natCast m) (rNeg (natCast n))
    calc (natCast (m - n) : R)
        = rAdd (natCast (m - n)) r0 := (rAdd_zero _).symm
      _ = rAdd (natCast (m - n)) (rAdd (natCast n) (rNeg (natCast n))) := by rw [rAdd_neg]
      _ = rAdd (rAdd (natCast (m - n)) (natCast n)) (rNeg (natCast n)) := (rAdd_assoc _ _ _).symm
      _ = rAdd (rAdd (natCast n) (natCast (m - n))) (rNeg (natCast n)) := by rw [rAdd_comm (natCast (m - n)) (natCast n)]
      _ = rAdd (natCast (n + (m - n))) (rNeg (natCast n)) := by rw [← natCast_add]
      _ = rAdd (natCast m) (rNeg (natCast n)) := by rw [← hmn]
  | succ k =>
    have hle : m ≤ n := Nat.le_of_lt (Nat.lt_of_sub_pos (by rw [h]; exact Nat.succ_pos k))
    have hnm : n = m + (k + 1) := by rw [← h]; exact (Nat.add_sub_of_le hle).symm
    show rNeg (natCast (k + 1) : R) = rAdd (natCast m) (rNeg (natCast n))
    calc rNeg (natCast (k + 1) : R)
        = rAdd r0 (rNeg (natCast (k + 1))) := (rZero_add _).symm
      _ = rAdd (rAdd (natCast m) (rNeg (natCast m))) (rNeg (natCast (k + 1))) := by rw [rAdd_neg]
      _ = rAdd (natCast m) (rAdd (rNeg (natCast m)) (rNeg (natCast (k + 1)))) := rAdd_assoc _ _ _
      _ = rAdd (natCast m) (rNeg (rAdd (natCast m) (natCast (k + 1)))) := by rw [← rNeg_add_distrib]
      _ = rAdd (natCast m) (rNeg (natCast (m + (k + 1)))) := by rw [← natCast_add]
      _ = rAdd (natCast m) (rNeg (natCast n)) := by rw [← hnm]

theorem intCast_add (a b : Int) : (intCast (a + b) : R) = rAdd (intCast a) (intCast b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natCast_add m n
    | negSucc n =>
      change (intCast (Int.subNatNat m (n + 1)) : R) = rSub (natCast m) (natCast (n + 1))
      exact intCast_sub_nat m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      change (intCast (Int.subNatNat n (m + 1)) : R) = rAdd (rNeg (natCast (m + 1))) (natCast n)
      rw [intCast_sub_nat]
      exact rAdd_comm (natCast n) (rNeg (natCast (m + 1)))
    | negSucc n =>
      have hns : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := rfl
      rw [hns]
      change rNeg (natCast (m + n + 2) : R) = rAdd (rNeg (natCast (m + 1))) (rNeg (natCast (n + 1)))
      have heq : m + n + 2 = (m + 1) + (n + 1) := by
        rw [Nat.add_assoc m 1 (n + 1), Nat.add_comm 1 (n + 1), ← Nat.add_assoc m (n + 1) 1,
            ← Nat.add_assoc m n 1]
      rw [heq, natCast_add, rNeg_add_distrib]

theorem intCast_sub (a b : Int) : (intCast (a - b) : R) = rSub (intCast a) (intCast b) := by
  change (intCast (a + (-b)) : R) = rAdd (intCast a) (rNeg (intCast b))
  rw [intCast_add, intCast_neg]

theorem intCast_mul (a b : Int) : (intCast (a * b) : R) = rMul (intCast a) (intCast b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natCast_mul m n
    | negSucc n =>
      change (intCast (Int.negOfNat (m * (n + 1))) : R) = rMul (natCast m) (rNeg (natCast (n + 1)))
      rw [rMul_neg, ← natCast_mul]
      cases h : m * (n + 1) with
      | zero => exact rNeg_zero.symm
      | succ k => rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      change (intCast (Int.negOfNat ((m + 1) * n)) : R) = rMul (rNeg (natCast (m + 1))) (natCast n)
      rw [rNeg_mul, ← natCast_mul]
      cases h : (m + 1) * n with
      | zero => exact rNeg_zero.symm
      | succ k => rfl
    | negSucc n =>
      change (natCast ((m + 1) * (n + 1)) : R) = rMul (rNeg (natCast (m + 1))) (rNeg (natCast (n + 1)))
      rw [rNeg_mul, rMul_neg, rNeg_neg, natCast_mul]

theorem intCast_nonneg {z : Int} (hz : 0 ≤ z) : rLe (r0 : R) (intCast z) := by
  cases z with
  | ofNat n => exact natCast_nonneg n
  | negSucc n => exact False.elim (Int.not_le.mpr (Int.negSucc_lt_zero n) hz)

theorem intCast_pos {z : Int} (hz : 0 < z) : rLt (r0 : R) (intCast z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (Int.lt_irrefl 0 hz)
    | succ k => exact natCast_pos (Nat.succ_pos k)
  | negSucc n => exact False.elim (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero n)) hz)

theorem intCast_neg_lt_zero {z : Int} (hz : z < 0) : rLt (intCast z) (r0 : R) := by
  have hp : rLt (r0 : R) (intCast (-z)) := intCast_pos (Int.neg_pos_of_neg hz)
  have hn := rNeg_lt_zero_of_pos hp
  rw [intCast_neg, rNeg_neg] at hn
  exact hn

theorem intCast_pos_mul_eq_zero {c : Int} (hc : 0 < c) {x : R} (h : rMul (intCast c) x = r0) :
    x = r0 :=
  OrdCommRing.mul_eq_zero_of_pos (intCast_pos hc) h

/-- Finite sum over `0, 1, ..., n - 1` in `R`. -/
def sumFin : (n : Nat) → (Fin n → R) → R
  | 0, _ => r0
  | n + 1, f => rAdd (sumFin n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (r0 : R)) = r0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih, rAdd_zero]

theorem sumFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumFin_add (n : Nat) (f g : Fin n → R) :
    sumFin n (fun i => rAdd (f i) (g i)) = rAdd (sumFin n f) (sumFin n g) := by
  induction n with
  | zero => exact (rAdd_zero r0).symm
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    have h : ∀ a b c d : R, rAdd (rAdd a b) (rAdd c d) = rAdd (rAdd a c) (rAdd b d) := by
      intro a b c d
      rw [rAdd_assoc, ← rAdd_assoc b c d,
          rAdd_comm b c, rAdd_assoc c b d,
          ← rAdd_assoc a c]
    exact h _ _ _ _

theorem sumFin_neg (n : Nat) (f : Fin n → R) :
    sumFin n (fun i => rNeg (f i)) = rNeg (sumFin n f) := by
  induction n with
  | zero => exact rNeg_zero.symm
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), rNeg_add_distrib]

theorem sumFin_sub (n : Nat) (f g : Fin n → R) :
    sumFin n (fun i => rSub (f i) (g i)) = rSub (sumFin n f) (sumFin n g) := by
  unfold rSub
  rw [sumFin_add, sumFin_neg]

theorem sumFin_mul_left (n : Nat) (c : R) (f : Fin n → R) :
    sumFin n (fun i => rMul c (f i)) = rMul c (sumFin n f) := by
  induction n with
  | zero => exact (rMul_zero c).symm
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), rLeft_distrib]

theorem sumFin_mul_right (n : Nat) (f : Fin n → R) (c : R) :
    sumFin n (fun i => rMul (f i) c) = rMul (sumFin n f) c := by
  induction n with
  | zero => exact (rZero_mul c).symm
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), rRight_distrib]

theorem sumFin_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, rLe r0 (f i)) :
    rLe r0 (sumFin n f) := by
  induction n with
  | zero => exact OrdCommRing.le_refl r0
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    have hs := rAdd_le_add h1 h2
    rw [rAdd_zero] at hs
    exact hs

theorem sumFin_swap (m n : Nat) (f : Fin m → Fin n → R) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumFin, sumFin_zero]
  | succ k ih =>
    simp only [sumFin]
    rw [sumFin_add, ih (fun i j => f i j.castSucc)]

end RingLemmas

/-- Integer finite sum matching `sumFin`. -/
def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem intCast_sumFinInt {R : Type} [OrdCommRing R] (n : Nat) (f : Fin n → Int) :
    (intCast (sumFinInt n f) : R) = sumFin n (fun i => intCast (f i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt, sumFin, intCast_add, ih]

/-- Concrete instance for `Int`. -/
instance : OrdCommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  le := (· ≤ ·)
  lt := (· < ·)
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  le_total := Int.le_total
  add_le_add_left := fun c h => Int.add_le_add_left h c
  mul_nonneg := Int.mul_nonneg
  lt_iff_le_not_le := fun a b => ⟨fun h => ⟨Int.le_of_lt h, Int.not_le.mpr h⟩, fun ⟨_, h⟩ => Int.not_le.mp h⟩
  zero_lt_one := by decide
  add_lt_add_left := fun c h => Int.add_lt_add_left h c
  mul_pos := Int.mul_pos
  mul_eq_zero_of_pos := fun hc h => by
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact False.elim (Int.ne_of_gt hc h1)
    · exact h2

end PIN19
