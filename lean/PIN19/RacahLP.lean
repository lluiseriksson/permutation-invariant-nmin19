import PIN19.ConicDuality
set_option maxRecDepth 2048

/-!
# Exact Racah-MacWilliams + SU(2) Rains Shadow Farkas Proofs (44 Cases)

Computes the exact integer-scaled Racah-MacWilliams matrix `D_n * M^{(n)}_{b,a}`
directly inside Lean 4.36.0 from the closed-form binomial identity
  `M^{(n)}_{b,a} = ((2b+1)/(n+1)) ∑_{k=0}^{min(a,b)} (-1)^k C(b+k,k) C(b,k) C(a+k,k) C(a,k) / (C(n,k) C(n+1+k,k))`
and kernel-verifies all 44 exact integer Farkas certificates via pure-`Init` `decide`
(zero `native_decide`, zero `Classical.choice`, zero `sorry`), instantiating
`PIN19.farkas_infeasible` over any `OrdCommRing R` (`ℝ`, `ℚ`, `ℤ`).
-/

namespace PIN19.RacahLP

def listGetInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetInt xs n

def listGetRow : List (List Int) → Nat → List Int
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, n + 1 => listGetRow rs n

def matGet (A : List (List Int)) (i j : Nat) : Int :=
  listGetInt (listGetRow A i) j

/-- Exact binomial coefficient `C(n, k)` via pure structural recursion on `k`. -/
def chooseGo (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | s + 1, i, acc => chooseGo n s (i + 1) (acc * (n - i) / (i + 1))

def chooseNat (n k : Nat) : Nat :=
  if k > n then 0 else chooseGo n k 0 1

/-- Exact denominator `q_k(n) = (n + 1) * C(n, k) * C(n + 1 + k, k)` of the `k`-th
    Racah hypergeometric term. -/
def racahTermDen (n k : Nat) : Int :=
  Int.ofNat ((n + 1) * chooseNat n k * chooseNat (n + 1 + k) k)

/-- Exact integer-scaled Racah entry `denM * M^{(n)}_{b,a}` computed directly inside
    Lean whenever `denM` is divisible by every `racahTermDen n k` (`0 ≤ k ≤ n`). -/
def racahScaled (n : Nat) (denM : Int) (b a : Nat) : Int :=
  let lim := Nat.min a b
  let s := (List.range (lim + 1)).foldl (fun acc k =>
    let num : Int := Int.ofNat (chooseNat (b + k) k * chooseNat b k * chooseNat (a + k) k * chooseNat a k)
    let mult : Int := denM / racahTermDen n k
    let term : Int := num * mult
    if k % 2 == 1 then acc - term else acc + term) 0
  Int.ofNat (2 * b + 1) * s

structure FarkasInstance where
  n : Nat
  K : Int
  d : Nat
  forceTri : Bool
  denM : Int
  yEq : List Int
  uGe : List Int

/-- All equality rows scaled by the SAME positive integer `D = inst.denM` (note `(n+1) | D`
    since `racahTermDen n 0 = n + 1`, so `D / (n + 1)` is exact!). -/
def buildEqRow (inst : FarkasInstance) (j : Nat) (a : Nat) : Int :=
  let D := inst.denM
  let K := inst.K
  if j == 0 then
    if a == 0 then D else 0
  else if j == 1 then
    K * racahScaled inst.n D 0 a
  else if j < 1 + Nat.min inst.d (inst.n + 1) then
    let b := j - 1
    K * racahScaled inst.n D b a - (if a == b then D else 0)
  else
    let idx := j - (1 + Nat.min inst.d (inst.n + 1))
    let target := 2 * idx + 1
    if a == target then D else 0

def buildEqRhs (inst : FarkasInstance) (j : Nat) : Int :=
  if j == 0 || j == 1 then inst.denM / Int.ofNat (inst.n + 1) else 0

def buildGeRow (inst : FarkasInstance) (k : Nat) (a : Nat) : Int :=
  let D := inst.denM
  let K := inst.K
  let nBA := inst.n + 1 - inst.d
  if k < nBA then
    let b := inst.d + k
    K * racahScaled inst.n D b a - (if a == b then D else 0)
  else
    let b := k - nBA
    let sgn : Int := if a % 2 == 1 then -1 else 1
    K * sgn * racahScaled inst.n D b a

def checkFarkas (inst : FarkasInstance) : Bool :=
  let m := inst.n + 1
  let nEq := inst.yEq.length
  let nGe := inst.uGe.length
  let denOk := inst.denM > 0 &&
    (List.range m).all fun k =>
      let q := racahTermDen inst.n k
      q > 0 && decide (inst.denM % q = 0)
  let uOk := (List.range nGe).all fun k => listGetInt inst.uGe k ≥ 0
  let rhsSum := (List.range nEq).foldl (fun acc j =>
    let w := listGetInt inst.yEq j
    if decide (w = 0) then acc else acc + w * buildEqRhs inst j) 0
  let colOk := (List.range m).all fun a =>
    let eSum := (List.range nEq).foldl (fun acc j =>
      let w := listGetInt inst.yEq j
      if decide (w = 0) then acc else acc + w * buildEqRow inst j a) 0
    let gSum := (List.range nGe).foldl (fun acc k =>
      let w := listGetInt inst.uGe k
      if decide (w = 0) then acc else acc + w * buildGeRow inst k a) 0
    eSum - gSum ≥ 0
  denOk && uOk && (rhsSum < 0) && colOk

theorem sumFinInt_eq_foldl (n : Nat) (f : Fin n → Int) :
    sumFinInt n f = (List.range n).foldl (fun acc i => acc + if h : i < n then f ⟨i, h⟩ else 0) 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [sumFinInt, Nat.lt_succ_self, ↓reduceDIte]
    congr 1
    rw [ih (fun i => f i.castSucc)]
    have hgen : ∀ (l : List Nat) (acc : Int), (∀ x ∈ l, x < k) →
        l.foldl (fun a i => a + if h : i < k then f ⟨i, Nat.lt_succ_of_lt h⟩ else 0) acc =
        l.foldl (fun a i => a + if h : i < k + 1 then f ⟨i, h⟩ else 0) acc := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons x xs ihx =>
        intro acc hmem
        have hxk : x < k := hmem x List.mem_cons_self
        have hx1 : x < k + 1 := Nat.lt_succ_of_lt hxk
        simp only [List.foldl_cons, hxk, hx1, ↓reduceDIte]
        exact ihx _ (fun y hy => hmem y (List.mem_cons_of_mem x hy))
    exact hgen (List.range k) 0 (fun x hx => List.mem_range.mp hx)

theorem foldl_dite_range (n : Nat) (g : Nat → Int) :
    (List.range n).foldl (fun acc i => acc + if _h : i < n then g i else 0) 0 =
    (List.range n).foldl (fun acc i => acc + g i) 0 := by
  have hgen : ∀ (l : List Nat) (acc : Int), (∀ x ∈ l, x < n) →
      l.foldl (fun acc i => acc + if _h : i < n then g i else 0) acc =
      l.foldl (fun acc i => acc + g i) acc := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons x xs ihx =>
      intro acc hmem
      have hxn : x < n := hmem x List.mem_cons_self
      simp only [List.foldl_cons, hxn, ↓reduceDIte]
      exact ihx _ (fun y hy => hmem y (List.mem_cons_of_mem x hy))
  exact hgen (List.range n) 0 (fun x hx => List.mem_range.mp hx)

theorem foldl_skip_zero (n : Nat) (w f : Nat → Int) :
    (List.range n).foldl (fun acc i => acc + w i * f i) 0 =
    (List.range n).foldl (fun acc i => if w i = 0 then acc else acc + w i * f i) 0 := by
  have hgen : ∀ (l : List Nat) (acc : Int),
      l.foldl (fun acc i => acc + w i * f i) acc =
      l.foldl (fun acc i => if w i = 0 then acc else acc + w i * f i) acc := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x xs ihx =>
      intro acc
      simp only [List.foldl_cons]
      cases decEq (w x) 0 with
      | isTrue hw =>
        simp only [hw, Int.zero_mul, Int.add_zero, ↓reduceIte]
        exact ihx acc
      | isFalse hw =>
        simp only [hw, ↓reduceIte]
        exact ihx (acc + w x * f x)
  exact hgen (List.range n) 0

theorem farkas_infeasible_of_check {R : Type} [OrdCommRing R]
    (inst : FarkasInstance) (hchk : checkFarkas inst = true)
    (A : Fin (inst.n + 1) → R)
    (hA_nn : ∀ a, rLe r0 (A a))
    (hEq : ∀ j : Fin inst.yEq.length,
      sumFin (inst.n + 1) (fun a => rMul (intCast (buildEqRow inst j.val a.val)) (A a))
      = intCast (buildEqRhs inst j.val))
    (hGe : ∀ k : Fin inst.uGe.length,
      rLe r0 (sumFin (inst.n + 1) (fun a => rMul (intCast (buildGeRow inst k.val a.val)) (A a)))) :
    False := by
  unfold checkFarkas at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨_, huOk⟩, hrhs⟩, hcolOk⟩
  apply farkas_infeasible
    (E := fun (j : Fin inst.yEq.length) (a : Fin (inst.n + 1)) => buildEqRow inst j.val a.val)
    (b := fun (j : Fin inst.yEq.length) => buildEqRhs inst j.val)
    (G := fun (k : Fin inst.uGe.length) (a : Fin (inst.n + 1)) => buildGeRow inst k.val a.val)
    (y := fun (j : Fin inst.yEq.length) => listGetInt inst.yEq j.val)
    (u := fun (k : Fin inst.uGe.length) => listGetInt inst.uGe k.val)
    ?_ ?_ ?_ A hA_nn hEq hGe
  · intro k
    have hk := List.all_eq_true.mp huOk k.val (List.mem_range.mpr k.isLt)
    exact decide_eq_true_eq.mp hk
  · intro a
    have ha := List.all_eq_true.mp hcolOk a.val (List.mem_range.mpr a.isLt)
    have ha' := decide_eq_true_eq.mp ha
    rw [sumFinInt_eq_foldl, sumFinInt_eq_foldl,
        foldl_dite_range inst.yEq.length (fun j => listGetInt inst.yEq j * buildEqRow inst j a.val),
        foldl_dite_range inst.uGe.length (fun k => listGetInt inst.uGe k * buildGeRow inst k a.val),
        foldl_skip_zero inst.yEq.length (fun j => listGetInt inst.yEq j) (fun j => buildEqRow inst j a.val),
        foldl_skip_zero inst.uGe.length (fun k => listGetInt inst.uGe k) (fun k => buildGeRow inst k a.val)]
    exact ha'
  · rw [sumFinInt_eq_foldl,
        foldl_dite_range inst.yEq.length (fun j => listGetInt inst.yEq j * buildEqRhs inst j),
        foldl_skip_zero inst.yEq.length (fun j => listGetInt inst.yEq j) (fun j => buildEqRhs inst j)]
    exact hrhs

def cert_d3_n3 : FarkasInstance where
  n := 3
  K := 2
  d := 3
  forceTri := false
  denM := 1260
  yEq := [-100000, 99960, 71257, 28503]
  uGe := [0, 0, 0, 0, 0]

theorem check_cert_d3_n3 : checkFarkas cert_d3_n3 = true := by decide

def cert_d3_n4 : FarkasInstance where
  n := 4
  K := 2
  d := 3
  forceTri := false
  denM := 10080
  yEq := [-20000, 19990, 14955, 6979]
  uGe := [0, 0, 0, 0, 0, 0, 0]

theorem check_cert_d3_n4 : checkFarkas cert_d3_n4 = true := by decide

def cert_d3_n5 : FarkasInstance where
  n := 5
  K := 2
  d := 3
  forceTri := false
  denM := 277200
  yEq := [-100000, 99940, 90976, 55452]
  uGe := [0, 17329, 0, 0, 0, 0, 0, 0, 0]

theorem check_cert_d3_n5 : checkFarkas cert_d3_n5 = true := by decide

def cert_d3_n6 : FarkasInstance where
  n := 6
  K := 2
  d := 3
  forceTri := false
  denM := 21621600
  yEq := [-100000, 99930, 66387, 23899]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem check_cert_d3_n6 : checkFarkas cert_d3_n6 = true := by decide

def cert_d5_n5 : FarkasInstance where
  n := 5
  K := 2
  d := 5
  forceTri := false
  denM := 277200
  yEq := [-100000, 99940, 67165, 35428, 26571, 14761]
  uGe := [0, 0, 0, 0, 0, 0, 0]

theorem check_cert_d5_n5 : checkFarkas cert_d5_n5 = true := by decide

def cert_d5_n6 : FarkasInstance where
  n := 6
  K := 2
  d := 5
  forceTri := false
  denM := 21621600
  yEq := [-100000, 99930, 53109, 10505, 15758, 40124]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem check_cert_d5_n6 : checkFarkas cert_d5_n6 = true := by decide

def cert_d5_n7 : FarkasInstance where
  n := 7
  K := 2
  d := 5
  forceTri := false
  denM := 37837800
  yEq := [-100000, 99920, 87812, 59377, 27598, 12545]
  uGe := [0, 5854, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem check_cert_d5_n7 : checkFarkas cert_d5_n7 = true := by decide

def cert_d5_n8 : FarkasInstance where
  n := 8
  K := 2
  d := 5
  forceTri := false
  denM := 3430627200
  yEq := [-100000, 99910, 100000, 89527, 61949, 25751]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32838, 0]

theorem check_cert_d5_n8 : checkFarkas cert_d5_n8 = true := by decide

def cert_d5_n9 : FarkasInstance where
  n := 9
  K := 2
  d := 5
  forceTri := false
  denM := 58663725120
  yEq := [-100000, 99900, 81782, 57648, 35010, 14207]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem check_cert_d5_n9 : checkFarkas cert_d5_n9 = true := by decide

def cert_d5_n10 : FarkasInstance where
  n := 10
  K := 2
  d := 5
  forceTri := false
  denM := 586637251200
  yEq := [-100000, 99890, 94308, 100000, 100000, 56799]
  uGe := [0, 0, 0, 0, 2034, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79200, 0]

theorem check_cert_d5_n10 : checkFarkas cert_d5_n10 = true := by decide

def cert_d5_n11 : FarkasInstance where
  n := 11
  K := 2
  d := 5
  forceTri := false
  denM := 12368268712800
  yEq := [-100000, 99880, 98131, 90874, 96694, 73930]
  uGe := [0, 0, 0, 0, 0, 18611, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57116, 0]

theorem check_cert_d5_n11 : checkFarkas cert_d5_n11 = true := by decide

def cert_d5_n12 : FarkasInstance where
  n := 12
  K := 2
  d := 5
  forceTri := false
  denM := 148419224553600
  yEq := [-100000, 99870, 80529, 61342, 43473, 18492]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20359, 0]

theorem check_cert_d5_n12 : checkFarkas cert_d5_n12 = true := by decide

def cert_d5_n13 : FarkasInstance where
  n := 13
  K := 2
  d := 5
  forceTri := false
  denM := 137817851371200
  yEq := [-100000, 99860, 79183, 52927, 29110, 9703]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem check_cert_d5_n13 : checkFarkas cert_d5_n13 = true := by decide

def cert_d5_n14 : FarkasInstance where
  n := 14
  K := 2
  d := 5
  forceTri := false
  denM := 18651349218902400
  yEq := [-100000, 99850, 83096, 53838, 26599, 9449]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 1658, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem check_cert_d5_n14 : checkFarkas cert_d5_n14 = true := by decide

def cert_d5_n15 : FarkasInstance where
  n := 15
  K := 2
  d := 5
  forceTri := false
  denM := 1084109673348702000
  yEq := [-100000, 99840, 100000, 78400, 60140, 37196]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 9972, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11077, 0, 6230, 0]

theorem check_cert_d5_n15 : checkFarkas cert_d5_n15 = true := by decide

def cert_d5_n16 : FarkasInstance where
  n := 16
  K := 2
  d := 5
  forceTri := false
  denM := 34691509547158464000
  yEq := [-100000, 99830, 83462, 55326, 33869, 16780]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3537, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1756, 0]

theorem check_cert_d5_n16 : checkFarkas cert_d5_n16 = true := by decide

def cert_d5_n17 : FarkasInstance where
  n := 17
  K := 2
  d := 5
  forceTri := false
  denM := 98292610383615648000
  yEq := [-100000, 99820, 100000, 91632, 77520, 45625]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8487, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21734, 0, 0, 0]

theorem check_cert_d5_n17 : checkFarkas cert_d5_n17 = true := by decide

def cert_d5_n18_tri : FarkasInstance where
  n := 18
  K := 2
  d := 5
  forceTri := true
  denM := 65462878515488021568000
  yEq := [-100000, 99810, 82393, 56063, 35113, 15951, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1877, 0]

theorem check_cert_d5_n18_tri : checkFarkas cert_d5_n18_tri = true := by decide

def cert_d7_n7 : FarkasInstance where
  n := 7
  K := 2
  d := 7
  forceTri := false
  denM := 37837800
  yEq := [-100000, 99920, 100000, 72177, 27202, 7475, -7946, -12901]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem check_cert_d7_n7 : checkFarkas cert_d7_n7 = true := by decide

def cert_d7_n8 : FarkasInstance where
  n := 8
  K := 2
  d := 7
  forceTri := false
  denM := 3430627200
  yEq := [-100000, 99910, 100000, 100000, 99178, 85895, 51534, 26558]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 90890, 0]

theorem check_cert_d7_n8 : checkFarkas cert_d7_n8 = true := by decide

def cert_d7_n9 : FarkasInstance where
  n := 9
  K := 2
  d := 7
  forceTri := false
  denM := 58663725120
  yEq := [-100000, 99900, 82612, 57505, 34595, 19144, 9572, 2945]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem check_cert_d7_n9 : checkFarkas cert_d7_n9 = true := by decide

def cert_d7_n10 : FarkasInstance where
  n := 10
  K := 2
  d := 7
  forceTri := false
  denM := 586637251200
  yEq := [-100000, 99890, 100000, 100000, 97318, 93974, 83607, 43547]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100000, 0]

theorem check_cert_d7_n10 : checkFarkas cert_d7_n10 = true := by decide

def cert_d7_n11 : FarkasInstance where
  n := 11
  K := 2
  d := 7
  forceTri := false
  denM := 12368268712800
  yEq := [-100000, 99880, 99799, 100000, 100000, 94928, 72332, 31421]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95512, 0]

theorem check_cert_d7_n11 : checkFarkas cert_d7_n11 = true := by decide

def cert_d7_n12 : FarkasInstance where
  n := 12
  K := 2
  d := 7
  forceTri := false
  denM := 148419224553600
  yEq := [-100000, 99870, 100000, 90515, 100000, 97563, 73761, 28951]
  uGe := [0, 0, 0, 0, 0, 4307, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100000, 0]

theorem check_cert_d7_n12 : checkFarkas cert_d7_n12 = true := by decide

def cert_d7_n13 : FarkasInstance where
  n := 13
  K := 2
  d := 7
  forceTri := false
  denM := 137817851371200
  yEq := [-100000, 99860, 91455, 90457, 100000, 100000, 70610, 25574]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93584, 0]

theorem check_cert_d7_n13 : checkFarkas cert_d7_n13 = true := by decide

def cert_d7_n14 : FarkasInstance where
  n := 14
  K := 2
  d := 7
  forceTri := false
  denM := 18651349218902400
  yEq := [-100000, 99850, 73065, 76619, 100000, 96876, 79012, 49585]
  uGe := [0, 0, 0, 0, 0, 0, 799, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100000, 0]

theorem check_cert_d7_n14 : checkFarkas cert_d7_n14 = true := by decide

def cert_d7_n15 : FarkasInstance where
  n := 15
  K := 2
  d := 7
  forceTri := false
  denM := 1084109673348702000
  yEq := [-100000, 99840, 76078, 78922, 100000, 100000, 80659, 43114]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95293, 0]

theorem check_cert_d7_n15 : checkFarkas cert_d7_n15 = true := by decide

def cert_d7_n16 : FarkasInstance where
  n := 16
  K := 2
  d := 7
  forceTri := false
  denM := 34691509547158464000
  yEq := [-100000, 99830, 64906, 69939, 100000, 100000, 81002, 45256]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 92669, 0]

theorem check_cert_d7_n16 : checkFarkas cert_d7_n16 = true := by decide

def cert_d7_n17 : FarkasInstance where
  n := 17
  K := 2
  d := 7
  forceTri := false
  denM := 98292610383615648000
  yEq := [-100000, 99820, 76060, 100000, 100000, 100000, 64624, 27877]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 157, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 78642, 0]

theorem check_cert_d7_n17 : checkFarkas cert_d7_n17 = true := by decide

def cert_d7_n18 : FarkasInstance where
  n := 18
  K := 2
  d := 7
  forceTri := false
  denM := 65462878515488021568000
  yEq := [-100000, 99810, 54654, 62230, 100000, 100000, 85026, 51695]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1602, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79292, 0]

theorem check_cert_d7_n18 : checkFarkas cert_d7_n18 = true := by decide

def cert_d7_n19 : FarkasInstance where
  n := 19
  K := 2
  d := 7
  forceTri := false
  denM := 62189734589713620489600
  yEq := [-100000, 99800, 72789, 81739, 100000, 87032, 66941, 35688]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4272, 0, 61310, 0]

theorem check_cert_d7_n19 : checkFarkas cert_d7_n19 = true := by decide

def cert_d7_n20 : FarkasInstance where
  n := 20
  K := 2
  d := 7
  forceTri := false
  denM := 2428361064931674704832000
  yEq := [-100000, 99790, 96756, 100000, 100000, 81968, 48138, 15374]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16739, 0, 25556, 0]

theorem check_cert_d7_n20 : checkFarkas cert_d7_n20 = true := by decide

def cert_d7_n21 : FarkasInstance where
  n := 21
  K := 2
  d := 7
  forceTri := false
  denM := 99673183710604648111968000
  yEq := [-100000, 99780, 96763, 100000, 100000, 81520, 46786, 14270]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14897, 0, 33454, 0]

theorem check_cert_d7_n21 : checkFarkas cert_d7_n21 = true := by decide

def cert_d7_n22 : FarkasInstance where
  n := 22
  K := 2
  d := 7
  forceTri := false
  denM := 2192810041633302258463296000
  yEq := [-100000, 99770, 67741, 82584, 100000, 76754, 57466, 32218]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17720, 0, 30591, 0]

theorem check_cert_d7_n22 : checkFarkas cert_d7_n22 = true := by decide

def cert_d7_n23 : FarkasInstance where
  n := 23
  K := 2
  d := 7
  forceTri := false
  denM := 98767818958566655891617624000
  yEq := [-100000, 99760, 75069, 100000, 100000, 99966, 62113, 26584]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4257, 24455, 0, 24080, 0]

theorem check_cert_d7_n23 : checkFarkas cert_d7_n23 = true := by decide

def cert_d7_n24 : FarkasInstance where
  n := 24
  K := 2
  d := 7
  forceTri := false
  denM := 474085531001119948279764595200
  yEq := [-100000, 99750, 95148, 100000, 100000, 80425, 48293, 16375]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19848, 0, 5899, 0]

theorem check_cert_d7_n24 : checkFarkas cert_d7_n24 = true := by decide

def cert_d7_n25 : FarkasInstance where
  n := 25
  K := 2
  d := 7
  forceTri := false
  denM := 455851472116461488730542880000
  yEq := [-100000, 99740, 77747, 100000, 100000, 100000, 59692, 24006]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1109, 25666, 0, 15974, 0]

theorem check_cert_d7_n25 : checkFarkas cert_d7_n25 = true := by decide

def cert_d7_n26 : FarkasInstance where
  n := 26
  K := 2
  d := 7
  forceTri := false
  denM := 69795925397387103496743120960000
  yEq := [-100000, 99730, 95601, 100000, 100000, 80528, 46749, 14649]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 835, 0, 23706, 0, 0, 0]

theorem check_cert_d7_n26 : checkFarkas cert_d7_n26 = true := by decide

def cert_d7_n27 : FarkasInstance where
  n := 27
  K := 2
  d := 7
  forceTri := false
  denM := 471122496432362948603016066480000
  yEq := [-100000, 99720, 100000, 100000, 98751, 87898, 65703, 30447]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2709, 4581, 3229, 0, 0, 0, 2485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2219, 0, 0, 0, 63, 24176, 0, 4528, 0]

theorem check_cert_d7_n27 : checkFarkas cert_d7_n27 = true := by decide

def cert_d7_n28 : FarkasInstance where
  n := 28
  K := 2
  d := 7
  forceTri := false
  denM := 13191429900106162560884449861440000
  yEq := [-96037, 95747, 100000, 96539, 100000, 85227, 59452, 34083]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2920, 2414, 0, 0, 0, 0, 6463, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21281, 0, 6792, 0]

theorem check_cert_d7_n28 : checkFarkas cert_d7_n28 = true := by decide

def cert_d7_n29 : FarkasInstance where
  n := 29
  K := 2
  d := 7
  forceTri := false
  denM := 752351218636054804722443123764128000
  yEq := [-100000, 99700, 81173, 100000, 100000, 100000, 59522, 23633]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 545, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2235, 0, 30535, 0, 2616, 0]

theorem check_cert_d7_n29 : checkFarkas cert_d7_n29 = true := by decide

def cert_d7_n30 : FarkasInstance where
  n := 30
  K := 2
  d := 7
  forceTri := false
  denM := 1376802730103980292642070916488354240000
  yEq := [-100000, 99690, 76541, 100000, 100000, 100000, 63759, 28752]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 791, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3426, 0, 28534, 0, 1990, 0]

theorem check_cert_d7_n30 : checkFarkas cert_d7_n30 = true := by decide

def cert_d7_n31 : FarkasInstance where
  n := 31
  K := 2
  d := 7
  forceTri := false
  denM := 2667555289576461816994012400696186340000
  yEq := [-100000, 99680, 70155, 89997, 76173, 85662, 54300, 28679]
  uGe := [0, 0, 0, 0, 0, 0, 0, 0, 201, 0, 0, 0, 0, 0, 0, 0, 0, 1396, 1590, 557, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21887, 0, 0, 0]

theorem check_cert_d7_n31 : checkFarkas cert_d7_n31 = true := by decide

def cert_d7_n32 : FarkasInstance where
  n := 32
  K := 2
  d := 7
  forceTri := false
  denM := 5173440561602835039018690716501694720000
  yEq := [-100000, 99670, 90139, 99546, 91387, 73038, 48951, 28926]
  uGe := [0, 0, 0, 1320, 0, 0, 0, 0, 4609, 985, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9988, 0, 7800, 0, 6981, 3585, 0, 0, 0, 1173, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4015, 0, 0, 0, 0, 0, 0, 0, 14889, 0, 0, 0]

theorem check_cert_d7_n32 : checkFarkas cert_d7_n32 = true := by decide

theorem pi_d3_all_farkas_verified :
    checkFarkas cert_d3_n3 = true ∧ checkFarkas cert_d3_n4 = true ∧ checkFarkas cert_d3_n5 = true ∧ checkFarkas cert_d3_n6 = true :=
  ⟨check_cert_d3_n3, check_cert_d3_n4, check_cert_d3_n5, check_cert_d3_n6⟩

theorem pi_d5_all_farkas_verified :
    checkFarkas cert_d5_n5 = true ∧ checkFarkas cert_d5_n6 = true ∧ checkFarkas cert_d5_n7 = true ∧ checkFarkas cert_d5_n8 = true ∧ checkFarkas cert_d5_n9 = true ∧ checkFarkas cert_d5_n10 = true ∧ checkFarkas cert_d5_n11 = true ∧ checkFarkas cert_d5_n12 = true ∧ checkFarkas cert_d5_n13 = true ∧ checkFarkas cert_d5_n14 = true ∧ checkFarkas cert_d5_n15 = true ∧ checkFarkas cert_d5_n16 = true ∧ checkFarkas cert_d5_n17 = true :=
  ⟨check_cert_d5_n5, check_cert_d5_n6, check_cert_d5_n7, check_cert_d5_n8, check_cert_d5_n9, check_cert_d5_n10, check_cert_d5_n11, check_cert_d5_n12, check_cert_d5_n13, check_cert_d5_n14, check_cert_d5_n15, check_cert_d5_n16, check_cert_d5_n17⟩

theorem pi_d5_n18_no_tri {R : Type} [OrdCommRing R]
    (A : Fin 19 → R) (hA_nn : ∀ a, rLe r0 (A a))
    (hEq : ∀ j : Fin cert_d5_n18_tri.yEq.length,
      sumFin 19 (fun a => rMul (intCast (buildEqRow cert_d5_n18_tri j.val a.val)) (A a))
      = intCast (buildEqRhs cert_d5_n18_tri j.val))
    (hGe : ∀ k : Fin cert_d5_n18_tri.uGe.length,
      rLe r0 (sumFin 19 (fun a => rMul (intCast (buildGeRow cert_d5_n18_tri k.val a.val)) (A a)))) :
    False :=
  farkas_infeasible_of_check cert_d5_n18_tri check_cert_d5_n18_tri A hA_nn hEq hGe

theorem pi_d7_all_farkas_verified :
    checkFarkas cert_d7_n7 = true ∧ checkFarkas cert_d7_n8 = true ∧ checkFarkas cert_d7_n9 = true ∧ checkFarkas cert_d7_n10 = true ∧ checkFarkas cert_d7_n11 = true ∧ checkFarkas cert_d7_n12 = true ∧ checkFarkas cert_d7_n13 = true ∧ checkFarkas cert_d7_n14 = true ∧ checkFarkas cert_d7_n15 = true ∧ checkFarkas cert_d7_n16 = true ∧ checkFarkas cert_d7_n17 = true ∧ checkFarkas cert_d7_n18 = true ∧ checkFarkas cert_d7_n19 = true ∧ checkFarkas cert_d7_n20 = true ∧ checkFarkas cert_d7_n21 = true ∧ checkFarkas cert_d7_n22 = true ∧ checkFarkas cert_d7_n23 = true ∧ checkFarkas cert_d7_n24 = true ∧ checkFarkas cert_d7_n25 = true ∧ checkFarkas cert_d7_n26 = true ∧ checkFarkas cert_d7_n27 = true ∧ checkFarkas cert_d7_n28 = true ∧ checkFarkas cert_d7_n29 = true ∧ checkFarkas cert_d7_n30 = true ∧ checkFarkas cert_d7_n31 = true ∧ checkFarkas cert_d7_n32 = true :=
  ⟨check_cert_d7_n7, check_cert_d7_n8, check_cert_d7_n9, check_cert_d7_n10, check_cert_d7_n11, check_cert_d7_n12, check_cert_d7_n13, check_cert_d7_n14, check_cert_d7_n15, check_cert_d7_n16, check_cert_d7_n17, check_cert_d7_n18, check_cert_d7_n19, check_cert_d7_n20, check_cert_d7_n21, check_cert_d7_n22, check_cert_d7_n23, check_cert_d7_n24, check_cert_d7_n25, check_cert_d7_n26, check_cert_d7_n27, check_cert_d7_n28, check_cert_d7_n29, check_cert_d7_n30, check_cert_d7_n31, check_cert_d7_n32⟩

end PIN19.RacahLP
