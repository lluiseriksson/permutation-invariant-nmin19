import PIN19.RacahLP
set_option maxHeartbeats 800000

/-!
# Exact Algebraic Reduction of All 44 Knill-Laflamme Forms on Sym^19(C^2)
-/

namespace PIN19.N19KLSpan

open PIN19.RacahLP (listGetInt matGet)

def binom19 : List Int := [1, 19, 171, 969, 3876, 11628, 27132, 50388, 75582, 92378, 92378, 75582, 50388, 27132, 11628, 3876, 969, 171, 19, 1]

def risingProd (start : Int) : Nat → Int
  | 0 => 1
  | k + 1 => risingProd start k * (start + Int.ofNat k)

def intPow (base : Int) : Nat → Int
  | 0 => 1
  | k + 1 => intPow base k * base

/-- Exact closed-form matrix entry `(Jp^p * (2*Jz)^q * Jm^r)[a, b]` on the
    binomial-rescaled Dicke basis `|u_k⟩ = √C(19,k) |D_k^19⟩`: zero unless
    `a + p = b + r` and `b + r < 20`, avoiding dense 20x20 matrix multiplication! -/
def monoEntry (p q r a b : Nat) : Int :=
  let mid := b + r
  if a + p == mid && mid < 20 then
    risingProd (Int.ofNat (b + 1)) r * intPow (19 - 2 * Int.ofNat mid) q * risingProd (Int.ofNat (20 - mid)) p
  else 0

def klFormInt (p q r kind : Nat) : List (List Int) :=
  let G := fun (a b : Nat) => listGetInt binom19 a * monoEntry p q r a b
  let raw := fun (i k : Nat) =>
    if kind == 0 then G (2 * i) (2 * k) - G (19 - 2 * i) (19 - 2 * k)
    else if kind == 1 then G (2 * i) (19 - 2 * k)
    else G (19 - 2 * i) (2 * k)
  (List.range 10).map fun i => (List.range 10).map fun k => raw i k + raw k i

def pivQList : List (List (List Int)) := [
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 342], [0, 0, 0, 0, 0, 0, 0, 0, 15504, 0], [0, 0, 0, 0, 0, 0, 0, 162792, 0, 0], [0, 0, 0, 0, 0, 0, 604656, 0, 0, 0], [0, 0, 0, 0, 0, 923780, 0, 0, 0, 0], [0, 0, 0, 0, 604656, 0, 0, 0, 0, 0], [0, 0, 0, 162792, 0, 0, 0, 0, 0, 0], [0, 0, 15504, 0, 0, 0, 0, 0, 0, 0], [0, 342, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 19], [0, 0, 0, 0, 0, 0, 0, 0, 2907, 0], [0, 0, 0, 0, 0, 0, 0, 58140, 0, 0], [0, 0, 0, 0, 0, 0, 352716, 0, 0, 0], [0, 0, 0, 0, 0, 831402, 0, 0, 0, 0], [0, 0, 0, 0, 831402, 0, 0, 0, 0, 0], [0, 0, 0, 352716, 0, 0, 0, 0, 0, 0], [0, 0, 58140, 0, 0, 0, 0, 0, 0, 0], [0, 2907, 0, 0, 0, 0, 0, 0, 0, 0], [19, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[19, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2565, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 42636, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 189924, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 226746, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -92378, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -251940, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -104652, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -12597, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -323]],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 93024], [0, 0, 0, 0, 0, 0, 0, 0, 3255840, 0], [0, 0, 0, 0, 0, 0, 0, 25395552, 0, 0], [0, 0, 0, 0, 0, 0, 66512160, 0, 0, 0], [0, 0, 0, 0, 0, 66512160, 0, 0, 0, 0], [0, 0, 0, 0, 25395552, 0, 0, 0, 0, 0], [0, 0, 0, 3255840, 0, 0, 0, 0, 0, 0], [0, 0, 93024, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0, 0, 0, 5814, 0], [0, 0, 0, 0, 0, 0, 0, 697680, 0, 0], [0, 0, 0, 0, 0, 0, 10581480, 0, 0, 0], [0, 0, 0, 0, 0, 46558512, 0, 0, 0, 0], [0, 0, 0, 0, 74826180, 0, 0, 0, 0, 0], [0, 0, 0, 46558512, 0, 0, 0, 0, 0, 0], [0, 0, 10581480, 0, 0, 0, 0, 0, 0, 0], [0, 697680, 0, 0, 0, 0, 0, 0, 0, 0], [5814, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 2907, 0, 0, 0, 0, 0, 0, 0, 0], [2907, 0, 302328, 0, 0, 0, 0, 0, 0, 0], [0, 302328, 0, 3662820, 0, 0, 0, 0, 0, 0], [0, 0, 3662820, 0, 10581480, 0, 0, 0, 0, 0], [0, 0, 0, 10581480, 0, 4157010, 0, 0, 0, 0], [0, 0, 0, 0, 4157010, 0, -9976824, 0, 0, 0], [0, 0, 0, 0, 0, -9976824, 0, -7407036, 0, 0], [0, 0, 0, 0, 0, 0, -7407036, 0, -1279080, 0], [0, 0, 0, 0, 0, 0, 0, -1279080, 0, -43605], [0, 0, 0, 0, 0, 0, 0, 0, -43605, 0]],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 43947], [0, 0, 0, 0, 0, 0, 0, 0, 1124040, 0], [0, 0, 0, 0, 0, 0, 0, 5290740, 0, 0], [0, 0, 0, 0, 0, 0, 5139576, 0, 0, 0], [0, 0, 0, 0, 0, 461890, 0, 0, 0, 0], [0, 0, 0, 0, 5139576, 0, 0, 0, 0, 0], [0, 0, 0, 5290740, 0, 0, 0, 0, 0, 0], [0, 0, 1124040, 0, 0, 0, 0, 0, 0, 0], [0, 43947, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 6175], [0, 0, 0, 0, 0, 0, 0, 0, 572679, 0], [0, 0, 0, 0, 0, 0, 0, 5872140, 0, 0], [0, 0, 0, 0, 0, 0, 13050492, 0, 0, 0], [0, 0, 0, 0, 0, 4157010, 0, 0, 0, 0], [0, 0, 0, 0, 4157010, 0, 0, 0, 0, 0], [0, 0, 0, 13050492, 0, 0, 0, 0, 0, 0], [0, 0, 5872140, 0, 0, 0, 0, 0, 0, 0], [0, 572679, 0, 0, 0, 0, 0, 0, 0, 0], [6175, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[6859, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 577125, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 5158956, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 9306276, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2040714, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -92378, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -6298500, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -8476812, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -2128893, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -93347]]
]

def listGetMat : List (List (List Int)) → Nat → List (List Int)
  | [], _ => []
  | m :: _, 0 => m
  | _ :: ms, n + 1 => listGetMat ms n

def pivQ (r : Fin 9) (i j : Fin 10) : Int :=
  matGet (listGetMat pivQList r.val) i.val j.val

structure KLRedEntry where
  p : Nat
  q : Nat
  r : Nat
  kind : Nat
  dLhs : Int
  coeffs : List Int

def all44KLRed : List KLRedEntry := [
  ⟨0, 0, 1, 1, 1, [2, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨0, 0, 1, 2, 1, [0, 2, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨0, 1, 0, 0, 1, [0, 0, 4, 0, 0, 0, 0, 0, 0]⟩,
  ⟨1, 0, 0, 1, 1, [0, 2, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨1, 0, 0, 2, 1, [2, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨0, 1, 1, 1, 1, [-2, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨0, 1, 1, 2, 1, [0, -2, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨1, 0, 1, 0, 1, [0, 0, 2, 0, 0, 0, 0, 0, 0]⟩,
  ⟨1, 1, 0, 1, 1, [0, -2, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨1, 1, 0, 2, 1, [-2, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨0, 0, 3, 1, 1, [0, 0, 0, 2, 0, 0, 0, 0, 0]⟩,
  ⟨0, 0, 3, 2, 1, [0, 0, 0, 0, 2, 0, 0, 0, 0]⟩,
  ⟨0, 1, 2, 0, 1, [0, 0, 0, 0, 0, 4, 0, 0, 0]⟩,
  ⟨0, 2, 1, 1, 1, [0, 0, 0, 0, 0, 0, 4, 0, 0]⟩,
  ⟨0, 2, 1, 2, 1, [0, 0, 0, 0, 0, 0, 0, 2, 0]⟩,
  ⟨0, 3, 0, 0, 1, [0, 0, 0, 0, 0, 0, 0, 0, 4]⟩,
  ⟨1, 0, 2, 1, 2, [397, 0, 0, 0, 0, 0, -2, 0, 0]⟩,
  ⟨1, 0, 2, 2, 2, [0, 397, 0, 0, 0, 0, 0, -1, 0]⟩,
  ⟨1, 1, 1, 0, 1, [0, 0, 395, 0, 0, 0, 0, 0, -1]⟩,
  ⟨1, 2, 0, 1, 1, [0, 0, 0, 0, 0, 0, 0, 2, 0]⟩,
  ⟨1, 2, 0, 2, 1, [0, 0, 0, 0, 0, 0, 4, 0, 0]⟩,
  ⟨2, 0, 1, 1, 2, [0, 397, 0, 0, 0, 0, 0, -1, 0]⟩,
  ⟨2, 0, 1, 2, 2, [397, 0, 0, 0, 0, 0, -2, 0, 0]⟩,
  ⟨2, 1, 0, 0, 1, [0, 0, 0, 0, 0, 4, 0, 0, 0]⟩,
  ⟨3, 0, 0, 1, 1, [0, 0, 0, 0, 2, 0, 0, 0, 0]⟩,
  ⟨3, 0, 0, 2, 1, [0, 0, 0, 2, 0, 0, 0, 0, 0]⟩,
  ⟨0, 1, 3, 1, 1, [0, 0, 0, -6, 0, 0, 0, 0, 0]⟩,
  ⟨0, 1, 3, 2, 1, [0, 0, 0, 0, -6, 0, 0, 0, 0]⟩,
  ⟨0, 2, 2, 0, 1, [0, 0, 0, 0, 0, -16, 0, 0, 0]⟩,
  ⟨0, 3, 1, 1, 1, [4, 0, 0, 0, 0, 0, -12, 0, 0]⟩,
  ⟨0, 3, 1, 2, 1, [0, 4, 0, 0, 0, 0, 0, -6, 0]⟩,
  ⟨1, 0, 3, 0, 1, [0, 0, 0, 0, 0, 6, 0, 0, 0]⟩,
  ⟨1, 1, 2, 1, 2, [-1195, 0, 0, 0, 0, 0, 14, 0, 0]⟩,
  ⟨1, 1, 2, 2, 2, [0, -1195, 0, 0, 0, 0, 0, 7, 0]⟩,
  ⟨1, 2, 1, 0, 1, [0, 0, -1588, 0, 0, 0, 0, 0, 6]⟩,
  ⟨1, 3, 0, 1, 1, [0, 4, 0, 0, 0, 0, 0, -6, 0]⟩,
  ⟨1, 3, 0, 2, 1, [4, 0, 0, 0, 0, 0, -12, 0, 0]⟩,
  ⟨2, 0, 2, 0, 1, [0, 0, 794, 0, 0, 0, 0, 0, -2]⟩,
  ⟨2, 1, 1, 1, 2, [0, -1195, 0, 0, 0, 0, 0, 7, 0]⟩,
  ⟨2, 1, 1, 2, 2, [-1195, 0, 0, 0, 0, 0, 14, 0, 0]⟩,
  ⟨2, 2, 0, 0, 1, [0, 0, 0, 0, 0, -16, 0, 0, 0]⟩,
  ⟨3, 0, 1, 0, 1, [0, 0, 0, 0, 0, 6, 0, 0, 0]⟩,
  ⟨3, 1, 0, 1, 1, [0, 0, 0, 0, -6, 0, 0, 0, 0]⟩,
  ⟨3, 1, 0, 2, 1, [0, 0, 0, -6, 0, 0, 0, 0, 0]⟩
]

def checkEntry (e : KLRedEntry) : Bool :=
  let Q := klFormInt e.p e.q e.r e.kind
  e.dLhs > 0 &&
  (List.range 10).all fun i =>
    (List.range 10).all fun j =>
      let rhs := (List.range 9).foldl (fun acc k =>
        acc + listGetInt e.coeffs k * matGet (listGetMat pivQList k) i j) 0
      decide (e.dLhs * matGet Q i j = rhs)

def isZeroMat10 (Q : List (List Int)) : Bool :=
  (List.range 10).all fun i => (List.range 10).all fun j => decide (matGet Q i j = 0)

def checkAll34Monomials : Bool :=
  let allTriples := (List.range 5).flatMap fun deg =>
    if deg == 0 then [] else
    (List.range (deg + 1)).flatMap fun p =>
      (List.range (deg - p + 1)).map fun q => (p, q, deg - p - q)
  let redKeys := all44KLRed.map fun e => (e.p, e.q, e.r, e.kind)
  all44KLRed.all checkEntry &&
  allTriples.all fun (p, q, r) =>
    [0, 1, 2].all fun kind =>
      if redKeys.contains (p, q, r, kind) then true
      else isZeroMat10 (klFormInt p q r kind)

theorem all_34_spin_monomials_kl_reduced : checkAll34Monomials = true := by decide

theorem n19_kl_vanishes_of_pivots {R : Type} [OrdCommRing R]
    (a : Fin 10 → R)
    (hPiv : ∀ k : Fin 9, quadForm (fun i j => intCast (pivQ k i j)) a = r0)
    (e : KLRedEntry) (he : e ∈ all44KLRed) :
    let Q := klFormInt e.p e.q e.r e.kind
    quadForm (fun i j => intCast (matGet Q i.val j.val)) a = r0 := by
  have hall := all_34_spin_monomials_kl_reduced
  unfold checkAll34Monomials at hall
  simp only [Bool.and_eq_true] at hall
  have hlist := List.all_eq_true.mp hall.1 e he
  unfold checkEntry at hlist
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlist
  rcases hlist with ⟨hdpos, hmat⟩
  apply kl_span_reduction pivQ
    (fun i j => matGet (klFormInt e.p e.q e.r e.kind) i.val j.val)
    e.dLhs hdpos (fun k => listGetInt e.coeffs k.val) ?_ a hPiv
  intro i j
  have hi := List.all_eq_true.mp hmat i.val (List.mem_range.mpr i.isLt)
  have hij := List.all_eq_true.mp hi j.val (List.mem_range.mpr j.isLt)
  have heq := decide_eq_true_eq.mp hij
  rw [heq, PIN19.RacahLP.sumFinInt_eq_foldl]
  dsimp only [pivQ]
  exact (PIN19.RacahLP.foldl_dite_range 9 (fun k => listGetInt e.coeffs k * matGet (listGetMat pivQList k) i.val j.val)).symm

end PIN19.N19KLSpan
