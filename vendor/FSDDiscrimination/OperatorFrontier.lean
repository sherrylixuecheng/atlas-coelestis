import SpectralTransport
import QubitFrontierScalar
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

 
noncomputable section
open Matrix
open scoped ComplexOrder
namespace FiniteRecords
variable {n : Type*} [Fintype n] [DecidableEq n]

def evenMass (a b x : ℝ) := max (a+b*x) 0 + max (a-b*x) 0

private theorem even_sq (a b x : ℝ) :
    evenMass a b (Real.sqrt (x^2)) = evenMass a b x := by
  rw [Real.sqrt_sq_eq_abs]
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]
    simp only [evenMass, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]

private theorem boundMass (a b c d r : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hc1 : c ≤ 1) (hd1 : d ≤ 1) (he : c^2+d^2=2*r^2) (hb : 0 ≤ b)
    (h1 : a+b≤1) (h2 : 2*a+2*r*b≤1) (h3 : 3*a+b≤1) (h4 : 4*a≤1) :
    evenMass a b c + evenMass a b d ≤ 1 := by
  rcases le_total d c with h|h
  · have hh := BinaryTests.QuantumFrontier.blockMass c d r a b hr hd h hc1 he hb h1 h2 h3 h4
    unfold evenMass
    linarith
  · have hh := BinaryTests.QuantumFrontier.blockMass d c r a b hr hc h hd1 (by linarith) hb h1 h2 h3 h4
    unfold evenMass
    linarith

def posEffect (U : Uni n) (x : n → ℝ) (a b : ℝ) := rep U (fun i => max (a+b*x i) 0)

theorem effect_positive (U : Uni n) (x : n → ℝ) (a b : ℝ) :
    (posEffect U x a b).PosSemidef :=
  (rep_pos_iff _ _).mpr (fun _ => le_max_right _ _)

theorem effect_majorizes (U : Uni n) (x : n → ℝ) (a b : ℝ) :
    (posEffect U x a b - ((a : ℂ) • (1 : Mat n) + (b : ℂ) • rep U x)).PosSemidef := by
  rw [← rep_const U a, ← rep_scale, ← rep_add]
  unfold posEffect
  rw [← rep_sub]
  exact (rep_pos_iff _ _).mpr (fun _ => sub_nonneg.mpr (le_max_left _ _))

theorem effect_pair (U : Uni n) (x : n → ℝ) (a b : ℝ) :
    posEffect U x a b + posEffect U x a (-b) =
      rep U (fun i => evenMass a b (Real.sqrt (x i ^ 2))) := by
  simp only [even_sq]
  simp only [posEffect, ← rep_add, evenMass, neg_mul, ← sub_eq_add_neg]

 
structure Witness (X Y : Mat n) (a b : ℝ) where
  A : Mat n
  B : Mat n
  C : Mat n
  D : Mat n
  posA : A.PosSemidef
  posB : B.PosSemidef
  posC : C.PosSemidef
  posD : D.PosSemidef
  complete : A+B+(C+D)=1
  domA : (A-((a:ℂ) • (1:Mat n)+(b:ℂ) • X)).PosSemidef
  domB : (B-((a:ℂ) • (1:Mat n)+((-b:ℝ):ℂ) • X)).PosSemidef
  domC : (C-((a:ℂ) • (1:Mat n)+(b:ℂ) • Y)).PosSemidef
  domD : (D-((a:ℂ) • (1:Mat n)+((-b:ℝ):ℂ) • Y)).PosSemidef

theorem matrixFrontier (X Y : Mat n) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (r a b : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (squares : X*X + Y*Y = ((2*r^2:ℝ):ℂ) • (1:Mat n))
    (bx : ((1:Mat n)-X*X).PosSemidef) (by' : ((1:Mat n)-Y*Y).PosSemidef)
    (h1 : a+b≤1) (h2 : 2*a+2*r*b≤1) (h3 : 3*a+b≤1) (h4 : 4*a≤1) :
    Nonempty (Witness X Y a b) := by
  let U := hX.eigenvectorUnitary
  let V := hY.eigenvectorUnitary
  let x := hX.eigenvalues
  let y := hY.eigenvalues
  have hx : rep U x = X := spectralRep hX
  have hy : rep V y = Y := spectralRep hY
  let s := fun i => x i ^ 2
  let t := fun i => 2*r^2 - s i
  have hs : rep U s = X*X := by rw [show rep U s = _ from rep_sq U x, hx]
  have ht : rep U t = Y*Y := by
    change rep U (fun i => 2*r^2 - s i) = Y*Y
    rw [rep_sub U (fun _ => 2*r^2) s, rep_const, hs, ← squares]
    abel
  have hy2 : rep V (fun i => y i^2) = Y*Y := by rw [rep_sq, hy]
  have ht0 : ∀ i, 0 ≤ t i := by
    apply (rep_pos_iff U t).mp
    rw [ht, ← hy2]
    exact (rep_pos_iff _ _).mpr (fun _ => sq_nonneg _)
  have hle (z : n → ℝ) (hz : ((1:Mat n) - rep U z).PosSemidef) : ∀ i, z i ≤ 1 := by
    rw [← rep_one U, ← rep_sub] at hz
    exact fun i => sub_nonneg.mp ((rep_pos_iff _ _).mp hz i)
  have hs1 := hle s (hs ▸ bx)
  have ht1 := hle t (ht ▸ by')
  let A := posEffect U x a b
  let B := posEffect U x a (-b)
  let C := posEffect V y a b
  let D := posEffect V y a (-b)
  let R := (1:Mat n)-(A+B+(C+D))
  have rpos : R.PosSemidef := by
    change ((1:Mat n)-(posEffect U x a b + posEffect U x a (-b) +
      (posEffect V y a b + posEffect V y a (-b)))).PosSemidef
    rw [effect_pair, effect_pair]
    have key := rep_congr_fun V U (fun i => y i^2) t (hy2.trans ht.symm)
      (fun z => evenMass a b (Real.sqrt z))
    rw [key, ← rep_add, ← rep_one U, ← rep_sub]
    apply (rep_pos_iff _ _).mpr
    intro i
    apply sub_nonneg.mpr
    have sc : (Real.sqrt (s i))^2 = s i := Real.sq_sqrt (sq_nonneg _)
    have tc : (Real.sqrt (t i))^2 = t i := Real.sq_sqrt (ht0 i)
    have st : s i + t i = 2*r^2 := by dsimp [t]; ring
    exact boundMass a b _ _ r (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hr
      (by nlinarith [hs1 i]) (by nlinarith [ht1 i]) (by linarith) hb h1 h2 h3 h4
  have majX (u : ℝ) := hx ▸ effect_majorizes U x a u
  have majY (u : ℝ) := hy ▸ effect_majorizes V y a u
  refine ⟨⟨R+A,B,C,D,rpos.add (effect_positive _ _ _ _), effect_positive _ _ _ _,
    effect_positive _ _ _ _, effect_positive _ _ _ _, ?_, ?_, majX (-b), majY b, majY (-b)⟩⟩
  · dsimp only [R]; abel
  · rw [add_sub_assoc]
    exact rpos.add (majX b)

#print axioms matrixFrontier
end FiniteRecords
