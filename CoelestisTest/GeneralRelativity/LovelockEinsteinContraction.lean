import Coelestis.GeneralRelativity.LovelockEinsteinContraction

/-! GR-15 supplement checks. The tensor `R c d e f = (c − d)(e − f)` (indices
read as naturals) is nonzero, antisymmetric in each pair, pair-symmetric and
obeys the first Bianchi identity. The first-order Lovelock component is then
the mixed Einstein tensor: it vanishes identically in two dimensions, and in
three dimensions `G⁰₀ = R₀₀ − R/2 = 5 − 12/2 = −1`. -/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity.LovelockEinsteinContractionTest

/-- A nonzero curvature-like tensor with both pair antisymmetries. -/
noncomputable def epsCurv (n : ℕ) (c d e f : Fin n) : ℝ :=
  (((c : ℕ) : ℝ) - (d : ℕ)) * (((e : ℕ) : ℝ) - (f : ℕ))

theorem epsCurv_left (n : ℕ) :
    ∀ c d e f : Fin n, epsCurv n c d e f = -epsCurv n d c e f := by
  intro c d e f
  simp only [epsCurv]
  ring

theorem epsCurv_right (n : ℕ) :
    ∀ c d e f : Fin n, epsCurv n c d e f = -epsCurv n c d f e := by
  intro c d e f
  simp only [epsCurv]
  ring

example : epsCurv 2 0 1 0 1 = 1 := by
  norm_num [epsCurv]

/-- Witness of the explicit contraction theorem in four dimensions. -/
example (a b : Fin 4) :
    -(1 / 4 : ℝ) * (∑ c, ∑ d, ∑ e, ∑ f,
      (Matrix.of (fun i j : Fin 3 =>
        if (![a, c, d] : Fin 3 → Fin 4) i = (![b, e, f] : Fin 3 → Fin 4) j
        then (1 : ℝ) else 0)).det * epsCurv 4 e f c d) =
    (∑ d, epsCurv 4 a d b d) - (if a = b then (1 : ℝ) else 0) *
      (∑ c, ∑ d, epsCurv 4 c d c d) / 2 :=
  lovelockEinstein_explicit_contraction (epsCurv 4) a b (epsCurv_left 4) (epsCurv_right 4)

/-- Known answer: the two-dimensional Einstein tensor vanishes. -/
example : lovelockTensorComponent 1 (epsCurv 2) 0 0 = 0 := by
  rw [lovelockTensorComponent_one_eq_einstein _ 0 0 (epsCurv_left 2) (epsCurv_right 2)]
  norm_num [epsCurv, Fin.sum_univ_two]

example : lovelockTensorComponent 1 (epsCurv 2) 0 1 = 0 := by
  rw [lovelockTensorComponent_one_eq_einstein _ 0 1 (epsCurv_left 2) (epsCurv_right 2)]
  norm_num [epsCurv, Fin.sum_univ_two]

example : lovelockTensorComponent 1 (epsCurv 2) 1 1 = 0 := by
  rw [lovelockTensorComponent_one_eq_einstein _ 1 1 (epsCurv_left 2) (epsCurv_right 2)]
  norm_num [epsCurv, Fin.sum_univ_two]

/-- Known answer in three dimensions: `G⁰₀ = 5 − 12/2 = −1`. -/
example : lovelockTensorComponent 1 (epsCurv 3) 0 0 = -1 := by
  rw [lovelockTensorComponent_one_eq_einstein _ 0 0 (epsCurv_left 3) (epsCurv_right 3)]
  norm_num [epsCurv, Fin.sum_univ_three]

end Coelestis.GeneralRelativity.LovelockEinsteinContractionTest
