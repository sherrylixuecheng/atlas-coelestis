import Coelestis.QuantumFieldTheory.HaagBoundaryWickMoments

/-!
# QF-240 · Tests for boundary pairing and Wick reconstruction

The smearing measure is a point mass at displacement one. The exceptional
zero-displacement sample has measure zero and is assigned different values
in the two boundary functions. A one-oscillator polynomial vacuum and its
sign-reversed field both realize the resulting nonzero two-point moment.
The fourth moment of the sign-reversed field is three.
-/

set_option autoImplicit false

open Filter MeasureTheory MvPolynomial Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory.HaagBoundaryWickMomentsTest

private def halfPlane : Set ℂ := {z | z.re < 1}

private noncomputable def contour (_ : ℝ) (n : ℕ) : ℂ :=
  ((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ)

private theorem contour_mem (y : ℝ) (n : ℕ) : contour y n ∈ halfPlane := by
  change (contour y n).re < 1
  simp only [contour, Complex.ofReal_re, sub_lt_self_iff]
  positivity

private noncomputable def boundary (exception : ℂ) (y : ℝ) : ℂ :=
  if y = 0 then exception else 1

private theorem boundary_limit (exception : ℂ) (y : ℝ) (hy : y ∉ ({0} : Set ℝ)) :
    Tendsto ((fun _ : ℂ => (1 : ℂ)) ∘ contour y) atTop (𝓝 (boundary exception y)) := by
  have hy' : y ≠ 0 := hy
  rw [boundary, ite_eq_right hy']
  exact tendsto_const_nhds

private theorem null_zero : Measure.dirac (1 : ℝ) ({0} : Set ℝ) = 0 := by
  simp

private theorem halfPlane_open : IsOpen halfPlane :=
  isOpen_lt Complex.continuous_re continuous_const

example : (∫ y, (3 : ℂ) * boundary 7 y ∂Measure.dirac (1 : ℝ)) = 3 := by
  have h := haag_complex_time_smeared_two_point (Measure.dirac (1 : ℝ)) {0} null_zero
    (fun _ : ℝ × ℝ => 1) (fun _ => 1) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ => rfl) id (fun _ hy => hy) (fun _ => halfPlane) (fun _ _ => halfPlane_open)
    (fun _ _ => (convex_halfSpace_re_lt 1).isPreconnected) (fun _ _ => by simp [halfPlane])
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => analyticOnNhd_const)
    (fun _ _ => analyticOnNhd_const) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (atTop : Filter ℕ) contour (fun y _ => Eventually.of_forall (contour_mem y))
    (boundary 7) (boundary (-4)) (boundary_limit 7) (boundary_limit (-4)) (fun _ => 3)
  rw [h.2]
  simp [boundary]

private noncomputable def oscA : Unit → Module.End ℂ (MvPolynomial Unit ℂ) :=
  fun _ => (pderiv ()).toLinearMap

private noncomputable def oscField : Unit → Module.End ℂ (MvPolynomial Unit ℂ) :=
  fun f => oscA f + LinearMap.mulLeft ℂ (X ())

private noncomputable def oscVac : MvPolynomial Unit ℂ →ₗ[ℂ] ℂ where
  toFun := constantCoeff
  map_add' := map_add constantCoeff
  map_smul' := constantCoeff_smul

private theorem osc_right (f : Unit) : oscA f 1 = 0 := pderiv_one

private theorem osc_left (f : Unit) (v : MvPolynomial Unit ℂ) :
    oscVac (oscField f v) = oscVac (oscA f v) := by
  change constantCoeff (oscA f v + X () * v) = constantCoeff (oscA f v)
  simp

private theorem osc_comm (f g : Unit) (v : MvPolynomial Unit ℂ) :
    oscA f (oscField g v) = oscField g (oscA f v) + (1 : ℂ) • v := by
  simp only [oscField, oscA, LinearMap.add_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe]
  simp only [map_add, pderiv_mul, pderiv_X_self, one_mul, one_smul]
  abel

private theorem oscVac_one : oscVac 1 = 1 := map_one constantCoeff

private theorem osc_two (f g : Unit) :
    oscVac (haagFieldWord (fun h v => oscField h v) 1 [f, g]) = 1 :=
  haag_wick_two_point oscField oscA 1 oscVac (fun _ _ => 1) oscVac_one
    osc_right osc_left osc_comm f g

private theorem neg_right (f : Unit) : (-oscA f) 1 = 0 := by simp [osc_right]

private theorem neg_left (f : Unit) (v : MvPolynomial Unit ℂ) :
    oscVac ((-oscField f) v) = oscVac ((-oscA f) v) := by simp [osc_left]

private theorem neg_comm (f g : Unit) (v : MvPolynomial Unit ℂ) :
    (-oscA f) ((-oscField g) v) = (-oscField g) ((-oscA f) v) + (1 : ℂ) • v := by
  simpa only [LinearMap.neg_apply, map_neg, neg_neg] using osc_comm f g v

private theorem neg_two (f g : Unit) :
    oscVac (haagFieldWord (fun h v => (-oscField h) v) 1 [f, g]) = 1 :=
  haag_wick_two_point (fun h => -oscField h) (fun h => -oscA h) 1 oscVac (fun _ _ => 1)
    oscVac_one neg_right neg_left neg_comm f g

example : oscVac (haagFieldWord (fun h v => (-oscField h) v) 1 [(), (), (), ()]) = 3 := by
  have h := haag_wick_moments_of_smeared_complex_time_boundary
    (Measure.dirac (1 : ℝ)) {0} null_zero (fun _ : ℝ × ℝ => 1) (fun _ => 1)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl) id (fun _ hy => hy)
    (fun _ => halfPlane) (fun _ _ => halfPlane_open)
    (fun _ _ => (convex_halfSpace_re_lt 1).isPreconnected) (fun _ _ => by simp [halfPlane])
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => analyticOnNhd_const)
    (fun _ _ => analyticOnNhd_const) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (atTop : Filter ℕ) contour (fun y _ => Eventually.of_forall (contour_mem y))
    (boundary 7) (boundary (-4)) (boundary_limit 7) (boundary_limit (-4))
    oscField oscA (fun f => -oscField f) (fun f => -oscA f) 1 1 oscVac oscVac
    (fun _ _ => 1) (fun _ _ => 1) oscVac_one oscVac_one
    osc_right neg_right osc_left neg_left osc_comm neg_comm (fun _ _ _ => 1)
    (by intro f g; simp [osc_two, boundary]) (by
      intro f g
      exact (neg_two f g).trans (by simp [boundary]))
    [(), (), (), ()]
  rw [← h, haag_wick_recursion oscField oscA 1 oscVac (fun _ _ => 1) osc_right osc_left osc_comm]
  norm_num [haagWickContract, osc_two]

end Coelestis.QuantumFieldTheory.HaagBoundaryWickMomentsTest
