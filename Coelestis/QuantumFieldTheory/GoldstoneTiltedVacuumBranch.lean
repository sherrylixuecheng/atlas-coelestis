import Coelestis.QuantumFieldTheory.GoldstoneTiltedQuartic
import Mathlib.Topology.Order.IntermediateValue

/-!
# QF-11 · Selecting a quartic vacuum with a linear source

An external source of positive strength in a given unit direction
selects a unique minimum of the real radial quartic potential.
The equilibrium radius solves the scalar cubic branch outside the
unperturbed sphere. Comparing its factorized derivative with the
source strength bounds the radial displacement. The Hessian on
directions orthogonal to the source has curvature equal to the
source strength divided by the selected radius.

This is a classical order-parameter calculation in a real
inner-product space. It concerns the explicitly tilted potential;
the quantum spectral theorem is a separate question. For symmetry
breaking context see Goldstone, Salam and Weinberg (1962),
DOI 10.1103/PhysRev.127.965.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace InnerProductSpace

namespace Coelestis.QuantumFieldTheory

/-- Every positive source strength meets the exterior branch of the
cubic within the linear displacement bound. -/
theorem goldstone_tilted_radius_exists (coupling r η : ℝ) (hCoupling : 0 < coupling) (hr : 0 < r) (hη : 0 < η) :
    ∃ t : ℝ, r < t ∧ t - r ≤ η / (8 * coupling * r ^ 2) ∧ 4 * coupling * t * (t ^ 2 - r ^ 2) = η := by
  let F (t : ℝ) := 4 * coupling * t * (t ^ 2 - r ^ 2)
  let b := r + η / (8 * coupling * r ^ 2)
  have hDen : 0 < 8 * coupling * r ^ 2 := by positivity
  have hb : r ≤ b := le_add_of_nonneg_right (div_nonneg hη.le hDen.le)
  have hBound (t : ℝ) (ht : r ≤ t) : 8 * coupling * r ^ 2 * (t - r) ≤ F t := by
    have hProduct : 2 * r ^ 2 ≤ t * (t + r) := calc
      _ = r * (r + r) := by ring
      _ ≤ _ := mul_le_mul ht (by linarith) (by positivity) (hr.le.trans ht)
    have hFactor := mul_le_mul_of_nonneg_left hProduct
      (mul_nonneg (by positivity : 0 ≤ 4 * coupling) (sub_nonneg.mpr ht))
    convert hFactor using 1 <;> (try dsimp only [F]) <;> ring
  have hAtB : 8 * coupling * r ^ 2 * (b - r) = η := by
    dsimp only [b]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hDen.ne']
  have hFr : F r = 0 := by simp [F]
  have hCont : Continuous F := by unfold F; fun_prop
  have hBetween : η ∈ Icc (F r) (F b) :=
    ⟨by simpa only [hFr] using hη.le, by simpa only [hAtB] using hBound b hb⟩
  obtain ⟨t, ht, hEq⟩ := intermediate_value_Icc hb hCont.continuousOn hBetween
  have htStrict : r < t := by
    apply lt_of_le_of_ne ht.1
    intro hrt
    rw [← hrt, hFr] at hEq
    exact hη.ne' hEq.symm
  refine ⟨t, htStrict, ?_, hEq⟩
  dsimp only [b] at ht
  linarith only [ht.2]

/-- The exterior branch gives a strict global minimum and its exact
source-dependent transverse curvature. -/
theorem goldstone_tilted_vacuum_branch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (coupling r η : ℝ) (e : E) (he : ‖e‖ = 1) (hCoupling : 0 < coupling) (hr : 0 < r) (hη : 0 < η) :
    ∃ t : ℝ, r < t ∧ t - r ≤ η / (8 * coupling * r ^ 2) ∧ 4 * coupling * t * (t ^ 2 - r ^ 2) = η ∧
      (∀ x : E, x ≠ t • e →
        goldstoneTiltedQuartic coupling r (η • e) (t • e) < goldstoneTiltedQuartic coupling r (η • e) x) ∧
      ∀ u : E, ⟪e, u⟫_ℝ = 0 →
        fderiv ℝ (fderiv ℝ (goldstoneTiltedQuartic coupling r (η • e))) (t • e) u u =
          η / t * ‖u‖ ^ 2 := by
  obtain ⟨t, ht, hDisplacement, hEq⟩ := goldstone_tilted_radius_exists coupling r η hCoupling hr hη
  have htPos := hr.trans ht
  have hv : ‖t • e‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htPos, he, mul_one]
  have hSource : η • e = (4 * coupling * (‖t • e‖ ^ 2 - r ^ 2)) • (t • e) := by
    rw [hv, smul_smul, show 4 * coupling * (t ^ 2 - r ^ 2) * t = η by linear_combination hEq]
  have hRadius : r ^ 2 < ‖t • e‖ ^ 2 := by
    rw [hv]
    exact pow_lt_pow_left₀ ht hr.le (by decide)
  have hCurvature : 4 * coupling * (t ^ 2 - r ^ 2) = η / t :=
    (eq_div_iff htPos.ne').2 (by linear_combination hEq)
  refine ⟨t, ht, hDisplacement, hEq,
    goldstone_tilted_quartic_strict_min coupling r (η • e) (t • e) hCoupling hRadius hSource, ?_⟩
  intro u hu
  simp [goldstone_tilted_quartic_hessian, hv, hCurvature, real_inner_smul_left,
    hu, real_inner_self_eq_norm_sq]

end Coelestis.QuantumFieldTheory
