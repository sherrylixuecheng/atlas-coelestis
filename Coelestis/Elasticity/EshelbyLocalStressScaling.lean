import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# EA-14 · Rescaling compact tests of a locally equilibrated Cartesian flux

A compactly supported smooth test contracts into any prescribed open
neighborhood of the base point under sufficiently small positive
scaling. Translation and Haar scaling preserve the zero weak derivative
pairing, after cancelling the nonzero derivative prefactor. This is the
rescaling step for the classical traction limit of the ellipsoid.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Coelestis.Elasticity

private abbrev X := Fin 3 → ℝ

/-- A locally equilibrated flux has zero pairing with every sufficiently small rescaled compact test. -/
theorem eshelby_local_stress_scaling (U : Set (Fin 3 → ℝ)) (hU : IsOpen U)
    (x : Fin 3 → ℝ) (hx : x ∈ U) (F : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hW : ∀ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, ∑ j : Fin 3, F y j * fderiv ℝ φ y (Pi.single j 1)) = 0)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ z : Fin 3 → ℝ, ∑ j : Fin 3, F (x + ε • z) j * fderiv ℝ φ z (Pi.single j 1)) = 0 := by
  let K := tsupport φ
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have hK : IsCompact K := hφc
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let R' := max R 0 + 1
  have hR' (z : X) (hz : z ∈ K) : ‖z‖ ≤ R' :=
    (hR z hz).trans ((le_max_left R 0).trans (lt_add_one _).le)
  have hCutC : Continuous (fun ε : ℝ => ε * R') := continuous_id.mul continuous_const
  have hCut₀ : (0 : ℝ) * R' < r := by simpa only [zero_mul] using hr
  have hCut : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * R' < r :=
    (hCutC.continuousAt.eventually_lt continuousAt_const hCut₀).filter_mono nhdsWithin_le_nhds
  have hPos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hCut, hPos] with ε hε hερ
  let S (y : X) := ε⁻¹ • (y - x)
  let T (z : X) := x + ε • z
  let ψ := φ ∘ S
  have hShift : ContDiff ℝ ∞ (fun y : X => y - x) := (contDiff_id : ContDiff ℝ ∞ (id : X → X)).sub contDiff_const
  have hS : ContDiff ℝ ∞ S := hShift.const_smul ε⁻¹
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp hS
  have hInv (z : X) : S (T z) = z := by
    simp [S, T, add_sub_cancel_left, smul_smul, hερ.ne']
  have hBack (y : X) : T (S y) = y := by
    simp only [T, S, smul_smul, mul_inv_cancel₀ hερ.ne', one_smul]
    abel
  have hBound : Function.support ψ ⊆ closedBall x (ε * R') := by
    intro y hy
    have hy' : S y ∈ K := subset_closure ((Function.mem_support).2 hy)
    rw [mem_closedBall, ← hBack y]
    change dist (x + ε • S y) x ≤ ε * R'
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hερ.le]
    exact mul_le_mul_of_nonneg_left (hR' _ hy') hερ.le
  have hψK : tsupport ψ ⊆ closedBall x (ε * R') := closure_minimal hBound isClosed_closedBall
  have hψc : HasCompactSupport ψ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport ψ) hψK
  have hψU : tsupport ψ ⊆ U := hψK.trans ((closedBall_subset_ball hε).trans hBall)
  let L : X →L[ℝ] X := ε⁻¹ • ContinuousLinearMap.id ℝ X
  have hSD (y : X) : HasFDerivAt S L y :=
    ((ContinuousLinearMap.id ℝ X).hasFDerivAt (x := y)).sub_const x |>.const_smul ε⁻¹
  have hD (j : Fin 3) (z : X) :
      fderiv ℝ ψ (T z) (Pi.single j 1) = ε⁻¹ * fderiv ℝ φ z (Pi.single j 1) := by
    have hDer := (hφ.differentiable (by simp) (S (T z))).hasFDerivAt.comp (T z) (hSD (T z))
    rw [show fderiv ℝ ψ (T z) = fderiv ℝ φ (S (T z)) ∘L L from hDer.fderiv,
      hInv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ φ z (ε⁻¹ • (Pi.single j 1 : X)) = _
    rw [map_smul, smul_eq_mul]
  let J (y : X) := ∑ j : Fin 3, F y j * fderiv ℝ ψ y (Pi.single j 1)
  have hZero : (∫ y : X, J y) = 0 := hW ψ hψ hψc hψU
  have hScaled : (∫ z : X, J (T z)) = 0 := by
    change (∫ z : X, (fun y => J (x + y)) (ε • z)) = 0
    rw [Measure.integral_comp_smul (volume : Measure X) (fun y => J (x + y)) ε,
      integral_add_left_eq_self, hZero, smul_zero]
  have hEq (z : X) : J (T z) =
      ε⁻¹ * ∑ j : Fin 3, F (T z) j * fderiv ℝ φ z (Pi.single j 1) := by
    simp_rw [J, hD]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hEq] at hScaled
  rw [integral_const_mul] at hScaled
  exact (mul_eq_zero.mp hScaled).resolve_left (inv_ne_zero hερ.ne')

end Coelestis.Elasticity
