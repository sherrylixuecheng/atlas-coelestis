import Coelestis.AdvancedQuantum.AharonovBohmCartesianGaugeCore
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# QA-11 · Symmetric magnetic momentum pairing on the punctured core

For the actual Cartesian Aharonov–Bohm covector, each directional
momentum has a symmetric complex pairing on smooth compactly supported
functions with topological support away from the origin. Real-direction
integration by parts treats the derivative. The potential is real,
which makes its multiplication pairing Hermitian. The cutoff implicit
in the domain keeps all products continuous and compactly supported.

Physical background: Y. Aharonov and D. Bohm (1959),
doi:10.1103/physrev.115.485. The momentum maps the core into itself, so the same pairing applies
twice to the magnetic kinetic expression. This module treats the
differential expressions on the common punctured core.
Catalogue parent QA-11. Written by GPT-6.2 Sol medium.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology
set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

private theorem continuous_dirDeriv (ψ : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (v : ℂ) :
    Continuous (fun z => fderiv ℝ ψ z v) := by
  have hBundled : ContDiff ℝ 0 (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  exact hBundled.continuous.clm_apply continuous_const

private theorem conj_dirDeriv (ψ : ℂ → ℂ) (hψ : Differentiable ℝ ψ) (z v : ℂ) :
    fderiv ℝ (fun w => conj (ψ w)) z v = conj (fderiv ℝ ψ z v) := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have h : HasFDerivAt (fun w => conj (ψ w)) (C.comp (fderiv ℝ ψ z)) z :=
    C.hasFDerivAt.comp z (hψ z).hasFDerivAt
  rw [h.fderiv]
  rfl

private theorem magnetic_pairing_integrable (α : ℝ) (ψ φ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) (hφ : abCartesianCore φ) (v : ℂ) :
    Integrable (fun z => ((α : ℂ) * (abCartesianPotential z v : ℂ)) *
      conj (ψ z) * φ z) (volume : Measure ℂ) := by
  let V : ℂ → ℂ := fun z => ((α : ℂ) * (abCartesianPotential z v : ℂ)) *
    conj (ψ z) * φ z
  have hContinuous : Continuous V := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst z
      refine (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hψ.2.2] with w hw
      simp only [V, image_eq_zero_of_notMem_tsupport hw, map_zero, mul_zero, zero_mul]
    · have hNum : Continuous (fun w : ℂ => (conj w * v).im) :=
        Complex.continuous_im.comp (Complex.continuous_conj.mul continuous_const)
      have hDen : Continuous (fun w : ℂ => ‖w‖ ^ 2) := continuous_norm.pow 2
      have hPotR : ContinuousAt (fun w => abCartesianPotential w v) z :=
        hNum.continuousAt.div hDen.continuousAt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
      have hPot : ContinuousAt (fun w => (abCartesianPotential w v : ℂ)) z :=
        Complex.ofRealCLM.continuous.continuousAt.comp hPotR
      exact ((continuousAt_const.mul hPot).mul
        (Complex.continuous_conj.comp hψ.1.continuous).continuousAt).mul
        hφ.1.continuous.continuousAt
  have hCompact : HasCompactSupport V := hφ.2.1.mul_left
  exact hContinuous.integrable_of_hasCompactSupport hCompact

/-- The real magnetic potential and real-direction derivative give a symmetric pairing. -/
theorem ab_cartesian_momentum_symmetric (α : ℝ) (ψ φ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) (hφ : abCartesianCore φ) (v : ℂ) :
    (∫ z : ℂ, conj (abCartesianMomentum α ψ z v) * φ z) =
      ∫ z : ℂ, conj (ψ z) * abCartesianMomentum α φ z v := by
  let X : ℂ → ℂ := fun z => conj (fderiv ℝ ψ z v) * φ z
  let Y : ℂ → ℂ := fun z => conj (ψ z) * fderiv ℝ φ z v
  let V : ℂ → ℂ := fun z => ((α : ℂ) * (abCartesianPotential z v : ℂ)) *
    conj (ψ z) * φ z
  have hψConjSmooth : ContDiff ℝ ∞ (fun z => conj (ψ z)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hψ.1
  have hψConjCompact : HasCompactSupport (fun z => conj (ψ z)) :=
    hψ.2.1.comp_left (map_zero (starRingEnd ℂ))
  have hX : Integrable X volume :=
    ((Complex.continuous_conj.comp (continuous_dirDeriv ψ hψ.1 v)).mul
      hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  have hY : Integrable Y volume :=
    (hψConjSmooth.continuous.mul
      (continuous_dirDeriv φ hφ.1 v)).integrable_of_hasCompactSupport hψConjCompact.mul_right
  have hV : Integrable V volume := magnetic_pairing_integrable α ψ φ hψ hφ v
  have hψDeriv : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hX' : Integrable (fun z => fderiv ℝ (fun w => conj (ψ w)) z v * φ z)
      (volume : Measure ℂ) := by
    simpa only [conj_dirDeriv ψ hψDeriv] using hX
  have hProduct : Integrable (fun z => conj (ψ z) * φ z) (volume : Measure ℂ) :=
    (hψConjSmooth.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport
      hφ.2.1.mul_left
  have hParts : (∫ z, Y z) = - (∫ z, X z) := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hX' hY hProduct
      (fun z _ => hψConjSmooth.differentiable (by simp) z)
      (fun z _ => hφ.1.differentiable (by simp) z)
    simpa only [conj_dirDeriv ψ hψDeriv] using h
  have hLeft : (fun z => conj (abCartesianMomentum α ψ z v) * φ z) =
      fun z => I * X z - V z := by
    funext z
    simp only [abCartesianMomentum, map_sub, map_mul, map_neg, conj_I, conj_ofReal, X, V]
    ring
  have hRight : (fun z => conj (ψ z) * abCartesianMomentum α φ z v) =
      fun z => -I * Y z - V z := by
    funext z
    dsimp only [abCartesianMomentum, Y, V]
    ring
  rw [hLeft, hRight, integral_sub (hX.const_mul I) hV, integral_sub (hY.const_mul (-I)) hV,
    integral_const_mul, integral_const_mul, hParts, neg_mul_neg]

set_option maxHeartbeats 750000 in
/-- Differentiation and multiplication by the magnetic potential preserve the punctured core. -/
theorem ab_cartesian_momentum_preserves_core (α : ℝ) (ψ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) (v : ℂ) :
    abCartesianCore (fun z => abCartesianMomentum α ψ z v) := by
  let P : ℂ → ℂ := fun z => abCartesianMomentum α ψ z v
  have hZero {z : ℂ} (hz : z ∉ tsupport ψ) : P z = 0 := by
    have hNear : ψ =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    dsimp only [P, abCartesianMomentum]
    rw [hNear.fderiv_eq, hNear.eq_of_nhds, fderiv_const_apply]
    simp
  have hSupport : tsupport P ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport ψ)
    intro z hz
    by_contra hOutside
    exact hz (hZero hOutside)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hψ.2.1.of_isClosed_subset
    (isClosed_tsupport P) hSupport, fun h => hψ.2.2 (hSupport h)⟩
  intro z
  by_cases hz : z = 0
  · subst z
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hψ.2.2] with w hw
    exact hZero hw
  · have hBundled : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.1.fderiv_right (by simp)
    have hDerivative : ContDiff ℝ ∞ (fun w => fderiv ℝ ψ w v) :=
      hBundled.clm_apply contDiff_const
    have hConj : ContDiff ℝ ∞ (fun w : ℂ => conj w * v) :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.mul contDiff_const
    have hNumerator : ContDiff ℝ ∞ (fun w => (conj w * v).im) :=
      Complex.imCLM.contDiff.comp hConj
    have hDenominator : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) z :=
      (contDiff_norm_sq ℂ).contDiffAt
    have hPotentialR : ContDiffAt ℝ ∞ (fun w => abCartesianPotential w v) z :=
      hNumerator.contDiffAt.fun_div hDenominator (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
    have hPotential : ContDiffAt ℝ ∞ (fun w => (abCartesianPotential w v : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z hPotentialR
    have hKinetic : ContDiffAt ℝ ∞ (fun w => -I * fderiv ℝ ψ w v) z :=
      contDiffAt_const.mul hDerivative.contDiffAt
    have hMagnetic : ContDiffAt ℝ ∞ (fun w => (α : ℂ) * (abCartesianPotential w v : ℂ) * ψ w) z :=
      (contDiffAt_const.mul hPotential).mul hψ.1.contDiffAt
    exact hKinetic.sub hMagnetic

private theorem compact_core_pairing_integrable (ψ φ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) (hφ : abCartesianCore φ) :
    Integrable (fun z => conj (ψ z) * φ z) (volume : Measure ℂ) := by
  have h : Continuous (fun z => conj (ψ z) * φ z) :=
    (Complex.continuous_conj.comp hψ.1.continuous).mul hφ.1.continuous
  exact h.integrable_of_hasCompactSupport hφ.2.1.mul_left

theorem ab_cartesian_kinetic_symmetric (α : ℝ) (ψ φ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) (hφ : abCartesianCore φ) :
    (∫ z : ℂ, conj (abCartesianKinetic α ψ z) * φ z) =
      ∫ z : ℂ, conj (ψ z) * abCartesianKinetic α φ z := by
  let P (v : ℂ) (f : ℂ → ℂ) := fun z => abCartesianMomentum α f z v
  have hP (v : ℂ) (f : ℂ → ℂ) (hf : abCartesianCore f) : abCartesianCore (P v f) :=
    ab_cartesian_momentum_preserves_core α f hf v
  have hSquare (v : ℂ) :
      (∫ z, conj (P v (P v ψ) z) * φ z) = ∫ z, conj (ψ z) * P v (P v φ) z := by
    calc
      _ = ∫ z, conj (P v ψ z) * P v φ z :=
        ab_cartesian_momentum_symmetric α (P v ψ) φ (hP v ψ hψ) hφ v
      _ = _ := ab_cartesian_momentum_symmetric α ψ (P v φ) hψ (hP v φ hφ) v
  have hLeft (v : ℂ) : Integrable (fun z => conj (P v (P v ψ) z) * φ z) volume :=
    compact_core_pairing_integrable _ _ (hP v _ (hP v ψ hψ)) hφ
  have hRight (v : ℂ) : Integrable (fun z => conj (ψ z) * P v (P v φ) z) volume :=
    compact_core_pairing_integrable _ _ hψ (hP v _ (hP v φ hφ))
  change (∫ z, conj (P 1 (P 1 ψ) z + P I (P I ψ) z) * φ z) =
    ∫ z, conj (ψ z) * (P 1 (P 1 φ) z + P I (P I φ) z)
  simp only [map_add, add_mul, mul_add]
  rw [integral_add (hLeft 1) (hLeft I), integral_add (hRight 1) (hRight I),
    hSquare 1, hSquare I]

end Coelestis.AdvancedQuantum
