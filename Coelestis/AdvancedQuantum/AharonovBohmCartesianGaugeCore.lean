import Coelestis.AdvancedQuantum.AharonovBohmPolarGauge
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# QA-11 · Integer flux covariance on the punctured Cartesian plane

Identify the plane with `ℂ` over `ℝ`. In units with ħ = 1, the convention is
`Π_v(α) = -i ∂_v - α Im(conj z * v)/|z|²`. The single-valued phase
`(z/|z|)^m` shifts the flux from `α` to `α + m`. Its derivative comes
from the radial norm derivative and the real/imaginary decomposition of
`conj z * v`. The product rule gives covariance of each momentum and
hence of their squared sum. The multiplier and its inverse preserve
smooth compactly supported wave functions away from the puncture, and
the associated kinetic energy is invariant.

Physical background: Y. Aharonov and D. Bohm (1959),
doi:10.1103/physrev.115.485. The choice of closed operator domain at the
puncture and the derivation of planar scattering from that operator
remain separate questions. Catalogue parent QA-11.
Written by GPT-6.2 Sol medium.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology
set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

/-- The single-valued integer winding multiplier, evaluated off the puncture. -/
noncomputable def abCartesianGaugePhase (m : ℤ) (z : ℂ) : ℂ :=
  (z / (‖z‖ : ℂ)) ^ m

/-- The unit-flux magnetic covector at `z` in the real direction `v`. -/
noncomputable def abCartesianPotential (z v : ℂ) : ℝ :=
  (conj z * v).im / ‖z‖ ^ 2

/-- The magnetic momentum in real direction `v`. -/
noncomputable def abCartesianMomentum (α : ℝ) (ψ : ℂ → ℂ) (z v : ℂ) : ℂ :=
  -I * fderiv ℝ ψ z v - (α : ℂ) * (abCartesianPotential z v : ℂ) * ψ z

/-- Twice the unit-mass kinetic expression in the two orthogonal unit directions. -/
noncomputable def abCartesianKinetic (α : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  abCartesianMomentum α (fun w => abCartesianMomentum α ψ w 1) z 1 +
    abCartesianMomentum α (fun w => abCartesianMomentum α ψ w I) z I

/-- Smooth compactly supported functions whose support avoids the puncture. -/
def abCartesianCore (ψ : ℂ → ℂ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 0 ∉ tsupport ψ

/-- The integrated kinetic energy numerator over the punctured plane. -/
noncomputable def abCartesianEnergy (α : ℝ) (ψ : ℂ → ℂ) : ℝ :=
  ∫ z in ({0}ᶜ : Set ℂ),
    ‖abCartesianMomentum α ψ z 1‖ ^ 2 + ‖abCartesianMomentum α ψ z I‖ ^ 2

theorem ab_cartesian_gauge_norm (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ‖abCartesianGaugePhase m z‖ = 1 := by
  rw [abCartesianGaugePhase, norm_zpow, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz), one_zpow]

/-- In polar coordinates the global Cartesian phase is the established angular mode. -/
theorem ab_cartesian_gauge_polar (m : ℤ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    abCartesianGaugePhase m ((r : ℂ) * exp ((θ : ℂ) * I)) = abRingMode m θ := by
  have hR : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hNorm : ‖(r : ℂ) * exp ((θ : ℂ) * I)‖ = r := by
    rw [norm_mul, Complex.norm_of_nonneg hr.le, norm_exp_ofReal_mul_I, mul_one]
  rw [abCartesianGaugePhase, hNorm, mul_comm (r : ℂ), mul_div_cancel_right₀ _ hR,
    abRingMode, mul_assoc, exp_intCast_mul]

private theorem radial_line_deriv {z : ℂ} (hz : z ≠ 0) (v : ℂ)
    (hLine : HasDerivAt (fun t : ℝ => z + t • v) v 0) :
    HasDerivAt (fun t : ℝ => ‖z + t • v‖) ((conj z * v).re / ‖z‖) 0 := by
  have hSq : HasDerivAt (fun t : ℝ => ‖z + t • v‖ ^ 2)
      (2 * (conj z * v).re) 0 := by
    simpa [Complex.inner, mul_comm v (conj z)] using hLine.norm_sq
  have hPositive : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hSqrt := hSq.sqrt (by simpa using pow_ne_zero 2 hPositive.ne')
  have hCancel : 2 * (conj z * v).re / (2 * ‖z‖) = (conj z * v).re / ‖z‖ := by
    field_simp [hPositive.ne']
  simpa only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero, hCancel] using hSqrt

private theorem angular_line_deriv {z : ℂ} (hz : z ≠ 0) (v : ℂ) (m : ℤ)
    (hLine : HasDerivAt (fun t : ℝ => z + t • v) v 0) :
    HasDerivAt (fun t : ℝ => abCartesianGaugePhase m (z + t • v))
      ((m : ℂ) * I * (abCartesianPotential z v : ℂ) * abCartesianGaugePhase m z) 0 := by
  let R : ℂ := ‖z‖
  let s : ℂ := conj z * v
  let u : ℂ := z / R
  have hR : R ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hu : u ≠ 0 := div_ne_zero hz hR
  have hConj : R ^ 2 = z * conj z := (Complex.mul_conj' z).symm
  have hDecompose : (s.re : ℂ) + I * (s.im : ℂ) = s := by
    rw [mul_comm I]
    exact Complex.re_add_im s
  have hTangential : R ^ 2 * v - z * (s.re : ℂ) = z * I * (s.im : ℂ) := by
    calc
      R ^ 2 * v - z * (s.re : ℂ) = z * s - z * (s.re : ℂ) := by
        rw [hConj, mul_assoc]
      _ = z * ((s.re : ℂ) + I * (s.im : ℂ)) - z * (s.re : ℂ) :=
        congrArg (fun w => z * w - z * (s.re : ℂ)) hDecompose.symm
      _ = z * I * (s.im : ℂ) := by ring
  have hNorm := (radial_line_deriv hz v hLine).ofReal_comp
  have hRatio : HasDerivAt (fun t : ℝ => (z + t • v) / (‖z + t • v‖ : ℂ))
      (I * (abCartesianPotential z v : ℂ) * u) 0 := by
    have hDiv := hLine.fun_div hNorm (by simpa only [zero_smul, add_zero] using hR)
    simp only [zero_smul, add_zero, Complex.ofReal_div] at hDiv
    convert hDiv using 1
    change I * ((s.im / ‖z‖ ^ 2 : ℝ) : ℂ) * (z / R) =
      (v * R - z * ((s.re : ℂ) / R)) / R ^ 2
    rw [Complex.ofReal_div, Complex.ofReal_pow]
    change I * ((s.im : ℂ) / R ^ 2) * (z / R) = _
    apply (mul_right_cancel₀ (pow_ne_zero 3 hR))
    calc
      I * ((s.im : ℂ) / R ^ 2) * (z / R) * R ^ 3 = z * I * (s.im : ℂ) := by
        field_simp [hR]
      _ = R ^ 2 * v - z * (s.re : ℂ) := hTangential.symm
      _ = (v * R - z * ((s.re : ℂ) / R)) / R ^ 2 * R ^ 3 := by
        field_simp [hR]
  have hPower := (hasDerivAt_zpow m u (Or.inl hu)).scomp_of_eq 0 hRatio
    (by simp only [zero_smul, add_zero, u, R])
  have hPowerCoeff : u ^ (m - 1) * u = u ^ m := by
    rw [zpow_sub_one₀ hu, mul_assoc, inv_mul_cancel₀ hu, mul_one]
  have hCoeff : (I * (abCartesianPotential z v : ℂ) * u) • ((m : ℂ) * u ^ (m - 1)) =
      (m : ℂ) * I * (abCartesianPotential z v : ℂ) * u ^ m := by
    rw [smul_eq_mul, ← hPowerCoeff]
    ring
  rw [hCoeff] at hPower
  exact hPower

private theorem cartesian_phase_smooth (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (abCartesianGaugePhase m) z := by
  have hR : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hNorm : ContDiffAt ℝ ∞ (fun w : ℂ => (‖w‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℂ hz)
  have hId : ContDiffAt ℝ ∞ (fun w : ℂ => w) z := contDiffAt_id
  have hReciprocal : ContDiffAt ℝ ∞ (fun w : ℂ => (‖w‖ : ℂ)⁻¹) z :=
    hNorm.inv hR
  have hRatio : ContDiffAt ℝ ∞ (fun w : ℂ => w / (‖w‖ : ℂ)) z := by
    simpa only [div_eq_mul_inv] using hId.mul hReciprocal
  have hPowerId : AnalyticAt ℝ (fun w : ℂ => w) (z / (‖z‖ : ℂ)) := analyticAt_id
  have hPower : AnalyticAt ℝ (fun w : ℂ => w ^ m) (z / (‖z‖ : ℂ)) :=
    hPowerId.fun_zpow (div_ne_zero hz hR)
  change ContDiffAt ℝ ∞ (fun w : ℂ => (w / (‖w‖ : ℂ)) ^ m) z
  exact hPower.contDiffAt.comp z hRatio

theorem ab_cartesian_momentum_integer_gauge (α : ℝ) (m : ℤ) (ψ : ℂ → ℂ)
    {z : ℂ} (hz : z ≠ 0) (v : ℂ) (hψ : DifferentiableAt ℝ ψ z) :
    abCartesianMomentum (α + (m : ℝ)) (fun w => abCartesianGaugePhase m w * ψ w) z v =
      abCartesianGaugePhase m z * abCartesianMomentum α ψ z v := by
  have hLine : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hPhase := angular_line_deriv hz v m hLine
  have hψLine : HasDerivAt (fun t : ℝ => ψ (z + t • v)) (fderiv ℝ ψ z v) 0 :=
    hψ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hProduct : DifferentiableAt ℝ (fun w => abCartesianGaugePhase m w * ψ w) z :=
    ((cartesian_phase_smooth m hz).differentiableAt (by simp)).mul hψ
  have hProductLine := hProduct.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hApply :
      fderiv ℝ (fun w => abCartesianGaugePhase m w * ψ w) z v =
        ((m : ℂ) * I * (abCartesianPotential z v : ℂ) * abCartesianGaugePhase m z) * ψ z +
          abCartesianGaugePhase m z * fderiv ℝ ψ z v := by
    simpa only [Function.comp_def, zero_smul, add_zero] using
      hProductLine.unique (hPhase.fun_mul hψLine)
  simp only [abCartesianMomentum, hApply]
  push_cast
  linear_combination
    -(m : ℂ) * (abCartesianPotential z v : ℂ) * abCartesianGaugePhase m z * ψ z * I_sq

/-- The multiplier maps the smooth compact core into itself. -/
theorem ab_cartesian_gauge_core (m : ℤ) (ψ : ℂ → ℂ) (hψ : abCartesianCore ψ) :
    abCartesianCore (fun z => abCartesianGaugePhase m z * ψ z) := by
  obtain ⟨hSmooth, hCompact, hAvoid⟩ := hψ
  have hSupport :
      tsupport (fun z => abCartesianGaugePhase m z * ψ z) ⊆ tsupport ψ :=
    tsupport_mul_subset_right
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hCompact.of_isClosed_subset
    (isClosed_tsupport _) hSupport, fun h => hAvoid (hSupport h)⟩
  intro z
  by_cases hz : z = 0
  · subst z
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hAvoid] with w hw
    rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
  · exact (cartesian_phase_smooth m hz).mul hSmooth.contDiffAt

/-- The opposite winding is the inverse on the same core. -/
theorem ab_cartesian_gauge_inverse (m : ℤ) (ψ : ℂ → ℂ) (hψ : abCartesianCore ψ) :
    (fun z => abCartesianGaugePhase (-m) z * (abCartesianGaugePhase m z * ψ z)) = ψ := by
  funext z
  by_cases hz : z = 0
  · subst z
    simp [image_eq_zero_of_notMem_tsupport hψ.2.2]
  · have hPhase : abCartesianGaugePhase m z ≠ 0 :=
      zpow_ne_zero _ (div_ne_zero hz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))
    have hInv : abCartesianGaugePhase (-m) z = (abCartesianGaugePhase m z)⁻¹ :=
      zpow_neg _ _
    rw [hInv, ← mul_assoc, inv_mul_cancel₀ hPhase, one_mul]

set_option maxHeartbeats 750000 in
private theorem cartesian_momentum_differentiable (α : ℝ) (ψ : ℂ → ℂ)
    (hψ : ContDiff ℝ ∞ ψ) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    DifferentiableAt ℝ (fun w => abCartesianMomentum α ψ w v) z := by
  have hDerivative : ContDiff ℝ 1 (fun w => fderiv ℝ ψ w v) := by
    have hEvaluation : ContDiff ℝ 1 (fun p : ℂ × ℂ => fderiv ℝ ψ p.1 p.2) :=
      hψ.contDiff_fderiv_apply (by simp)
    have hId : ContDiff ℝ 1 (fun w : ℂ => w) := contDiff_id
    have hConst : ContDiff ℝ 1 (fun _ : ℂ => v) := contDiff_const
    simpa only [Function.comp_def] using hEvaluation.comp (hId.prodMk hConst)
  have hConj : ContDiff ℝ 1 (fun w : ℂ => conj w * v) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.mul contDiff_const
  have hNumerator : ContDiff ℝ 1 (fun w => (conj w * v).im) :=
    Complex.imCLM.contDiff.comp hConj
  have hDenominator : ContDiffAt ℝ 1 (fun w : ℂ => ‖w‖ ^ 2) z :=
    (contDiff_norm_sq ℂ).contDiffAt
  have hPotentialR : ContDiffAt ℝ 1 (fun w => abCartesianPotential w v) z :=
    hNumerator.contDiffAt.fun_div hDenominator (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hPotential : ContDiffAt ℝ 1 (fun w => (abCartesianPotential w v : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hPotentialR
  have hWave : ContDiffAt ℝ 1 ψ z := (hψ.of_le (by simp)).contDiffAt
  have hKinetic : ContDiffAt ℝ 1 (fun w => -I * fderiv ℝ ψ w v) z :=
    contDiffAt_const.mul hDerivative.contDiffAt
  have hMagnetic : ContDiffAt ℝ 1 (fun w => (α : ℂ) * (abCartesianPotential w v : ℂ) * ψ w) z :=
    (contDiffAt_const.mul hPotential).mul hWave
  exact (hKinetic.sub hMagnetic).differentiableAt_one

theorem ab_cartesian_kinetic_integer_gauge (α : ℝ) (m : ℤ) (ψ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) {z : ℂ} (hz : z ≠ 0) :
    abCartesianKinetic (α + (m : ℝ)) (fun w => abCartesianGaugePhase m w * ψ w) z =
      abCartesianGaugePhase m z * abCartesianKinetic α ψ z := by
  have hSquare (v : ℂ) :
      abCartesianMomentum (α + (m : ℝ))
        (fun w => abCartesianMomentum (α + (m : ℝ))
          (fun x => abCartesianGaugePhase m x * ψ x) w v) z v =
      abCartesianGaugePhase m z *
        abCartesianMomentum α (fun w => abCartesianMomentum α ψ w v) z v := by
    have hNear :
        (fun w => abCartesianMomentum (α + (m : ℝ))
          (fun x => abCartesianGaugePhase m x * ψ x) w v) =ᶠ[𝓝 z]
          (fun w => abCartesianGaugePhase m w * abCartesianMomentum α ψ w v) := by
      filter_upwards [eventually_ne_nhds hz] with w hw
      exact ab_cartesian_momentum_integer_gauge α m ψ hw v
        (hψ.1.differentiable (by simp) w)
    calc
      _ = abCartesianMomentum (α + (m : ℝ))
          (fun w => abCartesianGaugePhase m w * abCartesianMomentum α ψ w v) z v := by
        let lhs : ℂ → ℂ := fun w => abCartesianMomentum (α + (m : ℝ))
          (fun x => abCartesianGaugePhase m x * ψ x) w v
        let rhs : ℂ → ℂ := fun w => abCartesianGaugePhase m w * abCartesianMomentum α ψ w v
        change -I * fderiv ℝ lhs z v - _ * lhs z = -I * fderiv ℝ rhs z v - _ * rhs z
        have hEq : lhs =ᶠ[𝓝 z] rhs := hNear
        rw [hEq.fderiv_eq, hEq.eq_of_nhds]
      _ = _ := ab_cartesian_momentum_integer_gauge α m _ hz v
        (cartesian_momentum_differentiable α ψ hψ.1 hz v)
  simp only [abCartesianKinetic, hSquare, mul_add]

private theorem cartesian_momentum_zero_off_support (α : ℝ) (ψ : ℂ → ℂ) (v : ℂ)
    {z : ℂ} (hz : z ∉ tsupport ψ) : abCartesianMomentum α ψ z v = 0 := by
  have hNear : ψ =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  unfold abCartesianMomentum
  rw [hNear.fderiv_eq, hNear.eq_of_nhds, fderiv_const_apply]
  simp

/-- Compact core wave functions have finite integrated kinetic energy. -/
theorem ab_cartesian_energy_integrable (α : ℝ) (ψ : ℂ → ℂ) (hψ : abCartesianCore ψ) :
    IntegrableOn (fun z => ‖abCartesianMomentum α ψ z 1‖ ^ 2 +
      ‖abCartesianMomentum α ψ z I‖ ^ 2) ({0}ᶜ : Set ℂ) := by
  let e : ℂ → ℝ := fun z =>
    ‖abCartesianMomentum α ψ z 1‖ ^ 2 + ‖abCartesianMomentum α ψ z I‖ ^ 2
  have hZero {z : ℂ} (hz : z ∉ tsupport ψ) : e z = 0 := by
    simp [e, cartesian_momentum_zero_off_support α ψ 1 hz,
      cartesian_momentum_zero_off_support α ψ I hz]
  have hSupport : tsupport e ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport ψ)
    intro z hz
    by_contra hOutside
    exact hz (hZero hOutside)
  have hCompact : HasCompactSupport e :=
    hψ.2.1.of_isClosed_subset (isClosed_tsupport e) hSupport
  have hContinuous : Continuous e := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst z
      refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hψ.2.2] with w hw
      exact hZero hw
    · exact ((cartesian_momentum_differentiable α ψ hψ.1 hz 1).continuousAt.norm.pow 2).add
        ((cartesian_momentum_differentiable α ψ hψ.1 hz I).continuousAt.norm.pow 2)
  exact (hContinuous.integrable_of_hasCompactSupport hCompact).integrableOn

theorem ab_cartesian_energy_integer_gauge (α : ℝ) (m : ℤ) (ψ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) :
    abCartesianEnergy (α + (m : ℝ)) (fun w => abCartesianGaugePhase m w * ψ w) =
      abCartesianEnergy α ψ := by
  unfold abCartesianEnergy
  refine setIntegral_congr_fun (isClosed_singleton.isOpen_compl.measurableSet) ?_
  intro z hz
  have hz' : z ≠ 0 := by simpa using hz
  have hAt := hψ.1.differentiable (by simp) z
  dsimp only
  rw [ab_cartesian_momentum_integer_gauge α m ψ hz' 1 hAt,
    ab_cartesian_momentum_integer_gauge α m ψ hz' I hAt]
  simp only [norm_mul, ab_cartesian_gauge_norm m hz', one_mul]

end Coelestis.AdvancedQuantum
