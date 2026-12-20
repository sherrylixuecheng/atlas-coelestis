import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import CoelestisStatements.SoftMatter.MaierSaupeOblateExclusion

/-!
# PS-14 · Maier–Saupe coexistence over signed fixed-axis uniaxial densities

The order parameter is the P₂ moment of a normalized nonnegative density
in the polar cosine. The moment may have either sign. The Gibbs entropy
inequality at field x = m/(2b) bounds the density free energy below by the
signed scalar-field free energy. At the continuum coexistence coupling
the isotropic density and a positive-order Gibbs density attain zero.
Every admissible negative-order density has strictly positive free
energy there. The director is fixed, and the biaxial tensor problem is
separate.

PS-14. Restrict the fixed-axis coexistence theorem to nonnegative order.
The isotropic minimizer cannot have negative order, since every such
density has strictly positive free energy at coexistence.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace Coelestis.SoftMatter

/-- Isotropic angular measure in the polar-cosine coordinate. -/
noncomputable def maierSaupeAngularMeasure : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioc (-1 : ℝ) 1)

/-- The angular quadrupole. -/
noncomputable def maierSaupePolarOrder (u : ℝ) : ℝ := (3 * u ^ 2 - 1) / 2

/-- The order parameter of an angular density. -/
noncomputable def maierSaupeDensityMoment (f : ℝ → ℝ) : ℝ :=
  ∫ u, f u * maierSaupePolarOrder u ∂maierSaupeAngularMeasure

/-- The physical free energy, with coupling 1/(2b). -/
noncomputable def maierSaupeDensityEnergy (b : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ u, f u * Real.log (f u) ∂maierSaupeAngularMeasure) -
    maierSaupeDensityMoment f ^ 2 / (4 * b)

/-- The normalized Boltzmann density for the scalar molecular field. -/
noncomputable def maierSaupeGibbsDensity (x u : ℝ) : ℝ :=
  Real.exp (x * maierSaupePolarOrder u) / maierSaupeAngularZ x

/-- Normalized uniaxial density with finite entropy and either sign of the order parameter. -/
def IsMaierSaupeUniaxialDensity (f : ℝ → ℝ) : Prop :=
  (∀ u, 0 ≤ f u) ∧ Integrable f maierSaupeAngularMeasure ∧
    (∫ u, f u ∂maierSaupeAngularMeasure) = 1 ∧
    Integrable (fun u => f u * maierSaupePolarOrder u) maierSaupeAngularMeasure ∧
    Integrable (fun u => f u * Real.log (f u)) maierSaupeAngularMeasure

private theorem maierSaupe_signed_angular_integral (f : ℝ → ℝ) :
    (∫ u, f u ∂maierSaupeAngularMeasure) = ∫ u in (-1 : ℝ)..1, f u / 2 := by
  rw [maierSaupeAngularMeasure, integral_smul_measure, ENNReal.toReal_inv,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  norm_num [smul_eq_mul, div_eq_mul_inv, integral_mul_const] <;> ring

private theorem maierSaupe_signed_angular_integrable (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable f maierSaupeAngularMeasure := by
  unfold maierSaupeAngularMeasure
  exact (hf.integrableOn_Ioc : IntegrableOn f (Ioc (-1 : ℝ) 1) volume).smul_measure
    (show (2 : ℝ≥0∞)⁻¹ ≠ ∞ by simp)

private theorem maierSaupe_signed_angularZ_positive (x : ℝ) : 0 < maierSaupeAngularZ x := by
  have hExp : Continuous (fun u => Real.exp (x * maierSaupePolarOrder u) / 2) := by
    unfold maierSaupePolarOrder
    fun_prop
  have hmin := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hExp.continuousOn
  obtain ⟨u, _, hu⟩ := hmin
  have hl := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
    (intervalIntegrable_const (c := Real.exp (x * maierSaupePolarOrder u) / 2))
    (hExp.intervalIntegrable (-1) 1) (fun v hv => hu hv)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hl
  exact lt_of_lt_of_le (by positivity) hl

private theorem maierSaupe_signed_gibbs_log (x u : ℝ) :
    Real.log (maierSaupeGibbsDensity x u) =
      x * maierSaupePolarOrder u - Real.log (maierSaupeAngularZ x) := by
  rw [maierSaupeGibbsDensity, Real.log_div (Real.exp_pos _).ne'
    (maierSaupe_signed_angularZ_positive x).ne', Real.log_exp]

/-- Every real field gives a normalized angular Gibbs density. -/
theorem maierSaupe_signed_gibbs_admissible (x : ℝ) :
    IsMaierSaupeUniaxialDensity (maierSaupeGibbsDensity x) := by
  let q := maierSaupeGibbsDensity x
  let P := maierSaupePolarOrder
  let μ := maierSaupeAngularMeasure
  have hq : Continuous q := by unfold q maierSaupeGibbsDensity maierSaupePolarOrder; fun_prop
  have hP : Continuous P := by unfold P maierSaupePolarOrder; fun_prop
  have hMass : (∫ u, q u ∂μ) = 1 := by
    change (∫ u, Real.exp (x * P u) / maierSaupeAngularZ x ∂μ) = 1
    rw [integral_div, maierSaupe_signed_angular_integral]
    change maierSaupeAngularZ x / maierSaupeAngularZ x = 1
    exact div_self (maierSaupe_signed_angularZ_positive x).ne'
  refine ⟨fun u => div_nonneg (Real.exp_pos _).le (maierSaupe_signed_angularZ_positive x).le,
    maierSaupe_signed_angular_integrable _ hq, hMass,
    maierSaupe_signed_angular_integrable _ (hq.mul hP), ?_⟩
  simp_rw [maierSaupe_signed_gibbs_log]
  exact maierSaupe_signed_angular_integrable _ (hq.mul ((continuous_const.mul hP).sub continuous_const))

private theorem maierSaupe_signed_gibbs_bound (f : ℝ → ℝ) (hf : IsMaierSaupeUniaxialDensity f)
    (x : ℝ) :
    x * maierSaupeDensityMoment f - Real.log (maierSaupeAngularZ x) ≤
      ∫ u, f u * Real.log (f u) ∂maierSaupeAngularMeasure := by
  let q := maierSaupeGibbsDensity x
  let P := maierSaupePolarOrder
  let l := Real.log (maierSaupeAngularZ x)
  obtain ⟨hf0, hfi, hfm, hP, hE⟩ := hf
  obtain ⟨_, hqi, hqm, _, _⟩ := maierSaupe_signed_gibbs_admissible x
  have hpt (u : ℝ) : x * (f u * P u) - l * f u + (f u - q u) ≤ f u * Real.log (f u) := by
    have hq : 0 < q u := div_pos (Real.exp_pos _) (maierSaupe_signed_angularZ_positive x)
    rcases eq_or_lt_of_le (hf0 u) with hz | hfu
    · simp [← hz, hq.le]
    have h := mul_le_mul_of_nonneg_left (Real.self_sub_one_le_mul_log
      (div_nonneg hfu.le hq.le)) hq.le
    rw [Real.log_div hfu.ne' hq.ne', show Real.log (q u) = x * P u - l from
      maierSaupe_signed_gibbs_log x u] at h
    have hL : q u * (f u / q u - 1) = f u - q u := by field_simp [hq.ne'] <;> ring
    have hR : q u * (f u / q u * (Real.log (f u) - (x * P u - l))) =
        f u * (Real.log (f u) - (x * P u - l)) := by field_simp [hq.ne'] <;> ring
    rw [hL, hR] at h
    linarith only [h]
  let μ := maierSaupeAngularMeasure
  have h₁ : Integrable (fun u => x * (f u * P u)) μ := hP.const_mul x
  have h₂ : Integrable (fun u => l * f u) μ := hfi.const_mul l
  have h₃ : Integrable q μ := hqi
  calc
    _ = ((∫ u, x * (f u * P u) ∂μ) - (∫ u, l * f u ∂μ)) +
        ((∫ u, f u ∂μ) - (∫ u, q u ∂μ)) := by
      rw [integral_const_mul, integral_const_mul, hfm, hqm, sub_self, add_zero, mul_one]
      rfl
    _ = (∫ u, x * (f u * P u) - l * f u ∂μ) + (∫ u, f u - q u ∂μ) :=
      congrArg₂ (· + ·) (integral_sub h₁ h₂).symm (integral_sub hfi h₃).symm
    _ = ∫ u, x * (f u * P u) - l * f u + (f u - q u) ∂μ :=
      (integral_add (h₁.sub h₂) (hfi.sub h₃)).symm
    _ ≤ _ := integral_mono ((h₁.sub h₂).add (hfi.sub h₃)) hE hpt

/-- The scalar field at the density's signed moment gives a lower bound on its free energy. -/
theorem maierSaupe_signed_density_energy_lower (b : ℝ) (hb : 0 < b)
    (f : ℝ → ℝ) (hf : IsMaierSaupeUniaxialDensity f) :
    let x := maierSaupeDensityMoment f / (2 * b)
    b * x ^ 2 - Real.log (maierSaupeAngularZ x) ≤ maierSaupeDensityEnergy b f := by
  let m := maierSaupeDensityMoment f
  let x := m / (2 * b)
  have h := maierSaupe_signed_gibbs_bound f hf x
  have he : x * m - m ^ 2 / (4 * b) = b * x ^ 2 := by
    dsimp only [x]
    field_simp [hb.ne'] <;> ring
  change b * x ^ 2 - Real.log (maierSaupeAngularZ x) ≤
    (∫ u, f u * Real.log (f u) ∂maierSaupeAngularMeasure) - m ^ 2 / (4 * b)
  change x * m - Real.log (maierSaupeAngularZ x) ≤ _ at h
  linarith only [h, he]

/-- The Gibbs energy equals the scalar field free energy minus a nonnegative square. -/
theorem maierSaupe_signed_gibbs_energy (b : ℝ) (hb : 0 < b) (x : ℝ) :
    let q := maierSaupeGibbsDensity x
    maierSaupeDensityEnergy b q = b * x ^ 2 - Real.log (maierSaupeAngularZ x) -
      (maierSaupeDensityMoment q - 2 * b * x) ^ 2 / (4 * b) := by
  let q := maierSaupeGibbsDensity x
  let m := maierSaupeDensityMoment q
  let μ := maierSaupeAngularMeasure
  obtain ⟨_, hqi, hqm, hqP, _⟩ := maierSaupe_signed_gibbs_admissible x
  have hEntropy : (∫ u, q u * Real.log (q u) ∂μ) = x * m - Real.log (maierSaupeAngularZ x) := by
    have hp (u : ℝ) : q u * Real.log (q u) =
        x * (q u * maierSaupePolarOrder u) - Real.log (maierSaupeAngularZ x) * q u := by
      rw [show Real.log (q u) = _ from maierSaupe_signed_gibbs_log x u]
      ring
    simp_rw [hp]
    rw [integral_sub (hqP.const_mul _) (hqi.const_mul _), integral_const_mul,
      integral_const_mul, hqm, mul_one] <;> rfl
  change (∫ u, q u * Real.log (q u) ∂μ) - m ^ 2 / (4 * b) = _
  rw [hEntropy]
  change x * m - Real.log (maierSaupeAngularZ x) - m ^ 2 / (4 * b) =
    b * x ^ 2 - Real.log (maierSaupeAngularZ x) - (m - 2 * b * x) ^ 2 / (4 * b)
  field_simp [hb.ne'] <;> ring

/-- The isotropic and positive-order Gibbs densities attain the global signed uniaxial minimum. -/
theorem maierSaupe_signed_density_coexistence :
    ∃ b y : ℝ, 1 / 10 < b ∧ 0 < y ∧
      IsMaierSaupeUniaxialDensity (fun _ => 1) ∧
      IsMaierSaupeUniaxialDensity (maierSaupeGibbsDensity y) ∧
      maierSaupeDensityMoment (maierSaupeGibbsDensity y) = 2 * b * y ∧
      maierSaupeDensityEnergy b (fun _ => 1) = 0 ∧
      maierSaupeDensityEnergy b (maierSaupeGibbsDensity y) = 0 ∧
      (∀ f, IsMaierSaupeUniaxialDensity f → 0 ≤ maierSaupeDensityEnergy b f) ∧
      (∀ f, IsMaierSaupeUniaxialDensity f → maierSaupeDensityMoment f < 0 →
        0 < maierSaupeDensityEnergy b f) := by
  obtain ⟨b, y, hb, hy, hzero, hyZero, hF, hneg⟩ := maierSaupe_signed_uniaxial_coexistence
  have hb0 : 0 < b := by linarith
  have hAll (f : ℝ → ℝ) (hf : IsMaierSaupeUniaxialDensity f) : 0 ≤ maierSaupeDensityEnergy b f :=
    (hF (maierSaupeDensityMoment f / (2 * b))).trans (maierSaupe_signed_density_energy_lower b hb0 f hf)
  have hOblate (f : ℝ → ℝ) (hf : IsMaierSaupeUniaxialDensity f) (hm : maierSaupeDensityMoment f < 0) :
      0 < maierSaupeDensityEnergy b f :=
    (hneg _ (div_neg_of_neg_of_pos hm (by positivity))).trans_le
      (maierSaupe_signed_density_energy_lower b hb0 f hf)
  have hq0 : maierSaupeGibbsDensity 0 = fun _ => 1 := by
    funext u
    norm_num [maierSaupeGibbsDensity, maierSaupeAngularZ, intervalIntegral.integral_const, smul_eq_mul]
  have hq := maierSaupe_signed_gibbs_admissible y
  have hqEq (x : ℝ) (hx : b * x ^ 2 - Real.log (maierSaupeAngularZ x) = 0) :
      maierSaupeDensityEnergy b (maierSaupeGibbsDensity x) = 0 ∧
        maierSaupeDensityMoment (maierSaupeGibbsDensity x) = 2 * b * x := by
    let q := maierSaupeGibbsDensity x
    let d := maierSaupeDensityMoment q - 2 * b * x
    have he := maierSaupe_signed_gibbs_energy b hb0 x
    change maierSaupeDensityEnergy b q = (b * x ^ 2 - Real.log (maierSaupeAngularZ x)) -
      d ^ 2 / (4 * b) at he
    rw [hx, zero_sub] at he
    have hd0 : 0 ≤ d ^ 2 / (4 * b) := by positivity
    have hFree := hAll q (maierSaupe_signed_gibbs_admissible x)
    have hE : maierSaupeDensityEnergy b q = 0 := by linarith only [he, hd0, hFree]
    have hSq : d ^ 2 = 0 := by
      have hDiv : d ^ 2 / (4 * b) = 0 := by linarith only [hE, he]
      exact (div_eq_zero_iff.mp hDiv).resolve_right (by positivity)
    have hD := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hSq
    exact ⟨hE, sub_eq_zero.mp hD⟩
  obtain ⟨hyE, hyM⟩ := hqEq y hyZero
  have hIso := (hqEq 0 hzero).1
  rw [hq0] at hIso
  refine ⟨b, y, hb, hy, ?_, hq, hyM, hIso, hyE, hAll, hOblate⟩
  rw [← hq0]
  exact maierSaupe_signed_gibbs_admissible 0

def IsMaierSaupeProlateDensity (f : ℝ → ℝ) : Prop :=
  IsMaierSaupeUniaxialDensity f ∧ 0 ≤ maierSaupeDensityMoment f

theorem maierSaupe_prolate_density_coexistence :
    ∃ b y : ℝ, 1 / 10 < b ∧ 0 < y ∧
      IsMaierSaupeProlateDensity (fun _ => 1) ∧ IsMaierSaupeProlateDensity (maierSaupeGibbsDensity y) ∧
      0 < maierSaupeDensityMoment (maierSaupeGibbsDensity y) ∧
      maierSaupeDensityEnergy b (fun _ => 1) = 0 ∧
      maierSaupeDensityEnergy b (maierSaupeGibbsDensity y) = 0 ∧
      ∀ f, IsMaierSaupeProlateDensity f → 0 ≤ maierSaupeDensityEnergy b f := by
  obtain ⟨b, y, hb, hy, hi, hg, hm, ei, eg, hmin, hneg⟩ :=
    maierSaupe_signed_density_coexistence
  have hb0 : 0 < b := by linarith
  have hp : 0 < maierSaupeDensityMoment (maierSaupeGibbsDensity y) := by
    rw [hm]
    positivity
  have hzero : 0 ≤ maierSaupeDensityMoment (fun _ => 1) :=
    le_of_not_gt fun hn => (hneg _ hi hn).ne' ei
  exact ⟨b, y, hb, hy, ⟨hi, hzero⟩, ⟨hg, hp.le⟩, hp, ei, eg, fun f hf => hmin f hf.1⟩

end Coelestis.SoftMatter
