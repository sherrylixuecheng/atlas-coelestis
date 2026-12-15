import Coelestis.DefectsDiffusion.DiffusionSolutions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# CE-13 · Classical one-phase Stefan problem on a half-line

The active phase occupies `0 < x < s(t)` for `t > 0` and has constant thermal
diffusivity `α > 0`. The other phase is at the transition temperature and carries
no heat flux. The normalized temperature difference `u` is one at the fixed wall
and zero at the front. The Stefan number `St > 0` is the ratio of sensible to latent
heat, so the interfacial energy balance is `s' = -α St ∂ₓu`.

The primitive `G(z) = ∫₀ᶻ exp(-y²) dy` is `(√π/2) erf(z)`. The normalization cancels
from the temperature ratio and converts the usual transcendental equation to
`λ exp(λ²) G(λ) = St/2`. Monotonicity and the intermediate value theorem give a
unique positive parameter. Differentiation verifies the heat equation and the
energy balance for the explicit front and profile.

See [Font, §2.2](https://upcommons.upc.edu/server/api/core/bitstreams/30970d48-f98c-4241-9c04-4b8cfe0c4c0c/content#page=4)
for the same one-phase solution in solidification variables with inverse Stefan
number. The heat equation and energy balance are taken as the model. The results
cover the explicit solution and uniqueness of its positive parameter. General
free-boundary uniqueness, two-phase conduction, variable properties and weak
formulations are outside this scope.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open MeasureTheory Set

/-- Gaussian primitive underlying the error-function profile. -/
noncomputable def stefanGaussian (z : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..z, Real.exp (-(y ^ 2))

/-- Neumann similarity front. -/
noncomputable def stefanFront (α lam t : ℝ) : ℝ :=
  2 * lam * Real.sqrt (α * t)

/-- Normalized temperature difference, analytically extended in space for differentiation. -/
noncomputable def stefanTemperature (α lam t x : ℝ) : ℝ :=
  1 - stefanGaussian (x / (2 * Real.sqrt (α * t))) / stefanGaussian lam

private theorem stefanGaussian_hasDerivAt (z : ℝ) :
    HasDerivAt stefanGaussian (Real.exp (-(z ^ 2))) z := by
  have hc : Continuous (fun y : ℝ => Real.exp (-(y ^ 2))) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem stefanGaussian_strictMono : StrictMono stefanGaussian := by
  apply strictMono_of_deriv_pos
  intro z
  rw [(stefanGaussian_hasDerivAt z).deriv]
  exact Real.exp_pos _

private theorem stefanGaussian_zero : stefanGaussian 0 = 0 := by
  simp [stefanGaussian]

private theorem stefanGaussian_pos {z : ℝ} (hz : 0 < z) : 0 < stefanGaussian z := by
  simpa only [stefanGaussian_zero] using stefanGaussian_strictMono hz

private theorem stefanScale_hasDerivAt {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    HasDerivAt (fun τ => 2 * Real.sqrt (α * τ))
      (α / Real.sqrt (α * t)) t := by
  have hs := ((hasDerivAt_const_mul α).sqrt (mul_pos hα ht).ne').const_mul 2
  convert hs using 1
  have hsqrt := Real.sqrt_pos.2 (mul_pos hα ht)
  field_simp

private theorem stefanTemperature_x_hasDerivAt (α lam t x : ℝ) :
    HasDerivAt (stefanTemperature α lam t)
      (-(Real.exp (-((x / (2 * Real.sqrt (α * t))) ^ 2)) /
        (2 * Real.sqrt (α * t)) / stefanGaussian lam)) x := by
  let r := 2 * Real.sqrt (α * t)
  have hη : HasDerivAt (fun y => y / r) (1 / r) x := (hasDerivAt_id x).div_const r
  have hG := ((stefanGaussian_hasDerivAt (x / r)).comp x hη)
  have hU := (hG.div_const (stefanGaussian lam)).const_sub 1
  change HasDerivAt (stefanTemperature α lam t) _ x at hU
  rw [mul_one_div] at hU
  exact hU

/-- The similarity parameter equation has exactly one positive root. -/
theorem stefan_parameter_existsUnique {St : ℝ} (hSt : 0 < St) :
    ∃! lam : ℝ, 0 < lam ∧ lam * Real.exp (lam ^ 2) * stefanGaussian lam = St / 2 := by
  let F (z : ℝ) := z * Real.exp (z ^ 2) * stefanGaussian z
  have hG : Continuous stefanGaussian :=
    continuous_iff_continuousAt.mpr fun z => (stefanGaussian_hasDerivAt z).continuousAt
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hM : StrictMonoOn F (Ici 0) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := ha
    have hb0 := ha0.trans_lt hab
    have hg := stefanGaussian_pos hb0
    have he : Real.exp (a ^ 2) ≤ Real.exp (b ^ 2) :=
      Real.exp_le_exp.mpr (pow_le_pow_left₀ ha0 hab.le 2)
    have hmono := stefanGaussian_strictMono hab
    have hAe : 0 ≤ a * Real.exp (a ^ 2) := mul_nonneg ha0 (Real.exp_pos _).le
    have hBe : a * Real.exp (a ^ 2) < b * Real.exp (b ^ 2) := calc
      a * Real.exp (a ^ 2) ≤ a * Real.exp (b ^ 2) := mul_le_mul_of_nonneg_left he ha0
      _ < b * Real.exp (b ^ 2) := mul_lt_mul_of_pos_right hab (Real.exp_pos _)
    exact (mul_le_mul_of_nonneg_left hmono.le hAe).trans_lt
      (mul_lt_mul_of_pos_right hBe hg)
  have hF0 : F 0 = 0 := by simp [F]
  have hg := stefanGaussian_pos (by norm_num : (0 : ℝ) < 1)
  let B := 1 + (St / 2) / stefanGaussian 1
  have hB : 1 ≤ B := le_add_of_nonneg_right (div_nonneg (by positivity) hg.le)
  have hBG : St / 2 ≤ B * stefanGaussian 1 := by
    dsimp [B]
    rw [add_mul, div_mul_cancel₀ _ hg.ne']
    linarith
  have hFB : St / 2 ≤ F B := calc
    St / 2 ≤ B * stefanGaussian 1 := hBG
    _ ≤ (B * Real.exp (B ^ 2)) * stefanGaussian B := by
      have hExp : 1 ≤ Real.exp (B ^ 2) := by
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (sq_nonneg B)
      apply mul_le_mul
      · simpa using mul_le_mul_of_nonneg_left hExp (by linarith : 0 ≤ B)
      · exact stefanGaussian_strictMono.monotone hB
      · exact hg.le
      · exact mul_nonneg (by linarith) (Real.exp_pos _).le
  obtain ⟨lam, hlam, hEq⟩ := intermediate_value_Icc (by linarith : 0 ≤ B) hF.continuousOn
    (show St / 2 ∈ Icc (F 0) (F B) from ⟨by rw [hF0]; positivity, hFB⟩)
  have hlampos : 0 < lam := by
    apply lt_of_le_of_ne hlam.1
    intro hz
    rw [← hz, hF0] at hEq
    linarith
  exact ⟨lam, ⟨hlampos, hEq⟩, fun μ hμ => hM.injOn hμ.1.le hlampos.le (hμ.2.trans hEq.symm)⟩

/-- The front starts at zero, then advances into the half-line, and the temperature
attains the fixed wall and interface values. -/
theorem stefan_boundary {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    stefanFront α lam 0 = 0 ∧ ∀ t : ℝ, 0 < t →
      0 < stefanFront α lam t ∧ stefanTemperature α lam t 0 = 1 ∧
        stefanTemperature α lam t (stefanFront α lam t) = 0 := by
  refine ⟨by simp [stefanFront], fun t ht => ?_⟩
  have hs := Real.sqrt_pos.2 (mul_pos hα ht)
  have hs' : (2 : ℝ) * Real.sqrt (α * t) ≠ 0 := by positivity
  have hη : stefanFront α lam t / (2 * Real.sqrt (α * t)) = lam := by
    unfold stefanFront
    apply (div_eq_iff hs').2
    ring
  refine ⟨by unfold stefanFront; positivity,
    by simp [stefanTemperature, stefanGaussian_zero], ?_⟩
  rw [stefanTemperature, hη, div_self (stefanGaussian_pos hlam).ne', sub_self]

/-- The extended temperature profile satisfies the heat equation for positive times,
hence in particular on the open liquid or solid layer. -/
theorem stefan_heat_equation {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (lam x : ℝ) :
    deriv (fun τ => stefanTemperature α lam τ x) t =
      α * deriv (deriv (stefanTemperature α lam t)) x := by
  let c := (Coelestis.DefectsDiffusion.erf lam)⁻¹
  have hProfile (τ : ℝ) : stefanTemperature α lam τ =
      Coelestis.DefectsDiffusion.diffusionCoupleProfile (1 + c) (1 - c) α τ := by
    funext y
    have hn : 2 / Real.sqrt Real.pi ≠ 0 := by positivity
    have hRatio (z : ℝ) : Coelestis.DefectsDiffusion.erf z /
        Coelestis.DefectsDiffusion.erf lam = stefanGaussian z / stefanGaussian lam := by
      change ((2 / Real.sqrt Real.pi) * stefanGaussian z) /
        ((2 / Real.sqrt Real.pi) * stefanGaussian lam) = _
      exact mul_div_mul_left _ _ hn
    unfold Coelestis.DefectsDiffusion.diffusionCoupleProfile stefanTemperature
    rw [← hRatio]
    dsimp only [c]
    ring
  have hTime : (fun τ => stefanTemperature α lam τ x) =
      (fun τ => Coelestis.DefectsDiffusion.diffusionCoupleProfile (1 + c) (1 - c) α τ x) :=
    funext fun τ => congrFun (hProfile τ) x
  rw [hTime, hProfile t]
  exact (Coelestis.DefectsDiffusion.diffusionCouple_diffusion_equation hα ht x).2.deriv

/-- For a positive similarity parameter the one-phase energy balance is equivalent
to the scalar parameter equation. The spatial derivative of the smooth extension
at the front equals the derivative approached from the active phase. -/
theorem stefan_interface_balance_iff {α lam St t : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (ht : 0 < t) :
    deriv (stefanFront α lam) t =
      -α * St * deriv (stefanTemperature α lam t) (stefanFront α lam t) ↔
      lam * Real.exp (lam ^ 2) * stefanGaussian lam = St / 2 := by
  let q := Real.sqrt (α * t)
  have hq : 0 < q := Real.sqrt_pos.2 (mul_pos hα ht)
  have hg := stefanGaussian_pos hlam
  have hη : stefanFront α lam t / (2 * q) = lam := by
    apply (div_eq_iff (by positivity : 2 * q ≠ 0)).2
    change 2 * lam * q = lam * (2 * q)
    ring
  have hf := ((stefanScale_hasDerivAt hα ht).const_mul lam).deriv
  have hfront : deriv (stefanFront α lam) t = lam * (α / q) := by
    change deriv (fun z => 2 * lam * Real.sqrt (α * z)) t = _
    simpa only [mul_left_comm lam (2 : ℝ), ← mul_assoc] using hf
  have hTemp := (stefanTemperature_x_hasDerivAt α lam t (stefanFront α lam t)).deriv
  change deriv (stefanTemperature α lam t) (stefanFront α lam t) =
    -(Real.exp (-((stefanFront α lam t / (2 * q)) ^ 2)) / (2 * q) /
      stefanGaussian lam) at hTemp
  rw [hfront, hTemp, hη, Real.exp_neg]
  have hfactor : (lam * (α / q) =
      -α * St * -((Real.exp (lam ^ 2))⁻¹ / (2 * q) / stefanGaussian lam)) ↔
      α * (2 * (lam * Real.exp (lam ^ 2) * stefanGaussian lam)) = α * St := by
    rw [← mul_left_inj' (show 2 * q * stefanGaussian lam * Real.exp (lam ^ 2) ≠ 0 by positivity)]
    field_simp
  rw [hfactor, mul_left_cancel_iff_of_pos hα]
  constructor <;> intro h <;> linarith

end Coelestis.ChemicalEngineering
