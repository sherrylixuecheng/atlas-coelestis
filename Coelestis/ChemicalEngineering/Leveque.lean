import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CE-14 · Lévêque similarity solution for the thermal entrance layer

In the constant-property model with linear near-wall velocity, keep only wall-normal
diffusion. Scale the coordinates so the dimensionless equation is
`3 y ∂ₓ T = ∂ᵧ² T`, with downstream distance `x > 0` and wall distance `y ≥ 0`.
The normalized temperature equals zero at the wall and tends to one away from it.

The variable `η = y x^(-1/3)` reduces the equation to `F'' + η² F' = 0`.
Integrating `exp(-η³/3)` and dividing by its integral over the positive half-line
gives the normalized profile. Its wall slope is proportional to `x^(-1/3)`.
The reduced equation is taken as the model; the error of the near-wall
approximation and the spectral solution of the full circular tube remain open here.
See the [similarity derivation of Belhocine and Wan Omar](https://doi.org/10.14483/23448350.12506).
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open Filter MeasureTheory Set
open scoped Topology

/-- The integrating factor for the derivative of the similarity profile. -/
noncomputable def levequeWeight (η : ℝ) : ℝ := Real.exp (-(1 / 3 : ℝ) * η ^ 3)

/-- The normalization of the similarity profile. -/
noncomputable def levequeNorm : ℝ := ∫ η in Ioi (0 : ℝ), levequeWeight η

/-- Dimensionless temperature, zero at the wall and one in the incoming fluid. -/
noncomputable def levequeTemperature (x y : ℝ) : ℝ :=
  (∫ η in (0 : ℝ)..(y * x ^ (-(1 / 3) : ℝ)), levequeWeight η) / levequeNorm

private theorem levequeWeight_integrable : IntegrableOn levequeWeight (Ioi (0 : ℝ)) := by
  unfold levequeWeight
  have hPower (η : ℝ) : η ^ (3 : ℝ) = η ^ (3 : ℕ) := Real.rpow_natCast η 3
  simpa only [Real.rpow_zero, one_mul, hPower] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 3) (b := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num))

private theorem levequeNorm_pos : 0 < levequeNorm := by
  have hNonneg : ∀ᵐ η ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ levequeWeight η :=
    Eventually.of_forall fun η => (show 0 < levequeWeight η from Real.exp_pos _).le
  have hSupport : Function.support levequeWeight = univ := by
    ext η
    simp [Function.mem_support, levequeWeight, Real.exp_ne_zero]
  have hVolume : 0 < volume (Function.support levequeWeight ∩ Ioi (0 : ℝ)) := by
    simp [hSupport, Real.volume_Ioi]
  exact (setIntegral_pos_iff_support_of_nonneg_ae hNonneg levequeWeight_integrable).2 hVolume

private theorem levequeWeight_hasDerivAt (η : ℝ) :
    HasDerivAt levequeWeight (levequeWeight η * (-(η ^ 2))) η := by
  have hWeight := (((hasDerivAt_id η).pow 3).const_mul (-(1 / 3 : ℝ))).exp
  simp only [Pi.pow_apply, id_eq] at hWeight
  change HasDerivAt (fun z : ℝ => Real.exp (-(1 / 3 : ℝ) * z ^ 3)) _ η
  convert hWeight using 1
  change Real.exp (-(1 / 3 : ℝ) * η ^ 3) * _ = _
  norm_num
  ring

private theorem levequeIntegral_hasDerivAt (η : ℝ) :
    HasDerivAt (fun z => ∫ s in (0 : ℝ)..z, levequeWeight s) (levequeWeight η) η := by
  have hc : Continuous levequeWeight := continuous_iff_continuousAt.mpr
    fun z => (levequeWeight_hasDerivAt z).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem levequeTemperature_normal_hasDerivAt (x y : ℝ) :
    HasDerivAt (levequeTemperature x)
      (levequeWeight (y * x ^ (-(1 / 3) : ℝ)) * x ^ (-(1 / 3) : ℝ) / levequeNorm) y := by
  unfold levequeTemperature
  simpa only [Function.comp_apply, id_eq, one_mul] using
    ((levequeIntegral_hasDerivAt _).comp y
      ((hasDerivAt_id y).mul_const (x ^ (-(1 / 3) : ℝ)))).div_const levequeNorm

private theorem levequeIntegral_tendsto_normalized : Tendsto (fun η => (∫ s in (0 : ℝ)..η, levequeWeight s) / levequeNorm)
      atTop (𝓝 1) := by
  have hLimit := (intervalIntegral_tendsto_integral_Ioi 0 levequeWeight_integrable
    tendsto_id).div_const levequeNorm
  change Tendsto _ _ (𝓝 (levequeNorm / levequeNorm)) at hLimit
  rwa [div_self levequeNorm_pos.ne'] at hLimit

/-- The normalized profile satisfies both boundary values and the reduced PDE.
Its positive wall slope gives the inverse cubic-root transfer scaling. -/
theorem leveque_solution {x : ℝ} (hx : 0 < x) :
    levequeTemperature x 0 = 0 ∧
    Tendsto (levequeTemperature x) atTop (𝓝 1) ∧
    (∀ y : ℝ, 3 * y * deriv (fun z => levequeTemperature z y) x =
      deriv (deriv (levequeTemperature x)) y) ∧
    deriv (levequeTemperature x) 0 = x ^ (-(1 / 3) : ℝ) / levequeNorm ∧
    0 < levequeNorm := by
  let p : ℝ := -(1 / 3)
  have hScale : 0 < x ^ p := Real.rpow_pos_of_pos hx _
  refine ⟨by simp [levequeTemperature], levequeIntegral_tendsto_normalized.comp (Filter.Tendsto.atTop_mul_const hScale tendsto_id),
    ?_, ?_, levequeNorm_pos⟩
  · intro y
    have hScale' : HasDerivAt (fun z : ℝ => z ^ p) (p * (x ^ p / x)) x := by
      rw [← Real.rpow_sub_one hx.ne']
      exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hAxial := ((levequeIntegral_hasDerivAt _).comp x (hScale'.const_mul y)).div_const
      levequeNorm
    have hNormal : deriv (levequeTemperature x) =
        fun z => levequeWeight (z * x ^ p) * x ^ p / levequeNorm :=
      funext fun z => (levequeTemperature_normal_hasDerivAt x z).deriv
    have hNormal' := (((levequeWeight_hasDerivAt (y * x ^ p)).comp y
      ((hasDerivAt_id y).mul_const (x ^ p))).mul_const (x ^ p)).div_const levequeNorm
    rw [hNormal]
    simp only [Function.comp_apply, id_eq, one_mul] at hNormal'
    rw [hNormal'.deriv]
    change 3 * y * deriv (fun z => levequeTemperature z y) x = _
    rw [show deriv (fun z => levequeTemperature z y) x =
      levequeWeight (y * x ^ p) * (y * (p * (x ^ p / x))) / levequeNorm from
        by unfold levequeTemperature; simpa only [Function.comp_apply] using hAxial.deriv]
    have hCube : (x ^ p) ^ 3 = x⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      convert Real.rpow_neg_one x using 2; norm_num [p]
    have hFourth : (x ^ p) ^ 4 = x ^ p * x⁻¹ := by
      rw [pow_succ, hCube, mul_comm]
    change 3 * y * (levequeWeight (y * x ^ p) * (y * (p * (x ^ p / x))) / levequeNorm) =
      (levequeWeight (y * x ^ p) * (-((y * x ^ p) ^ 2)) * x ^ p) * x ^ p / levequeNorm
    calc
      _ = -(levequeWeight (y * x ^ p) * y ^ 2 * (x ^ p * x⁻¹)) / levequeNorm := by
        dsimp [p]
        ring
      _ = _ := by rw [← hFourth]; ring
  · rw [(levequeTemperature_normal_hasDerivAt x 0).deriv]
    simp [levequeWeight]

/-- Away from the wall, the profile approaches the incoming temperature
as the downstream distance goes to zero from the right. -/
theorem leveque_inlet {y : ℝ} (hy : 0 < y) :
    Tendsto (fun x => levequeTemperature x y) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  exact levequeIntegral_tendsto_normalized.comp (Filter.Tendsto.const_mul_atTop hy
    (tendsto_rpow_neg_nhdsGT_zero (show (-(1 / 3) : ℝ) < 0 by norm_num)))

end Coelestis.ChemicalEngineering
