import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Bloch-wall square completion (MR-23)

For a one-dimensional exchange–anisotropy wall write the coefficients as
A=α² and K=κ² with positive roots. On a finite interval the energy is
a nonnegative square plus the endpoint contribution. The bound is attained
if the supplied profile obeys the first-order wall equation. For endpoint
cosines 1 and −1 the boundary contribution is 4ακ. For the explicit arctangent profile, the symmetric energy limit attains this
bound. The width convention is π divided by the slope at the wall centre.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-- Finite-interval exchange–anisotropy bound in terms of endpoint magnetization. -/
theorem blochWall_interval_lower_bound (θ θ' : ℝ → ℝ) (α κ a b : ℝ)
    (hab : a ≤ b) (hDerivative : ∀ x, HasDerivAt θ (θ' x) x)
    (hContinuous : Continuous θ') :
    2 * α * κ * (Real.cos (θ a) - Real.cos (θ b)) ≤
      ∫ x in a..b, α ^ 2 * θ' x ^ 2 + κ ^ 2 * Real.sin (θ x) ^ 2 := by
  have hc : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hDerivative x).continuousAt
  have hSin : Continuous (fun x => Real.sin (θ x)) := Real.continuous_sin.comp hc
  have hIntegrable : IntervalIntegrable (fun x => Real.sin (θ x) * θ' x)
      MeasureTheory.volume a b := (hSin.mul hContinuous).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => -Real.cos (θ x)) (f' := fun x => Real.sin (θ x) * θ' x)
    (fun x _ => by simpa only [neg_mul, neg_neg] using ((hDerivative x).cos.fun_neg)) hIntegrable
  have hLeft : IntervalIntegrable (fun x => (2 * α * κ) * (Real.sin (θ x) * θ' x))
      MeasureTheory.volume a b := hIntegrable.const_mul _
  have hRight : IntervalIntegrable (fun x => α ^ 2 * θ' x ^ 2 +
      κ ^ 2 * Real.sin (θ x) ^ 2) MeasureTheory.volume a b :=
    (((hContinuous.pow 2).const_mul _).add ((hSin.pow 2).const_mul _)).intervalIntegrable _ _
  calc
    _ = ∫ x in a..b, (2 * α * κ) * (Real.sin (θ x) * θ' x) := by
      rw [intervalIntegral.integral_const_mul, hFTC]
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on hab hLeft hRight fun x _ => by
      nlinarith [sq_nonneg (α * θ' x - κ * Real.sin (θ x))]

open Filter Topology

/-- Every C¹ wall connecting 0 to π with convergent symmetric energy costs at least 4ακ. -/
theorem blochWall_lower_bound (θ v : ℝ → ℝ) (α κ E : ℝ)
    (hd : ∀ x, HasDerivAt θ (v x) x) (hc : Continuous v)
    (hl : Tendsto θ atBot (𝓝 0)) (hr : Tendsto θ atTop (𝓝 Real.pi))
    (he : Tendsto (fun R : ℝ => ∫ x in -R..R,
      α ^ 2 * v x ^ 2 + κ ^ 2 * Real.sin (θ x) ^ 2) atTop (𝓝 E)) :
    4 * α * κ ≤ E := by
  have h := (((Real.continuous_cos.tendsto 0).comp (hl.comp tendsto_neg_atTop_atBot)).sub
    ((Real.continuous_cos.tendsto Real.pi).comp hr)).const_mul (2 * α * κ)
  have heq : 2 * α * κ * (Real.cos 0 - Real.cos Real.pi) = 4 * α * κ := by
    rw [Real.cos_zero, Real.cos_pi]; ring
  rw [heq] at h
  refine le_of_tendsto_of_tendsto h he ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact blochWall_interval_lower_bound θ v α κ (-R) R (by linarith) hd hc

/-- The explicit wall attains the bound. Width is π divided by the central slope. -/
theorem blochWall_minimizer (α κ : ℝ) (ha : 0 < α) (hk : 0 < κ) :
    let θ := fun x : ℝ => 2 * Real.arctan (Real.exp (κ / α * x))
    Tendsto θ atBot (𝓝 0) ∧ Tendsto θ atTop (𝓝 Real.pi) ∧
    (∀ x, HasDerivAt θ (κ / α * Real.sin (θ x)) x) ∧ Continuous (deriv θ) ∧
    Real.pi / deriv θ 0 = Real.pi * (α / κ) ∧
    Tendsto (fun R : ℝ => ∫ x in -R..R,
      α ^ 2 * deriv θ x ^ 2 + κ ^ 2 * Real.sin (θ x) ^ 2) atTop (𝓝 (4 * α * κ)) := by
  intro θ
  have hk' := div_pos hk ha
  have hl : Tendsto θ atBot (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hk')
    simpa [θ, Function.comp_def] using
      ((Real.continuous_arctan.tendsto 0).comp h).const_mul (2 : ℝ)
  have hr : Tendsto θ atTop (𝓝 Real.pi) := by
    have h := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hk')
    simpa [θ, Function.comp_def, show 2 * (Real.pi / 2) = Real.pi by ring] using
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp h).const_mul (2 : ℝ)
  have hd (x : ℝ) : HasDerivAt θ (κ / α * Real.sin (θ x)) x := by
    apply (((hasDerivAt_const_mul (κ / α) (x := x)).exp.arctan).const_mul 2).congr_deriv
    unfold θ
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    generalize Real.exp (κ / α * x) = y
    have hp : 0 < 1 + y ^ 2 := by positivity
    field_simp
    rw [Real.sq_sqrt hp.le]
  have hd' : deriv θ = fun x => κ / α * Real.sin (θ x) := funext fun x => (hd x).deriv
  have hc : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hv : Continuous (deriv θ) := by rw [hd']; exact continuous_const.mul (Real.continuous_sin.comp hc)
  refine ⟨hl, hr, hd, hv, ?_, ?_⟩
  · rw [(hd 0).deriv]
    have hz : θ 0 = Real.pi / 2 := by simp [θ, Real.arctan_one]; ring
    rw [hz, Real.sin_pi_div_two, mul_one, div_div_eq_mul_div, mul_div_assoc]
  have h := (((Real.continuous_cos.tendsto 0).comp (hl.comp tendsto_neg_atTop_atBot)).sub
    ((Real.continuous_cos.tendsto Real.pi).comp hr)).const_mul (2 * α * κ)
  rw [show 2 * α * κ * (Real.cos 0 - Real.cos Real.pi) = 4 * α * κ by
    rw [Real.cos_zero, Real.cos_pi]; ring] at h
  apply h.congr
  intro R
  change 2 * α * κ * (Real.cos (θ (-R)) - Real.cos (θ R)) = _
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => -Real.cos (θ x)) (f' := fun x => Real.sin (θ x) * deriv θ x)
    (a := -R) (b := R)
    (fun x _ => by rw [(hd x).deriv]; simpa only [neg_mul, neg_neg] using (hd x).cos.fun_neg)
    (((Real.continuous_sin.comp hc).mul hv).intervalIntegrable _ _)
  rw [show Real.cos (θ (-R)) - Real.cos (θ R) = -Real.cos (θ R) - -Real.cos (θ (-R)) by ring,
    ← hft, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp
  rw [(hd x).deriv]
  field_simp
  ring

end Coelestis.MaterialsResponse
