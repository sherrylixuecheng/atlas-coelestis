import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# EC-17 · Randles–Ševčík scaling in the planar diffusion half-integral model

For reversible reduction at a planar electrode, consider semi-infinite linear diffusion
with equal diffusivities of the oxidized and reduced species, initially only oxidized
species in the bulk, and an ideal linear cathodic sweep from the remote past. The
Nernstian reduced surface fraction is `1 / (1 + exp(-u))`, with `u = u₀ + b t`
and `b = nF v / RT > 0`. The model uses the half-integral of its time derivative
with the kernel `1 / √(π s)` and the prefactor `nF A c √D`. Cathodic current
is positive in this convention.

The normalized half-integral is finite and positive: at each potential its kernel
is bounded by a multiple of `exp(-s) / √s` on positive lags. Substituting the
dimensionless lag `b s` in the dimensional integral extracts the factor `√b`.
The map `t ↦ u₀ + b t` is onto, so any attained normalized maximum yields the
dimensional peak with prefactor `nF A c √(nF D v / RT)`.

The PDE-to-half-integral reduction is the model input. The existence and numerical
value of the normalized peak, finite-start sweeps, and kinetic limitations are
outside the results here.
-/

open Set MeasureTheory

namespace Coelestis.Electrochemistry

set_option autoImplicit false
noncomputable section

/-- Derivative of the equal-diffusivity Nernstian reduced surface fraction
`1 / (1 + exp(-u))`, where `u` increases during reduction. -/
def reversibleSweepSlope (u : ℝ) : ℝ :=
  Real.exp (-u) / (1 + Real.exp (-u)) ^ 2

/-- Normalized cathodic response in the ideal sweep from the remote past. -/
def reversibleSweepResponse (u : ℝ) : ℝ :=
  (∫ s in Ioi (0 : ℝ), reversibleSweepSlope (u - s) / Real.sqrt s) / Real.sqrt Real.pi

/-- The normalized response is the positive integral of an integrable kernel. -/
theorem reversible_sweep_response_pos (u : ℝ) : 0 < reversibleSweepResponse u := by
  let f (s : ℝ) := reversibleSweepSlope (u - s) / Real.sqrt s
  have fPos : ∀ s ∈ Ioi (0 : ℝ), 0 < f s := by
    intro s hs
    have hs' : 0 < s := hs
    dsimp [f, reversibleSweepSlope]
    positivity
  have hBound : IntegrableOn (fun s : ℝ => Real.exp u * (s ^ (-(1/2) : ℝ) * Real.exp (-s)))
      (Ioi 0) := by
    have hBase := integrableOn_rpow_mul_exp_neg_rpow (s := -(1/2 : ℝ)) (p := 1)
      (by norm_num) (by norm_num) |>.const_mul (Real.exp u)
    simpa [IntegrableOn] using hBase
  have hf : IntegrableOn f (Ioi 0) := by
    have hm : Measurable f := by
      unfold f reversibleSweepSlope
      fun_prop
    refine hBound.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
      with s hs
    have hs' : 0 < s := hs
    rw [Real.norm_eq_abs, abs_of_pos (fPos s hs)]
    dsimp [f, reversibleSweepSlope]
    rw [Real.rpow_neg hs'.le, ← Real.sqrt_eq_rpow]
    rw [show Real.exp u * ((Real.sqrt s)⁻¹ * Real.exp (-s)) =
      (Real.exp u * Real.exp (-s)) / Real.sqrt s by ring, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [show Real.exp (u + -s) = (Real.exp (-(u - s)))⁻¹ by
      rw [← Real.exp_neg, show u + -s = -(-(u - s)) by ring]]
    apply (div_le_iff₀ (by positivity)).2
    have he := Real.exp_pos (-(u - s))
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ he).2
    nlinarith [sq_nonneg (Real.exp (-(u - s)))]
  apply div_pos _ (Real.sqrt_pos.2 Real.pi_pos)
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hf).2
  · have heq : Function.support f ∩ Ioi (0 : ℝ) = Ioi 0 := by
      exact inter_eq_right.mpr fun s hs => ne_of_gt (fPos s hs)
    rw [heq, Real.volume_Ioi]
    simp
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
      with s hs using (fPos s hs).le

/-- Positive-sign cathodic current from the planar diffusion half-integral model.
The charge per mole is `nF`, the thermal energy per mole is `RT`, and
`u₀` is the dimensionless reducing potential at the time origin. -/
def reversibleSweepCurrent (nF A c D RT v u₀ t : ℝ) : ℝ :=
  nF * A * c * Real.sqrt D *
    ((∫ s in Ioi (0 : ℝ),
      ((nF * v / RT) * reversibleSweepSlope (u₀ + (nF * v / RT) * (t - s))) /
        Real.sqrt s) / Real.sqrt Real.pi)

/-- Change of variables from time lag to dimensionless potential lag. -/
theorem reversible_sweep_current_scaling {nF A c D RT v u₀ t : ℝ}
    (hD : 0 ≤ D) (hRate : 0 < nF * v / RT) :
    reversibleSweepCurrent nF A c D RT v u₀ t =
      nF * A * c * Real.sqrt (nF * D * v / RT) *
        reversibleSweepResponse (u₀ + (nF * v / RT) * t) := by
  let b := nF * v / RT
  change 0 < b at hRate
  let g (s : ℝ) := reversibleSweepSlope (u₀ + b * t - s) / Real.sqrt s
  have hInt :
      (∫ s in Ioi (0 : ℝ),
        (b * reversibleSweepSlope (u₀ + b * (t - s))) / Real.sqrt s) =
      Real.sqrt b * ∫ s in Ioi (0 : ℝ), g s := by
    calc
      _ = ∫ s in Ioi (0 : ℝ), (b * Real.sqrt b) * g (b * s) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        have hp : 0 < s := hs
        dsimp [g]
        rw [Real.sqrt_mul hRate.le, show u₀ + b * (t - s) = u₀ + b * t - b * s by ring]
        field_simp [ne_of_gt (Real.sqrt_pos.2 hRate), ne_of_gt (Real.sqrt_pos.2 hp)]
      _ = _ := by
        rw [integral_const_mul, integral_comp_mul_left_Ioi g 0 hRate]
        simp [smul_eq_mul, hRate.ne', mul_assoc, mul_left_comm]
  have hProduct : nF * D * v / RT = D * b := by dsimp [b]; ring
  unfold reversibleSweepCurrent reversibleSweepResponse
  rw [hInt, hProduct, Real.sqrt_mul hD]
  ring

/-- Any attained dimensionless peak gives a dimensional peak at the corresponding
time, with the exact Randles–Ševčík prefactor. -/
theorem reversible_sweep_peak {nF A c D RT v u₀ uPeak : ℝ}
    (hD : 0 ≤ D) (hRate : 0 < nF * v / RT) (hAmplitude : 0 ≤ nF * A * c)
    (hPeak : ∀ u, reversibleSweepResponse u ≤ reversibleSweepResponse uPeak) :
    IsGreatest (Set.range (reversibleSweepCurrent nF A c D RT v u₀))
      (nF * A * c * Real.sqrt (nF * D * v / RT) * reversibleSweepResponse uPeak) := by
  constructor
  · refine ⟨(uPeak - u₀) / (nF * v / RT), ?_⟩
    rw [reversible_sweep_current_scaling hD hRate,
      mul_div_cancel₀ _ hRate.ne', add_sub_cancel]
  · rintro _ ⟨t, rfl⟩
    rw [reversible_sweep_current_scaling hD hRate]
    exact mul_le_mul_of_nonneg_left (hPeak _) (mul_nonneg hAmplitude (Real.sqrt_nonneg _))

end
end Coelestis.Electrochemistry
