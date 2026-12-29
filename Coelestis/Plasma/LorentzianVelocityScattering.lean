import Coelestis.Plasma.LorentzianKineticReconstruction
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Velocity-profile scattering for a reconstructed linear Lorentzian mode (PL-104)

For a positive Lorentzian equilibrium width and a continuous density
history integrable over forward time, the Duhamel-reconstructed Fourier
mode converges in the free-streaming frame in velocity L¹. Extending the
Duhamel integral to infinity defines the limit. The velocity integral of
the absolute error is bounded by the forward density tail times the
velocity L¹ norm of the fixed forcing coefficient. A self-consistent
density can be used whenever it meets the stated time integrability.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.Plasma

/-- The forward scattering profile obtained by integrating the density
forcing in the free-streaming frame. -/
noncomputable def lorentzianScatteringProfile
    (f₀ ρ : ℝ → ℂ) (w k ω v : ℝ) : ℂ :=
  f₀ v + (∫ s in Ioi (0 : ℝ), Complex.exp (Complex.I * k * s * v) * ρ s) *
    ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * lorentzianEquilibriumDerivative w v)

private theorem phase_norm (k s v : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (s : ℂ) * (v : ℂ))‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem oscillatory_integrable (ρ : ℝ → ℂ) (hρ : Continuous ρ) (k v r : ℝ)
    (hDensity : IntegrableOn ρ (Ioi r)) :
    IntegrableOn (fun s : ℝ => Complex.exp (Complex.I * k * s * v) * ρ s) (Ioi r) := by
  have hc : Continuous (fun s : ℝ => Complex.exp (Complex.I * k * s * v) * ρ s) := by fun_prop
  exact (show Integrable ρ (volume.restrict (Ioi r)) from hDensity).mono
    hc.aestronglyMeasurable (Eventually.of_forall fun s => by
    simp [phase_norm])

/-- In the free-streaming frame the difference from the limit is exactly
the negative unaccumulated Duhamel forcing. -/
theorem lorentzian_rotated_mode_tail (f₀ ρ : ℝ → ℂ) (w k ω : ℝ)
    (hρ : Continuous ρ) (hDensity : IntegrableOn ρ (Ioi 0))
    (t v : ℝ) (ht : 0 ≤ t) :
    Complex.exp (Complex.I * k * t * v) * lorentzianKineticMode f₀ ρ w k ω t v -
      lorentzianScatteringProfile f₀ ρ w k ω v =
        -(∫ s in Ioi t, Complex.exp (Complex.I * k * s * v) * ρ s) *
          ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * lorentzianEquilibriumDerivative w v) := by
  let W := fun s : ℝ => Complex.exp (Complex.I * k * s * v)
  let U := fun s : ℝ => W s * ρ s
  let G := (-(ω : ℂ) ^ 2 / (Complex.I * k)) * lorentzianEquilibriumDerivative w v
  have hPhase (s : ℝ) : W t * Complex.exp (-(Complex.I * k * ((t - s : ℝ) : ℂ)) * (v : ℂ)) =
      W s := by
    unfold W
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hRot : W t * lorentzianKineticMode f₀ ρ w k ω t v =
      f₀ v + (∫ s in (0 : ℝ)..t, U s) * G := by
    unfold lorentzianKineticMode
    rw [mul_add, ← mul_assoc, show W t * Complex.exp (-(Complex.I * k * t) * (v : ℂ)) = 1 by
      simpa [W] using hPhase 0, one_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_mul_const]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    change W t * (Complex.exp (-(Complex.I * k * ((t-s : ℝ) : ℂ)) * (v : ℂ)) *
      ((-(ω : ℂ)^2 / (Complex.I * k)) * ρ s * lorentzianEquilibriumDerivative w v)) = U s * G
    rw [show W t * (Complex.exp (-(Complex.I * k * ((t-s : ℝ) : ℂ)) * (v : ℂ)) *
      ((-(ω : ℂ)^2 / (Complex.I * k)) * ρ s * lorentzianEquilibriumDerivative w v)) =
      (W t * Complex.exp (-(Complex.I * k * ((t-s : ℝ) : ℂ)) * (v : ℂ))) * (ρ s * G) by
        dsimp [G]
        ring, hPhase]
    exact (mul_assoc _ _ _).symm
  change W t * lorentzianKineticMode f₀ ρ w k ω t v -
      (f₀ v + (∫ s in Ioi (0 : ℝ), U s) * G) = -(∫ s in Ioi t, U s) * G
  rw [hRot, ← intervalIntegral.integral_interval_add_Ioi
    (oscillatory_integrable ρ hρ k v 0 hDensity)
    (oscillatory_integrable ρ hρ k v t (hDensity.mono_set (Ioi_subset_Ioi ht)))]
  ring

/-- The limit profile is integrable. Its L¹ error relative to the rotated
mode is at most the density tail times the L¹ norm of the velocity forcing
coefficient, so the error tends to zero. -/
theorem lorentzian_velocity_scattering (f₀ ρ : ℝ → ℂ) (w k ω : ℝ)
    (hw : 0 < w) (hρ : Continuous ρ)
    (hInitial : Integrable f₀) (hDensity : IntegrableOn ρ (Ioi 0)) :
    let E := fun (t v : ℝ) =>
      Complex.exp (Complex.I * k * t * v) * lorentzianKineticMode f₀ ρ w k ω t v -
        lorentzianScatteringProfile f₀ ρ w k ω v
    Integrable (lorentzianScatteringProfile f₀ ρ w k ω) ∧
    (∀ t : ℝ, 0 ≤ t → Integrable (E t) ∧
      (∫ v : ℝ, ‖E t v‖) ≤ (∫ s in Ioi t, ‖ρ s‖) *
        (∫ v : ℝ, ‖(-(ω : ℂ) ^ 2 / (Complex.I * k)) * lorentzianEquilibriumDerivative w v‖)) ∧
    Tendsto (fun t => ∫ v : ℝ, ‖E t v‖) atTop (𝓝 0) := by
  dsimp only
  let G := fun v : ℝ => (-(ω : ℂ) ^ 2 / (Complex.I * k)) * lorentzianEquilibriumDerivative w v
  let U := fun (v s : ℝ) => Complex.exp (Complex.I * k * s * v) * ρ s
  let Q := fun (t v : ℝ) => -(∫ s in Ioi t, U v s) * G v
  let tail := fun t : ℝ => ∫ s in Ioi t, ‖ρ s‖
  obtain ⟨hGcont, hGint⟩ := lorentzianEquilibriumDerivative_continuous_integrable w hw
  have hG : Integrable G := hGint.const_mul _
  have hGc : Continuous G := hGcont.const_mul _
  have hUcont : Continuous (Function.uncurry U) := by
    unfold U Function.uncurry
    fun_prop
  have hEq (t v : ℝ) (ht : 0 ≤ t) :
      Complex.exp (Complex.I * k * t * v) * lorentzianKineticMode f₀ ρ w k ω t v -
        lorentzianScatteringProfile f₀ ρ w k ω v = Q t v :=
    lorentzian_rotated_mode_tail f₀ ρ w k ω hρ hDensity t v ht
  have hBound (t v : ℝ) : ‖Q t v‖ ≤ tail t * ‖G v‖ := by
    unfold Q tail
    rw [norm_mul, norm_neg]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [U, norm_mul, phase_norm, one_mul]
  have hQ (t : ℝ) : Integrable (Q t) := by
    have hM : StronglyMeasurable (fun v => ∫ s in Ioi t, U v s) :=
      hUcont.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi t))
    have hQM : StronglyMeasurable (Q t) := hM.neg.mul hGc.stronglyMeasurable
    exact (hG.norm.const_mul (tail t)).mono' hQM.aestronglyMeasurable
      (Eventually.of_forall (hBound t))
  have hState : Integrable (lorentzianScatteringProfile f₀ ρ w k ω) := by
    have hOrigin v := hEq 0 v le_rfl
    have hEq₀ (v : ℝ) : f₀ v - Q 0 v = lorentzianScatteringProfile f₀ ρ w k ω v := by
      simp [lorentzianKineticMode] at hOrigin
      rw [← hOrigin]
      ring
    exact (hInitial.sub (hQ 0)).congr (Eventually.of_forall hEq₀)
  have hError (t : ℝ) (ht : 0 ≤ t) : Integrable (fun v : ℝ =>
      Complex.exp (Complex.I * k * t * v) * lorentzianKineticMode f₀ ρ w k ω t v -
        lorentzianScatteringProfile f₀ ρ w k ω v) :=
    (hQ t).congr (Eventually.of_forall fun v => (hEq t v ht).symm)
  have hL1 (t : ℝ) (ht : 0 ≤ t) :
      (∫ v : ℝ, ‖Complex.exp (Complex.I * k * t * v) *
          lorentzianKineticMode f₀ ρ w k ω t v - lorentzianScatteringProfile f₀ ρ w k ω v‖) ≤
        tail t * (∫ v : ℝ, ‖G v‖) := by
    simp_rw [hEq t _ ht]
    rw [← integral_const_mul]
    exact integral_mono (hQ t).norm (hG.norm.const_mul _) (hBound t)
  refine ⟨hState, fun t ht => ⟨hError t ht, hL1 t ht⟩, ?_⟩
  have hz : Tendsto tail atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  have hUpper : Tendsto (fun t => tail t * (∫ v : ℝ, ‖G v‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hz.mul_const (∫ v : ℝ, ‖G v‖)
  apply squeeze_zero' _ _ hUpper
  · exact Eventually.of_forall fun t => integral_nonneg fun _ => norm_nonneg _
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hL1 t ht

end Coelestis.Plasma
