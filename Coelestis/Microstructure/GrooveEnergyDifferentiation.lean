import Coelestis.Microstructure.GrooveEnergyUniqueness
import Mathlib

/-!
# MK-44 · Energy differentiability from the groove equation (part of MK-22)

For the linear half-line surface-diffusion equation, assume each
spatial point has the stated time derivative and the product of the
profile with its fourth derivative has a local integrable envelope.
Dominated differentiation gives the derivative of the squared
spatial energy. This yields uniqueness under the previously established
root, far-field and initial-energy conditions. Construction of a
nonhomogeneous groove profile remains separate.
-/

set_option autoImplicit false
namespace Coelestis.Microstructure

open Filter MeasureTheory Set
open scoped Topology

/-- Sufficient pointwise time regularity and domination for the groove energy law. -/
theorem groove_energy_differentiation (u u₄ : ℝ → ℝ → ℝ) (B t : ℝ)
    (ht : 0 < t)
    (hL2 : IntegrableOn (fun x => u t x ^ 2) (Ioi 0))
    (hMeas : ∀ s > 0, AEStronglyMeasurable (u s) (volume.restrict (Ioi 0)))
    (hDerMeas : AEStronglyMeasurable (u₄ t) (volume.restrict (Ioi 0)))
    (hTime : ∀ s > 0, ∀ x > 0, HasDerivAt (fun r => u r x) (-B * u₄ s x) s)
    (hDom : ∃ (δ : ℝ) (bound : ℝ → ℝ), 0 < δ ∧ δ < t ∧
      IntegrableOn bound (Ioi 0) ∧
      ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ s ∈ Metric.ball t δ,
        ‖-2 * B * (u s x * u₄ s x)‖ ≤ bound x) :
    HasDerivAt (fun s => ∫ x in Ioi (0 : ℝ), u s x ^ 2)
      (-2 * B * (∫ x in Ioi (0 : ℝ), u t x * u₄ t x)) t := by
  obtain ⟨δ, bound, hδ, hδt, hb, hBound⟩ := hDom
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F := fun s x => u s x ^ 2
  let F' := fun s x => -2 * B * (u s x * u₄ s x)
  have hBall : ∀ s ∈ Metric.ball t δ, 0 < s := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    linarith
  have hFM : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hMeas s hs).pow 2
  have hF'M : AEStronglyMeasurable (F' t) μ :=
    ((hMeas t ht).mul hDerMeas).const_mul _
  have hDiff : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t δ, HasDerivAt (F · x) (F' s x) s := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    intro s hs
    apply ((hTime s (hBall s hs) x hx).pow 2).congr_deriv
    simp only [F', show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
    ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hδ)
    hFM hL2 hF'M hBound hb hDiff
  simpa only [F, F', integral_const_mul] using h.2

/-- Uniqueness with an integrable derivative envelope in place of a prescribed energy derivative. -/
theorem groove_homogeneous_unique_of_dominated_time
    (B : ℝ) (hB : 0 ≤ B) (u u₁ u₂ u₃ u₄ : ℝ → ℝ → ℝ)
    (hd : ∀ t > 0, ∀ x ≥ 0, HasDerivAt (u t) (u₁ t x) x ∧
      HasDerivAt (u₁ t) (u₂ t x) x ∧ HasDerivAt (u₂ t) (u₃ t x) x ∧
      HasDerivAt (u₃ t) (u₄ t x) x)
    (hroot : ∀ t > 0, u₁ t 0 = 0 ∧ u₃ t 0 = 0)
    (hi : ∀ t > 0, IntegrableOn (u t * u₄ t) (Ioi 0) ∧
      IntegrableOn (u₁ t * u₃ t) (Ioi 0) ∧ IntegrableOn (u₂ t * u₂ t) (Ioi 0))
    (hfar : ∀ t > 0, Tendsto (u t * u₃ t) atTop (𝓝 0) ∧
      Tendsto (u₁ t * u₂ t) atTop (𝓝 0))
    (hL2 : ∀ t > 0, IntegrableOn (fun x => u t x ^ 2) (Ioi 0))
    (hMeas : ∀ s > 0, AEStronglyMeasurable (u s) (volume.restrict (Ioi 0)))
    (hDerMeas : ∀ t > 0, AEStronglyMeasurable (u₄ t) (volume.restrict (Ioi 0)))
    (hTime : ∀ s > 0, ∀ x > 0, HasDerivAt (fun r => u r x) (-B * u₄ s x) s)
    (hDom : ∀ t > 0, ∃ (δ : ℝ) (bound : ℝ → ℝ), 0 < δ ∧ δ < t ∧
      IntegrableOn bound (Ioi 0) ∧
      ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ s ∈ Metric.ball t δ,
        ‖-2 * B * (u s x * u₄ s x)‖ ≤ bound x)
    (hInitial : Tendsto (fun t => ∫ x in Ioi 0, u t x ^ 2) (𝓝[>] 0) (𝓝 0)) :
    ∀ t > 0, ∀ x > 0, u t x = 0 :=
  groove_homogeneous_unique B hB u u₁ u₂ u₃ u₄ hd hroot hi hfar hL2
    (fun t ht => groove_energy_differentiation u u₄ B t ht (hL2 t ht)
      hMeas (hDerMeas t ht) hTime (hDom t ht)) hInitial

end Coelestis.Microstructure
