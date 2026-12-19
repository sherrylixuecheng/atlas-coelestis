import CoelestisStatements.AdvancedQuantum.CookOutgoingInteraction

/-!
# QA-15 · High-energy distorted packets for weak integrable potentials

For either sign of the incoming plane wave, construct bounded outgoing
solutions simultaneously above a momentum cutoff. Fix an observation
point. Whenever the energy section is measurable, multiplying an L²
energy amplitude by this distorted wave and Fourier transforming in energy
gives a uniform L² time bound. No spectral completeness or identification
with a time-dependent wave operator is assumed or concluded.
-/

set_option autoImplicit false
open MeasureTheory Real FourierTransform
open scoped BoundedContinuousFunction
namespace Coelestis.AdvancedQuantum

noncomputable def cookPlaneWave (right : Bool) (k : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => Complex.exp (((2 * π * (if right then k else -k) * x : ℝ) : ℂ) * Complex.I))
    (by fun_prop) 1 (fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

theorem cook_distorted_family {V : ℝ → ℝ} (hv : Integrable V)
    {a : ℝ} (ha : 0 < a) (hweak : π * (∫ y, |V y|) < a) (right : Bool) :
    ∃ u : ℝ → ℝ →ᵇ ℂ, ∀ k, a ≤ k →
      (∀ x, u k x = cookPlaneWave right k x + cookInteraction V k (u k) x) ∧
      ‖u k‖ ≤ a / (a - π * (∫ y, |V y|)) := by
  sorry

theorem cook_distorted_packet_bound {V : ℝ → ℝ} (hv : Integrable V)
    {a : ℝ} (ha : 0 < a) (hweak : π * (∫ y, |V y|) < a) (right : Bool)
    (u : ℝ → ℝ →ᵇ ℂ)
    (hu : ∀ k, a ≤ k → ∀ x, u k x = cookPlaneWave right k x + cookInteraction V k (u k) x)
    (x : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ 2 volume)
    (hcut : ∀ E < a^2, φ E = 0)
    (hmeas : AEStronglyMeasurable (fun E => u (√E) x * φ E) volume) :
    ∃ hg : MemLp (fun E => u (√E) x * φ E) 2 volume,
      ‖𝓕 (hg.toLp _)‖ ≤ a / (a - π * (∫ y, |V y|)) * ‖hφ.toLp φ‖ := by
  sorry

end Coelestis.AdvancedQuantum
