import Mathlib

/-!
# QA-15 · Free one-dimensional local smoothing away from zero velocity

Use waves exp(2πi(kx − k²t)) on the positive momentum branch. For a smooth
compact energy amplitude φ vanishing below a², the momentum amplitude
is 2k φ(k²). Plancherel in time gives the exact local norm, and changing
variables gives the 1/(2a) estimate for any integrable spatial weight.
This is the free factor of a smooth scattering argument. No distorted
Fourier transform or completeness for a perturbed Hamiltonian is asserted.
-/

section

set_option autoImplicit false
open MeasureTheory Set Real
open scoped FourierTransform SchwartzMap ContDiff Topology
namespace Coelestis.AdvancedQuantum

noncomputable def cookEnergyProfile (φ : ℝ → ℂ) (x E : ℝ) : ℂ :=
  Complex.exp (((2 * π * x * Real.sqrt E : ℝ) : ℂ) * Complex.I) * φ E

noncomputable def cookRightPacket (φ : ℝ → ℂ) (x t : ℝ) : ℂ :=
  ∫ k in Ioi (0 : ℝ), Complex.exp (((-2 * π * (t * k^2) : ℝ) : ℂ) * Complex.I) *
    (Complex.exp (((2 * π * x * k : ℝ) : ℂ) * Complex.I) * ((2*k : ℝ) • φ (k^2)))

theorem cook_energy_schwartz {a : ℝ} (ha : 0 < a) (φ : ℝ → ℂ)
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hcut : ∀ E < a^2, φ E = 0) (x : ℝ) :
    ∃ f : 𝓢(ℝ, ℂ), (f : ℝ → ℂ) = cookEnergyProfile φ x := by
  sorry

theorem cook_free_time_fourier {a : ℝ} (ha : 0 < a) (φ : ℝ → ℂ)
    (hcut : ∀ E < a^2, φ E = 0) (x t : ℝ) :
    𝓕 (cookEnergyProfile φ x) t = cookRightPacket φ x t := by
  sorry

theorem cook_free_time_mass {a : ℝ} (ha : 0 < a) (φ : ℝ → ℂ)
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hcut : ∀ E < a^2, φ E = 0) (x : ℝ) :
    (∫ t, ‖cookRightPacket φ x t‖ ^ 2) = ∫ E, ‖φ E‖ ^ 2 := by
  sorry

theorem cook_free_weighted_smoothing {a : ℝ} (ha : 0 < a) (φ : ℝ → ℂ)
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hcut : ∀ E < a^2, φ E = 0) (V : ℝ → ℝ) (hV : Integrable V) :
    Integrable (fun x => |V x| * (∫ t, ‖cookRightPacket φ x t‖ ^ 2)) ∧
    2*a * (∫ x, |V x| * (∫ t, ‖cookRightPacket φ x t‖ ^ 2)) ≤
      (∫ x, |V x|) * ∫ k in Ioi (0 : ℝ), ‖(2*k : ℝ) • φ (k^2)‖ ^ 2 := by
  sorry

end Coelestis.AdvancedQuantum

end

/-!
# QA-15 · Two momentum directions at fixed energy

Positive and negative momentum have the same energy. A local observation
therefore contains an interference term. Bound that term without assuming
orthogonality at a given position. The full-time L² bound is uniform in x.
-/

section

set_option autoImplicit false
open MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff
namespace Coelestis.AdvancedQuantum

theorem cook_free_time_memLp {a : ℝ} (ha : 0 < a) (φ : ℝ → ℂ)
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hcut : ∀ E < a^2, φ E = 0) (x : ℝ) :
    MemLp (cookRightPacket φ x) 2 volume := by
  sorry

theorem cook_two_direction_smoothing {a : ℝ} (ha : 0 < a) (φ ψ : ℝ → ℂ)
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hcut : ∀ E < a^2, φ E = 0)
    (gc : ContDiff ℝ ∞ ψ) (gs : HasCompactSupport ψ) (gcut : ∀ E < a^2, ψ E = 0)
    (x : ℝ) :
    let u := fun t => cookRightPacket φ x t + cookRightPacket ψ (-x) t
    MemLp u 2 volume ∧ (∫ t, ‖u t‖ ^ 2) ≤
      2 * ((∫ E, ‖φ E‖ ^ 2) + ∫ E, ‖ψ E‖ ^ 2) := by
  sorry

end Coelestis.AdvancedQuantum

end
