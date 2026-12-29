import CoelestisStatements.QuantumFieldTheory.HaagSpacelikeTwoPoint
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# QF-08 · Uniqueness of a common complex-time continuation

Fix a nonzero spatial displacement. Equal-time equality and scalar
longitudinal boost invariance give equality for the real spacelike time
interval. If both two-point functions admit analytic representatives
on a given open preconnected complex-time domain containing zero, the
one-variable identity theorem extends the equality over that domain.
Whenever both representatives have limits along a common approach
inside the domain, the limiting values agree as well.

The analytic representatives, their domain, and the boundary limits
are explicit inputs. Constructing them from the spectral condition
and proving the Jost–Schroer or Haag theorem remain separate.
Catalogue id: QF-08. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Filter Set
open scoped Topology

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Equality at real spacelike times fixes the analytic continuation on the common domain. -/
theorem haag_common_complex_time_unique (W₁ W₂ : ℝ × S → ℂ)
    (h₁ : HaagLongitudinalBoostInvariant W₁) (h₂ : HaagLongitudinalBoostInvariant W₂)
    (hEqual : ∀ x : S, x ≠ 0 → W₁ (0, x) = W₂ (0, x))
    (x : S) (hx : x ≠ 0) {Ω : Set ℂ} (hOpen : IsOpen Ω) (hConnected : IsPreconnected Ω)
    (hZero : 0 ∈ Ω) {F₁ F₂ : ℂ → ℂ}
    (hF₁ : AnalyticOnNhd ℂ F₁ Ω) (hF₂ : AnalyticOnNhd ℂ F₂ Ω)
    (hAgree₁ : ∀ t : ℝ, (t : ℂ) ∈ Ω → |t| < ‖x‖ → F₁ t = W₁ (t, x))
    (hAgree₂ : ∀ t : ℝ, (t : ℂ) ∈ Ω → |t| < ‖x‖ → F₂ t = W₂ (t, x)) :
    EqOn F₁ F₂ Ω := by
  sorry

/-- Limits taken through a shared analytic domain agree when both exist. -/
theorem haag_common_complex_time_boundary (W₁ W₂ : ℝ × S → ℂ)
    (h₁ : HaagLongitudinalBoostInvariant W₁) (h₂ : HaagLongitudinalBoostInvariant W₂)
    (hEqual : ∀ x : S, x ≠ 0 → W₁ (0, x) = W₂ (0, x))
    (x : S) (hx : x ≠ 0) {Ω : Set ℂ} (hOpen : IsOpen Ω) (hConnected : IsPreconnected Ω)
    (hZero : 0 ∈ Ω) {F₁ F₂ : ℂ → ℂ}
    (hF₁ : AnalyticOnNhd ℂ F₁ Ω) (hF₂ : AnalyticOnNhd ℂ F₂ Ω)
    (hAgree₁ : ∀ t : ℝ, (t : ℂ) ∈ Ω → |t| < ‖x‖ → F₁ t = W₁ (t, x))
    (hAgree₂ : ∀ t : ℝ, (t : ℂ) ∈ Ω → |t| < ‖x‖ → F₂ t = W₂ (t, x))
    {T : Type*} (l : Filter T) [NeBot l] (z : T → ℂ) (hPath : ∀ᶠ t in l, z t ∈ Ω)
    {v₁ v₂ : ℂ} (hLimit₁ : Tendsto (F₁ ∘ z) l (𝓝 v₁)) (hLimit₂ : Tendsto (F₂ ∘ z) l (𝓝 v₂)) :
    v₁ = v₂ := by
  sorry

end Coelestis.QuantumFieldTheory
