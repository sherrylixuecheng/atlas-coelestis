import Coelestis.QuantumFieldTheory.HaagSpacelikeTwoPoint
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
  have hCast : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hPunctured : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hCast
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact Complex.ofReal_ne_zero.mpr ht.ne'
  have hOmega : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (t : ℂ) ∈ Ω :=
    hCast.eventually_mem (hOpen.mem_nhds hZero)
  have hSmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < ‖x‖ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (norm_pos_iff.mpr hx))
  have hEvent : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), F₁ t = F₂ t := by
    filter_upwards [self_mem_nhdsWithin, hSmall, hOmega] with t (ht : 0 < t) hlt hDomain
    have hSpace : |t| < ‖x‖ := by rwa [abs_of_pos ht]
    rw [hAgree₁ t hDomain hSpace, hAgree₂ t hDomain hSpace]
    exact haag_spacelike_two_point_from_equal_time W₁ W₂ h₁ h₂ hEqual t x hSpace
  exact hF₁.eqOn_of_preconnected_of_frequently_eq hF₂ hConnected hZero
    (hPunctured.frequently hEvent.frequently)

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
  have hEq := haag_common_complex_time_unique W₁ W₂ h₁ h₂ hEqual x hx hOpen hConnected
    hZero hF₁ hF₂ hAgree₁ hAgree₂
  have hEventually : F₁ ∘ z =ᶠ[l] F₂ ∘ z :=
    hPath.mono fun t ht => hEq ht
  exact tendsto_nhds_unique (hLimit₁.congr' hEventually) hLimit₂

end Coelestis.QuantumFieldTheory
