import Coelestis.QuantumFieldTheory.HaagComplexTimeUniqueness
import Coelestis.QuantumFieldTheory.HaagWickRecursion

/-!
# QF-240 · Smeared complex-time boundary values and ordered Wick moments

Off-diagonal equal-time equality of longitudinally boost-invariant scalar
kernels determines shared complex-time boundary values outside a supplied
null set of smearing samples. Pairing against a common weight preserves this
equality. If actual two-point moments of two normalized split-vacuum systems
are represented by those pairings, their mixed scalar commutator kernels
agree and Wick recursion fixes every ordered moment. The analytic data,
boundary limits, smearing representation and Wick hypotheses are explicit.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Common complex-time boundary values give the same integrability and the
same weighted integral when the exceptional samples form a null set. -/
theorem haag_complex_time_smeared_two_point {S X T : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [MeasurableSpace X]
    (μ : Measure X) (E : Set X) (hNull : μ E = 0)
    (W₁ W₂ : ℝ × S → ℂ)
    (hBoost₁ : HaagLongitudinalBoostInvariant W₁) (hBoost₂ : HaagLongitudinalBoostInvariant W₂)
    (hEqual : ∀ x : S, x ≠ 0 → W₁ (0, x) = W₂ (0, x))
    (x : X → S) (hNonzero : ∀ y ∉ E, x y ≠ 0)
    (D : X → Set ℂ) (hOpen : ∀ y ∉ E, IsOpen (D y))
    (hConnected : ∀ y ∉ E, IsPreconnected (D y)) (hZero : ∀ y ∉ E, 0 ∈ D y)
    (F₁ F₂ : X → ℂ → ℂ)
    (hF₁ : ∀ y ∉ E, AnalyticOnNhd ℂ (F₁ y) (D y))
    (hF₂ : ∀ y ∉ E, AnalyticOnNhd ℂ (F₂ y) (D y))
    (hAgree₁ : ∀ y ∉ E, ∀ t : ℝ, (t : ℂ) ∈ D y → |t| < ‖x y‖ → F₁ y t = W₁ (t, x y))
    (hAgree₂ : ∀ y ∉ E, ∀ t : ℝ, (t : ℂ) ∈ D y → |t| < ‖x y‖ → F₂ y t = W₂ (t, x y))
    (l : Filter T) [NeBot l] (z : X → T → ℂ) (hPath : ∀ y ∉ E, ∀ᶠ t in l, z y t ∈ D y)
    (B₁ B₂ : X → ℂ)
    (hLimit₁ : ∀ y ∉ E, Tendsto (F₁ y ∘ z y) l (𝓝 (B₁ y)))
    (hLimit₂ : ∀ y ∉ E, Tendsto (F₂ y ∘ z y) l (𝓝 (B₂ y))) (w : X → ℂ) :
    (Integrable (fun y => w y * B₁ y) μ ↔ Integrable (fun y => w y * B₂ y) μ) ∧
      (∫ y, w y * B₁ y ∂μ) = ∫ y, w y * B₂ y ∂μ := by
  have hOutside : ∀ᵐ y ∂μ, y ∉ E := by
    rw [ae_iff]
    simpa using hNull
  have hEq : (fun y => w y * B₁ y) =ᵐ[μ] (fun y => w y * B₂ y) := by
    filter_upwards [hOutside] with y hy
    rw [haag_common_complex_time_boundary W₁ W₂ hBoost₁ hBoost₂ hEqual (x y)
      (hNonzero y hy) (hOpen y hy) (hConnected y hy) (hZero y hy)
      (hF₁ y hy) (hF₂ y hy) (hAgree₁ y hy) (hAgree₂ y hy) l (z y) (hPath y hy)
      (hLimit₁ y hy) (hLimit₂ y hy)]
  exact ⟨integrable_congr hEq, integral_congr_ae hEq⟩

/-- If the supplied boundary pairings represent the actual vacuum two-point
moments, equal-time agreement forces equality of every ordered moment under
the two split-vacuum Wick hypotheses. -/
theorem haag_wick_moments_of_smeared_complex_time_boundary {S X T F V W : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [MeasurableSpace X]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (μ : Measure X) (E : Set X) (hNull : μ E = 0)
    (W₁ W₂ : ℝ × S → ℂ)
    (hBoost₁ : HaagLongitudinalBoostInvariant W₁) (hBoost₂ : HaagLongitudinalBoostInvariant W₂)
    (hEqual : ∀ x : S, x ≠ 0 → W₁ (0, x) = W₂ (0, x))
    (x : X → S) (hNonzero : ∀ y ∉ E, x y ≠ 0)
    (D : X → Set ℂ) (hOpen : ∀ y ∉ E, IsOpen (D y))
    (hConnected : ∀ y ∉ E, IsPreconnected (D y)) (hZero : ∀ y ∉ E, 0 ∈ D y)
    (F₁ F₂ : X → ℂ → ℂ)
    (hF₁ : ∀ y ∉ E, AnalyticOnNhd ℂ (F₁ y) (D y))
    (hF₂ : ∀ y ∉ E, AnalyticOnNhd ℂ (F₂ y) (D y))
    (hAgree₁ : ∀ y ∉ E, ∀ t : ℝ, (t : ℂ) ∈ D y → |t| < ‖x y‖ → F₁ y t = W₁ (t, x y))
    (hAgree₂ : ∀ y ∉ E, ∀ t : ℝ, (t : ℂ) ∈ D y → |t| < ‖x y‖ → F₂ y t = W₂ (t, x y))
    (l : Filter T) [NeBot l] (z : X → T → ℂ) (hPath : ∀ y ∉ E, ∀ᶠ t in l, z y t ∈ D y)
    (B₁ B₂ : X → ℂ)
    (hLimit₁ : ∀ y ∉ E, Tendsto (F₁ y ∘ z y) l (𝓝 (B₁ y)))
    (hLimit₂ : ∀ y ∉ E, Tendsto (F₂ y ∘ z y) l (𝓝 (B₂ y)))
    (φ a : F → Module.End ℂ V) (ψ b : F → Module.End ℂ W)
    (Ω : V) (Ξ : W) (vac : V →ₗ[ℂ] ℂ) (ref : W →ₗ[ℂ] ℂ) (C₁ C₂ : F → F → ℂ)
    (hVac : vac Ω = 1) (hRef : ref Ξ = 1)
    (hRight : ∀ f, a f Ω = 0) (hRightRef : ∀ f, b f Ξ = 0)
    (hLeft : ∀ f v, vac (φ f v) = vac (a f v))
    (hLeftRef : ∀ f v, ref (ψ f v) = ref (b f v))
    (hComm : ∀ f g v, a f (φ g v) = φ g (a f v) + C₁ f g • v)
    (hCommRef : ∀ f g v, b f (ψ g v) = ψ g (b f v) + C₂ f g • v)
    (w : F → F → X → ℂ)
    (hSmear₁ : ∀ f g, vac (haagFieldWord (fun h v => φ h v) Ω [f, g]) = ∫ y, w f g y * B₁ y ∂μ)
    (hSmear₂ : ∀ f g, ref (haagFieldWord (fun h v => ψ h v) Ξ [f, g]) = ∫ y, w f g y * B₂ y ∂μ)
    (word : List F) :
    vac (haagFieldWord (fun f v => φ f v) Ω word) =
      ref (haagFieldWord (fun f v => ψ f v) Ξ word) := by
  have hKernel : C₁ = C₂ := by
    funext f g
    calc
      C₁ f g = vac (haagFieldWord (fun h v => φ h v) Ω [f, g]) :=
        (haag_wick_two_point φ a Ω vac C₁ hVac hRight hLeft hComm f g).symm
      _ = ∫ y, w f g y * B₁ y ∂μ := hSmear₁ f g
      _ = ∫ y, w f g y * B₂ y ∂μ :=
        (haag_complex_time_smeared_two_point μ E hNull W₁ W₂ hBoost₁ hBoost₂ hEqual
          x hNonzero D hOpen hConnected hZero F₁ F₂ hF₁ hF₂ hAgree₁ hAgree₂ l z hPath
          B₁ B₂ hLimit₁ hLimit₂ (w f g)).2
      _ = ref (haagFieldWord (fun h v => ψ h v) Ξ [f, g]) := (hSmear₂ f g).symm
      _ = C₂ f g := haag_wick_two_point ψ b Ξ ref C₂ hRef hRightRef hLeftRef hCommRef f g
  rw [← hKernel] at hCommRef
  exact haag_wick_moments_unique φ a ψ b Ω Ξ vac ref C₁ hVac hRef hRight hRightRef hLeft
    hLeftRef hComm hCommRef word

end Coelestis.QuantumFieldTheory
