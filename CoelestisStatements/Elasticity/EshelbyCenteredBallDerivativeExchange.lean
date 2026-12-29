import CoelestisStatements.Elasticity.EshelbyCenteredBallCancellation
import CoelestisStatements.Elasticity.EshelbyOffPoleVolumeDerivative
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# EA-14 · Centered-ball exchange of third derivatives and volume integrals

Split a compact uniform source into an interior centered ball and the
off-pole outer region. The third coordinate derivative passes through
the integral when the stated parity, integrability, off-pole derivative
and smooth ball-continuation hypotheses hold.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory Metric Set WithLp

namespace Coelestis.Elasticity

/-- A scalar volume potential evaluated in Cartesian coordinates. -/
noncomputable def eshelbyScalarVolumeIntegral (K : Set Position)
    (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∫ y in K, f (x - ofLp y)

/-- Coordinate derivatives agree on an open set where their scalar fields agree. -/
theorem eshelby_partial_eqOn {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    {f g : (Fin 3 → ℝ) → ℝ} (h : EqOn f g U) (i : Fin 3) :
    EqOn (kelvinPartial f i) (kelvinPartial g i) U := by
  sorry

/-- Translating the source ball and observation point by the same vector preserves the volume potential. -/
theorem eshelby_volume_ball_translation (x z : Fin 3 → ℝ) (r : ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    eshelbyScalarVolumeIntegral (ball (toLp 2 x : Position) r) f (x + z) =
      eshelbyScalarVolumeIntegral (ball (0 : Position) r) f z := by
  sorry

/-- An even ball potential and an odd differentiated kernel give no first-derivative contribution at the center. -/
theorem eshelby_centered_ball_first_volume_derivative (K : Set Position) (hK : IsCompact K)
    (x : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r) (hB : ball (toLp 2 x : Position) r ⊆ K)
    (f₀ f₁ : (Fin 3 → ℝ) → ℝ) (i : Fin 3)
    (hEven : Function.Even f₀) (hOdd : Function.Odd f₁)
    (hF₀ : ContinuousOn f₀ ({0}ᶜ : Set (Fin 3 → ℝ)))
    (hF₁ : ContinuousOn f₁ ({0}ᶜ : Set (Fin 3 → ℝ)))
    (hD₁ : ∀ z, z ≠ 0 → HasDerivAt (fun t : ℝ => f₀ (kelvinTranslate z i t)) (f₁ z) 0)
    (hInt₀ : ∀ z, IntegrableOn (fun y : Position => f₀ (z - ofLp y)) K)
    (hInt₁ : IntegrableOn (fun y : Position => f₁ (x - ofLp y)) K)
    (p : (Fin 3 → ℝ) → ℝ) (hp : ContDiff ℝ 1 p)
    (hP : EqOn (eshelbyScalarVolumeIntegral (ball (toLp 2 x : Position) r) f₀) p
      {z | (toLp 2 z : Position) ∈ ball (toLp 2 x : Position) r}) :
    HasDerivAt (fun t => eshelbyScalarVolumeIntegral K f₀ (kelvinTranslate x i t))
      (eshelbyScalarVolumeIntegral K f₁ x) 0 := by
  sorry

/-- A first or third directional derivative has no contribution from a centered even ball potential. -/
theorem eshelby_centered_ball_third_volume_derivative (K : Set Position) (hK : IsCompact K)
    (x : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r) (hB : ball (toLp 2 x : Position) r ⊆ K)
    (f₀ f₁ f₂ f₃ : (Fin 3 → ℝ) → ℝ) (i j k : Fin 3)
    (hEven : Function.Even f₀) (hOdd : Function.Odd f₃)
    (hF₀ : ContinuousOn f₀ ({0}ᶜ : Set (Fin 3 → ℝ)))
    (hF₁ : ContinuousOn f₁ ({0}ᶜ : Set (Fin 3 → ℝ)))
    (hF₂ : ContinuousOn f₂ ({0}ᶜ : Set (Fin 3 → ℝ)))
    (hF₃ : ContinuousOn f₃ ({0}ᶜ : Set (Fin 3 → ℝ)))
    (hD₁ : ∀ z, z ≠ 0 → HasDerivAt (fun t : ℝ => f₀ (kelvinTranslate z i t)) (f₁ z) 0)
    (hD₂ : ∀ z, z ≠ 0 → HasDerivAt (fun t : ℝ => f₁ (kelvinTranslate z j t)) (f₂ z) 0)
    (hD₃ : ∀ z, z ≠ 0 → HasDerivAt (fun t : ℝ => f₂ (kelvinTranslate z k t)) (f₃ z) 0)
    (hInt₀ : ∀ z, IntegrableOn (fun y : Position => f₀ (z - ofLp y)) K)
    (hInt₃ : IntegrableOn (fun y : Position => f₃ (x - ofLp y)) K)
    (p : (Fin 3 → ℝ) → ℝ) (hp : ContDiff ℝ 3 p)
    (hP : EqOn (eshelbyScalarVolumeIntegral (ball (toLp 2 x : Position) r) f₀) p
      {z | (toLp 2 z : Position) ∈ ball (toLp 2 x : Position) r}) :
    HasDerivAt (fun t => kelvinPartial (kelvinPartial (eshelbyScalarVolumeIntegral K f₀) i) j
      (kelvinTranslate x k t)) (eshelbyScalarVolumeIntegral K f₃ x) 0 := by
  sorry

end Coelestis.Elasticity
