import Coelestis.QuantumFieldTheory.EuclideanBubbleRegulatorRemoval

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory

-- A bounded nonzero complex invariant supplies a concrete finite-mass error bound.
example :
    ‖(euclideanBubblePVAnalytic 1 2 2 Complex.I - euclideanBubblePVAnalytic 1 2 2 0) -
      euclideanBubbleZeroSubtracted 1 2 Complex.I‖ ≤ Real.pi ^ 2 * (3 / 8) * (4 : ℝ)⁻¹ := by
  have h := euclidean_bubble_pv_zero_subtracted_error 1 2 2 Complex.I (by norm_num)
    (by rw [Complex.norm_I]; norm_num)
  simpa only [Complex.norm_I, mul_one, show (2 : ℝ) ^ 2 = 4 by norm_num] using h

-- For unequal positive masses the actual Euclidean integral at p = 0 loses its
-- entire contribution upon subtraction. The normalized limiting function is zero.
example :
    Tendsto (fun M : ℝ ↦
      (((∫ ℓ, euclideanBubblePV 1 2 M (0 : EuclideanSpace ℝ (Fin 4)) ℓ) -
        (∫ ℓ, euclideanBubblePV 1 2 M 0 ℓ) : ℝ) : ℂ)) atTop (𝓝 0) := by
  simp

example : euclideanBubbleZeroSubtracted 1 2 0 = 0 := by
  simp [euclideanBubbleZeroSubtracted]

-- A unit Euclidean momentum gives the physical log integral at invariant −1.
example (p : EuclideanSpace ℝ (Fin 4)) (hp : ‖p‖ = 1) :
    Tendsto (fun M : ℝ ↦
      (((∫ ℓ, euclideanBubblePV 1 2 M p ℓ) -
        (∫ ℓ, euclideanBubblePV 1 2 M 0 ℓ) : ℝ) : ℂ))
      atTop (𝓝 (euclideanBubbleZeroSubtracted 1 2 (-1))) := by
  have h := euclidean_bubble_pv_spacelike_zero_subtracted_tendsto 1 2
    (by norm_num) (by norm_num) p
  rw [hp] at h
  simpa only [one_pow, Complex.ofReal_neg, Complex.ofReal_one] using h

example : ∃ p : EuclideanSpace ℝ (Fin 4), ‖p‖ = 1 := by
  exact ⟨PiLp.single 2 (0 : Fin 4) (1 : ℝ), by rw [PiLp.norm_single]; norm_num⟩

end CoelestisTest.QuantumFieldTheory
