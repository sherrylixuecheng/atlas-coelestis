import Coelestis.SpecialRelativity.VelocityAddition

/-!
# SR-17 · Length contraction and the relativity of simultaneity

Two inertial frames in 1+1 Minkowski spacetime are related by the standard boost of
velocity `v` along the spatial axis, with `c > 0` and `|v / c| < 1`. The boost acts on
event differences `(c Δt, Δx)`, so translations of the frame origins cancel.

For events simultaneous in the original frame, the time component of the boost gives
the signed time offset in the primed frame. For endpoints of a rod at rest in the
original frame, the proper length is the magnitude of their fixed spatial separation.
Imposing simultaneity in the primed frame determines the time separation to substitute
into the boosted spatial component. The Lorentz factor identity then gives the measured
length. See Einstein (1905), §§ 2–4.
-/

namespace Coelestis.SpecialRelativity

open Matrix LorentzGroup

/-- The primed time difference for a standard boost, in time rather than length units. -/
noncomputable def boostedTimeDifference (c v Δt Δx : ℝ) : ℝ :=
  (boostMatrix (v / c) *ᵥ ![c * Δt, Δx]) 0 / c

/-- The primed spatial difference for a standard boost along the spatial axis. -/
noncomputable def boostedPositionDifference (c v Δt Δx : ℝ) : ℝ :=
  (boostMatrix (v / c) *ᵥ ![c * Δt, Δx]) 1

/-- **SR-17.1.** Events simultaneous in the original frame acquire the stated time offset. -/
theorem relativity_of_simultaneity {c v : ℝ} (Δx : ℝ) (_hc : 0 < c) (_hsub : |v / c| < 1) :
    boostedTimeDifference c v 0 Δx = -γ (v / c) * v * Δx / c ^ 2 := by
  simp [boostedTimeDifference, boostMatrix, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **SR-17.2.** The primed frame measures the distance between the endpoint events
simultaneous in that frame. In the rod's rest frame their spatial separation has fixed
magnitude `|Δx|`, the proper length. -/
theorem length_contraction {c v Δt Δx : ℝ} (hc : 0 < c) (hsub : |v / c| < 1)
    (hsimultaneous : boostedTimeDifference c v Δt Δx = 0) :
    |boostedPositionDifference c v Δt Δx| = |Δx| / γ (v / c) := by
  have hfactor : γ (v / c) ^ 2 * (1 - (v / c) ^ 2) = 1 := by
    rw [γ_sq _ hsub, div_mul_cancel₀ _ (γ_det_not_zero _ hsub)]
  have hγ : 0 < γ (v / c) := by
    unfold γ
    exact one_div_pos.mpr (Real.sqrt_pos.2 (by
      rw [← sq_abs (v / c)]
      nlinarith [abs_nonneg (v / c)]))
  have htime : c * Δt = v / c * Δx := by
    have h := (div_eq_zero_iff.mp hsimultaneous).resolve_right hc.ne'
    change (boostMatrix (v / c) *ᵥ ![c * Δt, Δx]) 0 = 0 at h
    simp [boostMatrix, mulVec, dotProduct, Fin.sum_univ_two] at h
    apply (mul_left_cancel₀ hγ.ne')
    linear_combination h
  have hposition :
      boostedPositionDifference c v Δt Δx = γ (v / c) * (1 - (v / c) ^ 2) * Δx := by
    simp [boostedPositionDifference, boostMatrix, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-γ (v / c) * (v / c)) * htime
  have hscaled : boostedPositionDifference c v Δt Δx = Δx / γ (v / c) := by
    rw [hposition, eq_div_iff hγ.ne']
    linear_combination Δx * hfactor
  rw [hscaled, abs_div, abs_of_pos hγ]

end Coelestis.SpecialRelativity
