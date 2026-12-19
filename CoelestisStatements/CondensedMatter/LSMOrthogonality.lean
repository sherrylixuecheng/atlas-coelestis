import CoelestisStatements.CondensedMatter.LSMTwistMomentum

/-!
# Orthogonality of a finite LSM twist state (toward CD-09)

On a periodic spin-1/2 chain, take a state whose squared configuration amplitudes
are invariant under one-site translation. Assume every configuration with nonzero
weight satisfies the twist sign condition (in particular, a half-filled state at
the fundamental twist). The overlap with the twist is a finite phase-weighted sum.
Translation permutes the summands and reverses their signs, so the overlap vanishes.
This is the orthogonality step preceding the variational excitation energy estimate.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- A one-site translation permutes the full Boolean occupation basis. -/
theorem lsmShift_bijective (n : ℕ) :
    Function.Bijective (lsmShift (n := n)) := by
  sorry

/-- The overlap of a translation-invariant occupation distribution and its twist is zero. -/
theorem lsmTwist_weighted_overlap_zero {n : ℕ} (z : ℂ)
    (w : (Fin (n + 1) → Bool) → ℂ)
    (hPeriodic : z^(n + 1) = 1)
    (hInv : ∀ σ, w (lsmShift σ) = w σ)
    (hSupport : ∀ σ, w σ ≠ 0 → z ^ lsmOccupation σ = -1) :
    (∑ σ, w σ * lsmTwistPhase z σ) = 0 := by
  sorry

end Coelestis.CondensedMatter
