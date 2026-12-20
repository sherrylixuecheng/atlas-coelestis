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
  refine Finite.injective_iff_bijective.mp ?_
  intro σ τ h
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [lsmShift] using congrFun h (Fin.last n)
  · simpa [lsmShift] using congrFun h j.castSucc

/-- The overlap of a translation-invariant occupation distribution and its twist is zero. -/
theorem lsmTwist_weighted_overlap_zero {n : ℕ} (z : ℂ)
    (w : (Fin (n + 1) → Bool) → ℂ)
    (hPeriodic : z^(n + 1) = 1)
    (hInv : ∀ σ, w (lsmShift σ) = w σ)
    (hSupport : ∀ σ, w σ ≠ 0 → z ^ lsmOccupation σ = -1) :
    (∑ σ, w σ * lsmTwistPhase z σ) = 0 := by
  classical
  let e : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) :=
    Equiv.ofBijective lsmShift (lsmShift_bijective n)
  have hswap :
      (∑ σ, w (lsmShift σ) * lsmTwistPhase z (lsmShift σ)) =
        ∑ σ, w σ * lsmTwistPhase z σ := by
    exact e.sum_comp (fun σ => w σ * lsmTwistPhase z σ)
  have hterm (σ : Fin (n + 1) → Bool) :
      w (lsmShift σ) * lsmTwistPhase z (lsmShift σ) =
        -(w σ * lsmTwistPhase z σ) := by
    rw [hInv]
    by_cases h : w σ = 0
    · simp [h]
    · rw [lsmTwistPhase_shift_neg σ z hPeriodic (hSupport σ h), mul_neg]
  simp_rw [hterm, Finset.sum_neg_distrib] at hswap
  linear_combination -hswap / 2

end Coelestis.CondensedMatter
