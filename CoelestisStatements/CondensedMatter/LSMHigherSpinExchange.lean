import CoelestisStatements.CondensedMatter.LSMHigherSpinTwist
import CoelestisStatements.CondensedMatter.LSMTwistEnergy

/-!
# CD-09 · Twist-energy estimate for higher-spin ladder transfers

A single occupation unit moved along a nearest-neighbor bond acquires
the fundamental phase, including across the periodic boundary. For
each bond the transition map is injective on its allowed sources, and
the ladder weights are bounded. The weighted hopping estimates then
give the reciprocal-size bound for opposite twists. The result supports
arbitrary on-site spin and diagonal interactions, and does not use a
zero magnetization assumption. Ground-sector and orthogonality arguments
are separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

theorem lsm_ladder_transfer_twist_phase {n q : ℕ} (z : ℂ) (hper : z ^ (n + 1) = 1)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (hnext : j.val = i.val + 1 ∨ (i.val = n ∧ j.val = 0))
    (σ τ : LSMHigherSpinConfig n q)
    (hi : (τ i).val + 1 = (σ i).val) (hj : (σ j).val + 1 = (τ j).val)
    (hrest : ∀ k, k ≠ i → k ≠ j → τ k = σ k) :
    z ^ lsmSpinTwistExponent τ = z * z ^ lsmSpinTwistExponent σ := by
  sorry

/-- Weighted hopping sum of a partial transfer on a finite basis. -/
noncomputable def lsmWeightedLadderHop {ι : Type*} (S : Finset ι)
    (e : ι → ι) (w : ι → ℝ) (ψ : ι → ℂ) : ℂ :=
  ∑ σ ∈ S, (w σ : ℂ) * (star (ψ σ) * ψ (e σ))

private theorem lsm_weighted_ladder_hop_bound {ι : Type*} [Fintype ι]
    (S : Finset ι) (e : ι → ι) (w : ι → ℝ) (ψ : ι → ℂ) (B : ℝ)
    (he : Set.InjOn e S) (hB : 0 ≤ B) (hw : ∀ σ ∈ S, |w σ| ≤ B)
    (hψ : (∑ σ, ‖ψ σ‖ ^ 2) = 1) :
    ‖lsmWeightedLadderHop S e w ψ‖ ≤ B := by
  sorry

theorem lsm_higher_spin_opposite_twist_cost {n q : ℕ}
    (ψ : LSMHigherSpinConfig n q → ℂ) (hψ : (∑ σ, ‖ψ σ‖ ^ 2) = 1)
    (D : LSMHigherSpinConfig n q → ℝ)
    (S : Fin (n + 1) → Finset (LSMHigherSpinConfig n q))
    (e : Fin (n + 1) → LSMHigherSpinConfig n q → LSMHigherSpinConfig n q)
    (w : Fin (n + 1) → LSMHigherSpinConfig n q → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (j : Fin (n + 1) → Fin (n + 1))
    (hij : ∀ i, i ≠ j i)
    (hnext : ∀ i, (j i).val = i.val + 1 ∨ (i.val = n ∧ (j i).val = 0))
    (hTransfer : ∀ i σ, σ ∈ S i →
      ((e i σ) i).val + 1 = (σ i).val ∧ (σ (j i)).val + 1 = ((e i σ) (j i)).val ∧
      ∀ k, k ≠ i → k ≠ j i → e i σ k = σ k)
    (hw : ∀ i σ, σ ∈ S i → |w i σ| ≤ B) :
    let E := fun χ : LSMHigherSpinConfig n q → ℂ =>
      (∑ σ, D σ * ‖χ σ‖ ^ 2) + ∑ i, (lsmWeightedLadderHop (S i) (e i) (w i) χ).re
    let T := fun θ : ℝ => fun σ =>
      (Complex.exp ((θ : ℂ) * Complex.I)) ^ lsmSpinTwistExponent σ * ψ σ
    let t := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
    min (E (T t)) (E (T (-t))) - E ψ ≤ 2 * Real.pi ^ 2 * B / ((n + 1 : ℕ) : ℝ) := by
  sorry

end Coelestis.CondensedMatter
