import CoelestisStatements.CondensedMatter.LSMTwistMomentum
import CoelestisStatements.CondensedMatter.LSMTwistEnergy
import Mathlib

/-!
# CD-09 · Configuration-space spin exchange under the LSM twist

For an oriented nearest-neighbour exchange, the down spin moves one site
forward. At the last bond the exponent drops by the chain length minus
one, giving the same phase when the twist is periodic. This identifies
the actual configuration-space phase of a hopping term and bounds the
oriented exchange expectations on a normalized wavefunction.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

theorem lsm_exchange_phase_forward {n : ℕ} (z : ℂ) (hper : z ^ (n + 1) = 1)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (hnext : j.val = i.val + 1 ∨ (i.val = n ∧ j.val = 0))
    (σ τ : Fin (n + 1) → Bool) (hσi : σ i = true) (hσj : σ j = false)
    (hτi : τ i = false) (hτj : τ j = true)
    (hrest : ∀ k, k ≠ i → k ≠ j → τ k = σ k) :
    lsmTwistPhase z τ = z * lsmTwistPhase z σ := by
  sorry

noncomputable def lsmOrientedHopping {ι : Type*} (ψ : ι → ℂ) (e : ι ≃ ι)
    (S : Finset ι) : ℂ :=
  ∑ x ∈ S, star (ψ x) * ψ (e x)

theorem lsm_oriented_hopping_bound {ι : Type*} [Fintype ι]
    (ψ : ι → ℂ) (e : ι ≃ ι) (S : Finset ι)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ‖lsmOrientedHopping ψ e S‖ ≤ 1 := by
  sorry

theorem lsm_twist_energy_normalized_exchange {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 0 < N) (ψ : ι → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (e : Fin N → (ι ≃ ι)) (S : Fin N → Finset ι) :
    let E := fun θ : ℝ => ∑ j : Fin N,
      (Complex.exp ((θ : ℂ) * Complex.I) * lsmOrientedHopping ψ (e j) (S j)).re
    let θ := 2 * Real.pi / N
    min (E θ) (E (-θ)) - E 0 ≤ 2 * Real.pi ^ 2 / N := by
  sorry

theorem lsm_oriented_hopping_abs_re_le_one {ι : Type*} [Fintype ι]
    (ψ : ι → ℂ) (e : ι ≃ ι) (S : Finset ι)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    |(lsmOrientedHopping ψ e S).re| ≤ 1 := by
  sorry

end Coelestis.CondensedMatter
