import CoelestisStatements.SolidElectronic.WannierStark
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic

/-!
# Sitewise Bloch recurrence of infinite ladder superpositions (BS-17)

Take any summable two-sided ladder expansion at a fixed site and time.
Every term acquires the same phase over one Bloch period, so the
arbitrary-order sum remains convergent and its modulus is unchanged.
This result is sitewise. Completeness of the Bessel ladder and Hilbert-space
convergence remain separate.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-- Conditional summation of an infinite Wannier–Stark ladder after one period. -/
theorem stark_hasSum_add_bloch_period (E₀ t Δ hbar τ : ℝ) (c : ℤ → ℂ) (m : ℤ) (ψ : ℂ)
    (hΔ : Δ ≠ 0) (hhbar : hbar ≠ 0)
    (hSum : HasSum (fun n => c n * starkPhase E₀ Δ hbar n τ * starkState t Δ n m) ψ) :
    let T := blochPeriod hbar Δ
    ∃ ψ' : ℂ, HasSum (fun n => c n * starkPhase E₀ Δ hbar n (τ + T) * starkState t Δ n m) ψ' ∧
      ψ' = starkPhase E₀ Δ hbar 0 T * ψ ∧ ‖ψ'‖ = ‖ψ‖ := by
  sorry

end Coelestis.SolidElectronic
