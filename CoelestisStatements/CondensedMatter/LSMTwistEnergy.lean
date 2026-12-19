import Mathlib

/-!
# CD-09 · Opposite-twist energy estimate on a ring

For nearest-neighbor spin exchange, the real and imaginary parts of each
oriented hopping expectation are c and s, including the coupling. The
diagonal terms are unchanged by either twist. A uniform bound on |c| yields
an excitation estimate proportional to 1/N even when the spin current is
nonzero. Identifying these energies with orthogonal trial states of an
operator and the variational inequality are explicit inputs to the gap bound.
Averaging the two opposite twists cancels the current term.
-/

set_option autoImplicit false
namespace Coelestis.CondensedMatter
open scoped Topology

noncomputable def twistExchange {N : ℕ} (c s : Fin N → ℝ) (θ : ℝ) : ℝ :=
  ∑ j, (Real.cos θ * c j - Real.sin θ * s j)

/-- At least one direction of the fundamental twist costs at most 2π²B/N. -/
theorem lsm_min_twist_cost {N : ℕ} (hN : 0 < N) (c s : Fin N → ℝ) (B : ℝ)
    (hb : ∀ j, |c j| ≤ B) :
    let θ := 2 * Real.pi / N
    min (twistExchange c s θ) (twistExchange c s (-θ)) - twistExchange c s 0 ≤
      2 * Real.pi ^ 2 * B / N := by
  sorry

/-- A uniform positive lower gap is impossible along unbounded ring sizes
when both orthogonal trial-state variational bounds hold. -/
theorem lsm_gap_tendsto_zero (gap : ℕ → ℝ) (B : ℝ)
    (c s : ∀ N, Fin N → ℝ) (hb : ∀ N j, |c N j| ≤ B)
    (hg : ∀ N, 0 ≤ gap N)
    (hvar : ∀ N : ℕ, 0 < N → ∀ θ : ℝ, |θ| = 2 * Real.pi / N →
      gap N ≤ twistExchange (c N) (s N) θ - twistExchange (c N) (s N) 0) :
    Filter.Tendsto gap Filter.atTop (𝓝 0) := by
  sorry

end Coelestis.CondensedMatter
