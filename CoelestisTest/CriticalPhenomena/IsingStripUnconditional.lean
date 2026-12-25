import Coelestis.CriticalPhenomena.IsingStripUnconditional

/-! Tests for the existence of the Ising strip pressure (CP-05). -/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.CriticalPhenomena

open CondensedMatter (IsingModel)

/-- Known answer: on the `1 × 1` torus the single spin is its own horizontal and
vertical neighbour, so each of the two configurations has weight `exp (2K)`. -/
example (K : ℝ) : isingTorusPartition 0 0 K = 2 * Real.exp (2 * K) := by
  unfold isingTorusPartition
  rw [Finset.sum_congr rfl (g := fun _ => Real.exp (2 * K))]
  · simp
  · intro σ _
    have hSpin : IsingModel.spin (σ 0 0) * IsingModel.spin (σ 0 0) = 1 := by
      cases σ 0 0 <;> norm_num [IsingModel.spin]
    have hLast : (Fin.lastCases 0 Fin.succ (0 : Fin (0 + 1)) : Fin (0 + 1)) = 0 :=
      Fin.fin_one_eq_zero _
    simp [Finset.univ_unique, hLast, hSpin]
    ring

/-- Known answer: at zero coupling the partition function of the `2 × 1` torus
counts its `2² = 4` configurations. -/
example : isingTorusPartition 1 0 0 = 4 := by
  simp [isingTorusPartition]

/-- Witness at nonzero coupling `K = 1/2`, width `2`: the strip pressure exists. -/
example : ∃ p : ℝ,
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition 1 h (1 / 2)) / ((h : ℝ) + 1) /
      ((1 : ℕ) + 1 : ℝ)) atTop (𝓝 p) :=
  ising_strip_pressure_exists 1 (1 / 2)

/-- Consistency: at zero coupling every limit provided by the existence theorem is
the zero-coupling value `log 2`, for width `3`. -/
example (p : ℝ)
    (hp : Tendsto (fun h : ℕ => Real.log (isingTorusPartition 2 h 0) / ((h : ℝ) + 1) /
      ((2 : ℕ) + 1 : ℝ)) atTop (𝓝 p)) : p = Real.log 2 :=
  tendsto_nhds_unique hp (ising_strip_pressure_zero_coupling 2)

end Coelestis.CriticalPhenomena
