import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.PSeries

/-!
# SS-07 · Madelung constant of the one-dimensional ionic chain (statement)

**Theory.** The electrostatic energy of an ion in an ionic crystal is written
`E = -α k q² / a`, where `a` is the nearest-neighbour distance, `q` the ionic charge, `k` the
Coulomb constant (`1/(4πε₀)` in SI units, `1` in Gaussian units) and `α` the Madelung constant, a
pure number fixed by the crystal structure. `α` is a lattice sum of `±1/(distance in units of a)`
over all other ions. Even in one dimension this sum converges only conditionally, so the value
depends on the order of summation and that order is part of the statement.

**Setting.** An infinite straight chain of point ions at positions `j a`, `j ∈ ℤ`, with alternating
charges `(-1)^|j| q`: the reference ion at `j = 0` has charge `+q`, its two nearest neighbours `-q`,
and so on. The contribution of ion `j ≠ 0` to the Madelung sum is `(-1)^(|j|+1) / |j|`
(`chainMadelungTerm`). **Summation order:** symmetric neutral shells, the ions with `0 < |j| ≤ N`
summed for each `N` (`chainMadelungPartialSum N`), and `N → ∞`. Each step adds the two ions at
distance `N a`, so the shells are taken in order of increasing distance from the reference ion.

**Results.**
* `alternating_harmonic_tendsto_log_two` (SS-07.1): the partial sums of
  `1 - 1/2 + 1/3 - …`, in their natural order, tend to `log 2`.
* `chain_madelung_tendsto` (SS-07.2): `chainMadelungPartialSum N → 2 log 2`, i.e. the Madelung
  constant of the chain is `α = 2 log 2 ≈ 1.386`.
* `chain_reference_energy_tendsto` (SS-07.3): the Coulomb energy of the reference ion with all
  ions in the shells `|j| ≤ N`, `Σ k q (−1)^|j| q / (|j| a)`, tends to `-2 log 2 · k q² / a`.
* `chain_madelung_not_summable` (SS-07.4): the lattice sum over `ℤ \ {0}` is not unconditionally
  summable (`¬ Summable`), so a summation order must be fixed: the value is not independent of it.

**Not covered here.** Three-dimensional Madelung constants (NaCl, CsCl, …), Ewald summation (MD-09),
which defines them; the dependence of the value on other summation orders (Riemann rearrangement)
beyond the failure of unconditional summability; finite chains and surface terms; repulsion and
the Born–Landé lattice energy.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SolidState/MadelungChain.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id SS-07
(propositions SS-07.1–SS-07.4).
-/

namespace Coelestis.SolidState

open Filter Topology Finset

/-- Contribution `(-1)^(|j|+1) / |j|` of the ion at site `j ≠ 0` of the alternating chain to the
Madelung constant of the reference ion at site `0` (distances in units of the spacing `a`). -/
noncomputable def chainMadelungTerm (j : ℤ) : ℝ :=
  (-1 : ℝ) ^ (j.natAbs + 1) / (j.natAbs : ℝ)

/-- Madelung partial sum over the symmetric shells `0 < |j| ≤ N` around the reference ion. -/
noncomputable def chainMadelungPartialSum (N : ℕ) : ℝ :=
  ∑ j ∈ (Icc (-(N : ℤ)) N).erase 0, chainMadelungTerm j

/-- Coulomb energy `Σ k q_0 q_j / r_j` of the reference ion (charge `q`) with the ions
`0 < |j| ≤ N` of the alternating chain (charges `(-1)^|j| q`, distances `|j| a`); `k` is the
Coulomb constant. -/
noncomputable def chainReferenceEnergy (k q a : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ (Icc (-(N : ℤ)) N).erase 0, k * q * ((-1 : ℝ) ^ j.natAbs * q) / (j.natAbs * a)

/-- **Alternating harmonic series.** `1 - 1/2 + 1/3 - 1/4 + … = log 2`, summed in the natural
order (partial sums of the first `N` terms). -/
theorem alternating_harmonic_tendsto_log_two :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, (-1 : ℝ) ^ n / (n + 1)) atTop (𝓝 (Real.log 2)) := by
  sorry

/-- **Madelung constant of the one-dimensional ionic chain.** Summed over symmetric shells
`0 < |j| ≤ N` of increasing distance, the Madelung sum of the alternating chain tends to
`α = 2 log 2`. -/
theorem chain_madelung_tendsto :
    Tendsto chainMadelungPartialSum atTop (𝓝 (2 * Real.log 2)) := by
  sorry

/-- **Energy of an ion in the chain.** With charges `±q` alternating at spacing `a > 0`, the
Coulomb energy of the reference ion, summed over symmetric shells, tends to
`-α k q² / a` with `α = 2 log 2`. -/
theorem chain_reference_energy_tendsto (k q a : ℝ) (ha : 0 < a) :
    Tendsto (chainReferenceEnergy k q a) atTop
      (𝓝 (-(2 * Real.log 2) * k * q ^ 2 / a)) := by
  sorry

/-- **The lattice sum is conditionally convergent.** The Madelung terms of the chain over all
sites `j ≠ 0` are not unconditionally summable, so the Madelung constant depends on a chosen
summation order. -/
theorem chain_madelung_not_summable :
    ¬ Summable (fun j : {j : ℤ // j ≠ 0} => chainMadelungTerm j) := by
  sorry

end Coelestis.SolidState
