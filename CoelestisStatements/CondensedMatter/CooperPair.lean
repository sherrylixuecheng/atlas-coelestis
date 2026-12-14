import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CD-05 · Cooper instability (statement)

**Theory.** Cooper (1956): two electrons added just above a filled Fermi sea, with an attraction
between them however weak, form a bound state whose energy lies below `2E_F`. The filled sea
blocks the states below `E_F`, so the pair can only use states above it; with a constant density
of states this makes the binding integral diverge logarithmically as `E → 0⁻`, and a bound
state appears for every attraction strength `V > 0`. This is the instability of the normal Fermi
liquid that BCS theory (CD-06) resolves.

**Setting and assumptions.** The pair has zero total momentum and its wavefunction is
`Σ_k g_k e^{ik·(r₁−r₂)}` over states with `E_F < ε_k < E_F + ħω_D`. Energies are measured from the
Fermi level: `ξ = ε_k − E_F` for one electron, `E` = pair energy minus `2E_F`. The model
interaction is a constant attraction `−V` (`V > 0`) between all pairs of states in the shell
`0 ≤ ξ ≤ ħω_D` and zero outside. The density of states is taken constant, `N₀`, on that shell.
Under these assumptions the Schrödinger equation for `g_k` reduces to the self-consistency
condition
`1 = V Σ_k 1/(2ξ_k − E) = N₀ V ∫₀^{ħω_D} dξ / (2ξ − E)`.
In Lean the cutoff energy `ħω_D` is the real number `ωD`, the integral is `cooperIntegral ωD E`,
and the positivity of `N₀`, `V`, `ħω_D` and the condition `E < 0` (a bound state) are explicit
hypotheses.

**Statements.**
* `cooperIntegral_eq`: for `ħω_D ≥ 0` and `E < 0`,
  `∫₀^{ħω_D} dξ/(2ξ − E) = ½ log((2ħω_D − E)/(−E))`.
* `cooperEnergy_neg`: the energy `E = −2ħω_D / (e^{2/(N₀V)} − 1)` is negative.
* `cooper_bound_pair`: that `E` solves the pair equation `N₀ V ∫₀^{ħω_D} dξ/(2ξ − E) = 1`.
* `cooper_eq_cooperEnergy`: every negative solution of the pair equation equals that `E`.
* `cooper_instability`: for every `V > 0` the pair equation has exactly one solution `E < 0`.

**Not covered here.** The reduction from the two-electron Schrödinger equation to the pair
equation (the separable interaction, the Pauli blocking of states below `E_F`, the replacement of
`Σ_k` by `N₀ ∫ dξ`) is the modelling step above, not a Lean theorem. Energy-dependent density of
states, pairs with nonzero total momentum, the weak-coupling form `E ≈ −2ħω_D e^{−2/(N₀V)}` as a
limit statement, the many-pair (BCS) problem and the gap equation (CD-06) are not treated.
The convention for `N₀` (per spin, so that `E = −2ħω_D/(e^{2/(N₀V)} − 1)`) follows the usual
textbook form of Cooper's result; Cooper's paper writes the same equation with his own symbols.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/CondensedMatter/CooperPair.lean` under the same names.
-/

namespace Coelestis.CondensedMatter

/-- Cooper's pair integral `∫₀^{ħω_D} dξ / (2ξ − E)`: the sum `Σ_k 1/(2ξ_k − E)` over pair states
in the shell `0 ≤ ξ ≤ ħω_D` above the Fermi level, divided by the constant density of states `N₀`.
Here `ωD` stands for the energy `ħω_D` and `E` is the pair energy measured from `2E_F`. -/
noncomputable def cooperIntegral (ωD E : ℝ) : ℝ := ∫ ξ in (0 : ℝ)..ωD, 1 / (2 * ξ - E)

/-- Cooper's bound-pair energy `E = −2ħω_D / (e^{2/(N₀V)} − 1)`, measured from `2E_F`. -/
noncomputable def cooperEnergy (N₀ V ωD : ℝ) : ℝ := -2 * ωD / (Real.exp (2 / (N₀ * V)) - 1)

/-- The pair integral in closed form: for `ħω_D ≥ 0` and a bound-state energy `E < 0`,
`∫₀^{ħω_D} dξ/(2ξ − E) = ½ log((2ħω_D − E)/(−E))`. -/
theorem cooperIntegral_eq {ωD E : ℝ} (hω : 0 ≤ ωD) (hE : E < 0) :
    cooperIntegral ωD E = Real.log ((2 * ωD - E) / (-E)) / 2 := by
  sorry

/-- For `N₀ > 0`, `V > 0`, `ħω_D > 0` Cooper's energy lies below `2E_F`. -/
theorem cooperEnergy_neg {N₀ V ωD : ℝ} (hN : 0 < N₀) (hV : 0 < V) (hω : 0 < ωD) :
    cooperEnergy N₀ V ωD < 0 := by
  sorry

/-- Cooper's energy solves the bound-pair equation `N₀ V ∫₀^{ħω_D} dξ/(2ξ − E) = 1`. -/
theorem cooper_bound_pair {N₀ V ωD : ℝ} (hN : 0 < N₀) (hV : 0 < V) (hω : 0 < ωD) :
    N₀ * V * cooperIntegral ωD (cooperEnergy N₀ V ωD) = 1 := by
  sorry

/-- Every bound-state solution `E < 0` of the pair equation is Cooper's energy
`−2ħω_D / (e^{2/(N₀V)} − 1)`. -/
theorem cooper_eq_cooperEnergy {N₀ V ωD E : ℝ} (hN : 0 < N₀) (hV : 0 < V) (hω : 0 < ωD)
    (hE : E < 0) (hpair : N₀ * V * cooperIntegral ωD E = 1) :
    E = cooperEnergy N₀ V ωD := by
  sorry

/-- **Cooper instability.** With constant density of states `N₀ > 0` on the shell
`[0, ħω_D]`, `ħω_D > 0`, an attraction `−V` of any strength `V > 0` gives exactly one bound pair
energy `E < 0` solving `N₀ V ∫₀^{ħω_D} dξ/(2ξ − E) = 1`. -/
theorem cooper_instability {N₀ ωD : ℝ} (hN : 0 < N₀) (hω : 0 < ωD) :
    ∀ V : ℝ, 0 < V → ∃! E : ℝ, E < 0 ∧ N₀ * V * cooperIntegral ωD E = 1 := by
  sorry

end Coelestis.CondensedMatter
