import CoelestisStatements.Thermodynamics.FiniteGibbsEntropyLimit
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# TH-23 · Third law: Nernst's entropy-difference limit and unattainability with a finite bath

**Theory.** The qualitative third law of thermodynamics has two parts. Nernst's heat theorem:
the entropy difference between two systems (or two states of one system) tends to zero as the
temperature tends to zero. Unattainability: a system cannot be cooled to absolute zero, here by
one joint unitary operation with a finite bath.

**Version (reading fixed by the project owner on 2026-12-18).** The qualitative third law:
Nernst's entropy-difference limit together with the unattainability of zero temperature with a
finite bath. The Masanes–Oppenheim quantitative resource and time scaling is a separate version
and is not covered.

**Setting and assumptions.** Units with `k_B = 1`.
* *Nernst part* (from TH-32.1). Two finite spectra `H₁ : κ₁ → ℝ`, `H₂ : κ₂ → ℝ`, energies
  nonnegative with ground energy `0`, and equal ground degeneracies. The Gibbs entropies
  `finiteGibbsEntropy H β` at inverse temperature `β` have difference tending to `0` as
  `β → ∞`.
* *Unattainability part* (new here; generalizes TH-31 from a two-level target to any finite
  target). A target with finitely many levels of energies `ε : σ → ℝ`, all `≤ εmax`, and a
  nonempty finite bath with energies `E : ι → ℝ`, all `≤ Emax`, start in the joint Gibbs state
  `ρ = e^{-β(ε ⊕ E)}/Z` at `β > 0`. Any unitary `U` on the joint space is applied. The
  population of target level `s` afterwards is the `(s, s)` entry of the reduced state,
  `Σ_b (U ρ U†)_{(s,b),(s,b)}`. No assumption is made on `U` beyond unitarity.

**Results.**
* `thirdLaw_population_floor` (TH-23.1): every target level keeps population at least
  `|ι| e^{-β(εmax + Emax)}/Z > 0`, uniformly in `U`. In particular no excited level is ever
  emptied, so the target never reaches its ground space (zero temperature).
* `thirdLaw_temperature_bound` (TH-23.2): if the final target populations are Gibbs at a
  temperature `T > 0`, then for any levels `g`, `s` with `ε g < ε s`,
  `T ≥ (ε s - ε g)/(-log floor)`; the floor is independent of `U`, so `T` is bounded away
  from zero.
* `thirdLaw_qualitative` (TH-23.3): the combined statement, Nernst's limit and both
  unattainability conclusions.

**Proof sketch.** Nernst: `finite_gibbs_nernst` (TH-32.1). Unattainability: the diagonal of
`U ρ U†` is `Σ_x |U_{y x}|² ρ_x`; unitarity makes each row of `|U_{y x}|²` sum to one, and every
initial weight is at least `e^{-β(εmax + Emax)}`, so each of the `|ι|` rows `(s, b)` contributes
at least that much (the counting argument of TH-31). Temperature: a Gibbs probability satisfies
`p_s ≤ e^{-(ε s - ε g)/T} < 1`, so `log floor ≤ -(ε s - ε g)/T`.

**Not covered.** Work or volume resources, cooling time, infinite baths, repeated operations
with fresh baths (the Masanes–Oppenheim quantitative third law); the derivation of the
Gibbs-final-state assumption.

Catalogue id TH-23 (TH-23.1 to TH-23.3). Covering entries: TH-32 (TH-32.1) for the Nernst part,
TH-31 (two-level target) for the finite-bath unattainability, generalized here.
-/

set_option autoImplicit false
open Filter Topology
open scoped BigOperators Matrix

namespace Coelestis.Thermodynamics

noncomputable section

variable {σ ι : Type*} [Fintype σ] [Fintype ι]

/-- Unnormalized joint Gibbs weight of target level `x.1` and bath state `x.2`. -/
def thirdLawWeight (β : ℝ) (ε : σ → ℝ) (E : ι → ℝ) (x : σ × ι) : ℝ :=
  Real.exp (-β * (ε x.1 + E x.2))

/-- Joint partition function. -/
def thirdLawPartition (β : ℝ) (ε : σ → ℝ) (E : ι → ℝ) : ℝ :=
  ∑ x : σ × ι, thirdLawWeight β ε E x

/-- Initial joint Gibbs density matrix, diagonal in the joint energy basis. -/
def thirdLawGibbs [DecidableEq σ] [DecidableEq ι] (β : ℝ) (ε : σ → ℝ) (E : ι → ℝ) : Matrix (σ × ι) (σ × ι) ℂ :=
  Matrix.diagonal fun x => ((thirdLawWeight β ε E x / thirdLawPartition β ε E : ℝ) : ℂ)

/-- Population of target level `s` after the joint unitary `U`: the `(s, s)` entry of the
reduced target state of `U ρ U†`. -/
def thirdLawTargetPopulation [DecidableEq σ] [DecidableEq ι] (β : ℝ) (ε : σ → ℝ) (E : ι → ℝ)
    (U : Matrix (σ × ι) (σ × ι) ℂ) (s : σ) : ℝ :=
  (∑ b : ι, (U * thirdLawGibbs β ε E * Uᴴ) (s, b) (s, b)).re

/-- Population floor `|ι| e^{-β(εmax + Emax)}/Z`. -/
def thirdLawFloor (β : ℝ) (ε : σ → ℝ) (E : ι → ℝ) (εmax Emax : ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * Real.exp (-β * (εmax + Emax)) / thirdLawPartition β ε E

/-- **(TH-23.1) Population floor: no joint unitary empties a target level.** A finite target
and a nonempty finite bath start in the joint Gibbs state at `β > 0`. After any joint unitary,
every target level `s` has population at least `|ι| e^{-β(εmax + Emax)}/Z > 0`. -/
theorem thirdLaw_population_floor [DecidableEq σ] [DecidableEq ι] [Nonempty ι]
    {β εmax Emax : ℝ} (ε : σ → ℝ) (E : ι → ℝ) (hBeta : 0 < β)
    (hTarget : ∀ s, ε s ≤ εmax) (hBath : ∀ b, E b ≤ Emax)
    (U : Matrix (σ × ι) (σ × ι) ℂ) (hUnitary : U ∈ Matrix.unitaryGroup (σ × ι) ℂ) (s : σ) :
    0 < thirdLawFloor β ε E εmax Emax ∧
      thirdLawFloor β ε E εmax Emax ≤ thirdLawTargetPopulation β ε E U s := by
  sorry

/-- **(TH-23.2) Temperature lower bound.** Under the hypotheses of TH-23.1, if after the joint
unitary the target populations are Gibbs at a temperature `T > 0` (inverse temperature `1/T`),
then for any two levels with `ε g < ε s`, `T ≥ (ε s - ε g)/(-log floor)`, a bound independent
of the unitary. -/
theorem thirdLaw_temperature_bound [DecidableEq σ] [DecidableEq ι] [Nonempty ι]
    {β εmax Emax T : ℝ} (ε : σ → ℝ) (E : ι → ℝ) (hBeta : 0 < β)
    (hTarget : ∀ s, ε s ≤ εmax) (hBath : ∀ b, E b ≤ Emax)
    (U : Matrix (σ × ι) (σ × ι) ℂ) (hUnitary : U ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hTemperature : 0 < T)
    (hGibbs : ∀ s, thirdLawTargetPopulation β ε E U s = finiteGibbsProbability ε (1 / T) s)
    (g s : σ) (hGap : ε g < ε s) :
    (ε s - ε g) / (-Real.log (thirdLawFloor β ε E εmax Emax)) ≤ T := by
  sorry

/-- **(TH-23.3) Qualitative third law.** (i) Nernst: for two finite spectra with nonnegative
energies, ground energy `0` and equal ground degeneracy, the Gibbs entropy difference tends to
`0` as `β → ∞`. (ii) Unattainability with a finite bath: for a finite target and a nonempty
finite bath in a joint Gibbs state at `β > 0`, every joint unitary leaves every target level
with population at least a positive floor independent of the unitary, and (iii) if the final
target populations are Gibbs at `T > 0`, then `T ≥ (ε s - ε g)/(-log floor)` whenever
`ε g < ε s`. -/
theorem thirdLaw_qualitative {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq σ] [DecidableEq ι] [Nonempty ι]
    (H₁ : κ₁ → ℝ) (H₂ : κ₂ → ℝ) (hH₁ : ∀ i, 0 ≤ H₁ i) (hH₂ : ∀ j, 0 ≤ H₂ j)
    (hGround₁ : ∃ i, H₁ i = 0) (hGround₂ : ∃ j, H₂ j = 0)
    (hDegeneracy : (Finset.univ.filter (fun i => H₁ i = 0)).card =
      (Finset.univ.filter (fun j => H₂ j = 0)).card)
    {β εmax Emax : ℝ} (ε : σ → ℝ) (E : ι → ℝ) (hBeta : 0 < β)
    (hTarget : ∀ s, ε s ≤ εmax) (hBath : ∀ b, E b ≤ Emax) :
    Tendsto (fun β' => finiteGibbsEntropy H₁ β' - finiteGibbsEntropy H₂ β') atTop (𝓝 0) ∧
      (∀ U ∈ Matrix.unitaryGroup (σ × ι) ℂ, ∀ s,
        0 < thirdLawFloor β ε E εmax Emax ∧
          thirdLawFloor β ε E εmax Emax ≤ thirdLawTargetPopulation β ε E U s) ∧
      (∀ U ∈ Matrix.unitaryGroup (σ × ι) ℂ, ∀ T, 0 < T →
        (∀ s, thirdLawTargetPopulation β ε E U s = finiteGibbsProbability ε (1 / T) s) →
        ∀ g s, ε g < ε s →
          (ε s - ε g) / (-Real.log (thirdLawFloor β ε E εmax Emax)) ≤ T) := by
  sorry

end

end Coelestis.Thermodynamics
