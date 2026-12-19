import Mathlib

/-!
# TH-33 · Law of mass action from Gibbs minimization (statement)

**Theory.** A closed ideal mixture of species `i : ι` held at fixed temperature and standard
pressure reaches chemical equilibrium where its Gibbs energy is smallest among all compositions
with the same amount of every element. At such a minimum the chemical potentials balance along
every reaction, `Σ ν_i μ_i = 0`, which is the law of mass action
`Π x_i^{ν_i} = exp(−Δ_rG°/RT)` with `Δ_rG° = Σ ν_i μ_i°`.

**Chosen version.** Finite-dimensional, ideal mixture, mole-fraction activities:
* amounts `n : ι → ℝ`, total `N = Σ n_i`, mole fractions `x_i = n_i / N`;
* chemical potentials `μ_i(n) = μ_i° + RT ln x_i` (the `RT` product is one real parameter);
* Gibbs energy `G(n) = Σ n_i μ_i(n) = Σ n_i (μ_i° + RT ln(n_i / N))`;
* element conservation `A n = b` with an element–species matrix `A : Matrix κ ι ℝ`, written
  entrywise as `Σ_i A k i * n i = b k`; the feasible set is the strictly positive part of this
  fibre (`PositiveFeasible`); a reaction vector is any `ν` with `A ν = 0` (`IsReactionVector`).

**Results.**
* `idealMix_stationary_of_isMinOn`: at a minimizer of `G` over the positive fibre,
  `Σ ν_i μ_i(n) = 0` for every `ν ∈ ker A`.
* `idealMix_massAction_of_isMinOn`: for `RT > 0` this is `Π x_i^{ν_i} = exp(−Σ ν_i μ_i° / RT)`
  (real exponents, `Real.rpow`).
* `idealMix_isMinOn_of_stationary`: conversely, for `RT ≥ 0` every positive feasible point
  satisfying the balance condition is a global minimizer (convexity on the fibre).
* `idealMix_minimizer_unique`: for `RT > 0` and `b ≠ 0` two positive minimizers coincide
  (strict convexity of `G` on the fibre, modulo rays, which `b ≠ 0` excludes).
* `idealMix_exists_isMinOn`, `idealMix_existsUnique_minimizer`: if the atom counts are
  nonnegative, every species contains at least one atom and a positive feasible composition
  exists, then a positive minimizer exists (and is unique when `b ≠ 0`).

**Assumptions as hypotheses.** `RT > 0` (positive temperature), nonnegative atom counts
`hAtomsNonneg`, every species contains an element `hEachSpeciesHasAtom`, positive feasibility,
`b ≠ 0` for uniqueness.

**Not covered.** Non-ideal activities (activity coefficients), pressure dependence and gas/solution
standard-state conversions (`μ_i°` is taken at the reference pressure), several phases, minimizers on
the boundary of the orthant when no positive feasible point exists, the statistical-mechanical
expression of `K` (SM-101), temperature dependence of `K` (TH-18), and kinetics (KN-01, KN-04).

Catalogue: proposed TH-33 (direction 18); links TH-18 (definition of `K` from `Δ_rG°`) to the
kinetic law of mass action and Wegscheider conditions (KN-01, KN-04).
-/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Total amount `N = Σ_i n_i` of a mixture. -/
def idealMixTotal (n : ι → ℝ) : ℝ := ∑ i, n i

/-- Mole fraction `x_i = n_i / N`. -/
noncomputable def idealMixFraction (n : ι → ℝ) (i : ι) : ℝ := n i / idealMixTotal n

/-- Ideal-mixture chemical potential `μ_i = μ_i° + RT ln x_i`. -/
noncomputable def idealMixChemPot (μ0 : ι → ℝ) (RT : ℝ) (n : ι → ℝ) (i : ι) : ℝ :=
  μ0 i + RT * Real.log (idealMixFraction n i)

/-- Gibbs energy of an ideal mixture, `G(n) = Σ_i n_i μ_i(n)`. -/
noncomputable def idealMixGibbs (μ0 : ι → ℝ) (RT : ℝ) (n : ι → ℝ) : ℝ :=
  ∑ i, n i * idealMixChemPot μ0 RT n i

/-- Strictly positive amounts satisfying element conservation `A n = b`. -/
def PositiveFeasible (A : Matrix κ ι ℝ) (b : κ → ℝ) (n : ι → ℝ) : Prop :=
  (∀ i, 0 < n i) ∧ ∀ k, ∑ i, A k i * n i = b k

/-- A reaction (stoichiometric) vector: `A ν = 0`, i.e. the reaction conserves every element. -/
def IsReactionVector (A : Matrix κ ι ℝ) (ν : ι → ℝ) : Prop :=
  ∀ k, ∑ i, A k i * ν i = 0

/-- First-order condition: at a positive minimizer of the Gibbs energy on the element fibre,
the chemical potentials balance along every reaction vector. -/
theorem idealMix_stationary_of_isMinOn (μ0 : ι → ℝ) (RT : ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    {n : ι → ℝ} (hFeas : PositiveFeasible A b n)
    (hMin : IsMinOn (idealMixGibbs μ0 RT) {m | PositiveFeasible A b m} n)
    {ν : ι → ℝ} (hReact : IsReactionVector A ν) :
    ∑ i, ν i * idealMixChemPot μ0 RT n i = 0 := by
  sorry

/-- **Law of mass action.** At a positive Gibbs minimizer,
`Π x_i^{ν_i} = exp(−Δ_rG°/RT)` with `Δ_rG° = Σ ν_i μ_i°`, for every reaction vector `ν`. -/
theorem idealMix_massAction_of_isMinOn (μ0 : ι → ℝ) {RT : ℝ} (hRT : 0 < RT)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) {n : ι → ℝ} (hFeas : PositiveFeasible A b n)
    (hMin : IsMinOn (idealMixGibbs μ0 RT) {m | PositiveFeasible A b m} n)
    {ν : ι → ℝ} (hReact : IsReactionVector A ν) :
    ∏ i, idealMixFraction n i ^ ν i = Real.exp (-(∑ i, ν i * μ0 i) / RT) := by
  sorry

/-- Sufficiency: a positive feasible composition with balanced chemical potentials minimizes
the Gibbs energy over the positive element fibre. -/
theorem idealMix_isMinOn_of_stationary (μ0 : ι → ℝ) {RT : ℝ} (hRT : 0 ≤ RT)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) {n : ι → ℝ} (hFeas : PositiveFeasible A b n)
    (hStat : ∀ ν, IsReactionVector A ν → ∑ i, ν i * idealMixChemPot μ0 RT n i = 0) :
    IsMinOn (idealMixGibbs μ0 RT) {m | PositiveFeasible A b m} n := by
  sorry

/-- Uniqueness of the positive Gibbs minimizer for nonzero element totals. -/
theorem idealMix_minimizer_unique (μ0 : ι → ℝ) {RT : ℝ} (hRT : 0 < RT)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (hb : b ≠ 0) {n m : ι → ℝ}
    (hFeasN : PositiveFeasible A b n) (hFeasM : PositiveFeasible A b m)
    (hMinN : IsMinOn (idealMixGibbs μ0 RT) {x | PositiveFeasible A b x} n)
    (hMinM : IsMinOn (idealMixGibbs μ0 RT) {x | PositiveFeasible A b x} m) :
    m = n := by
  sorry

/-- Existence of a positive Gibbs minimizer when atom counts are nonnegative, every species
contains an element, and a positive feasible composition exists. -/
theorem idealMix_exists_isMinOn (μ0 : ι → ℝ) {RT : ℝ} (hRT : 0 < RT)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (hAtomsNonneg : ∀ k i, 0 ≤ A k i)
    (hEachSpeciesHasAtom : ∀ i, ∃ k, 0 < A k i)
    (hFeasible : ∃ p, PositiveFeasible A b p) :
    ∃ n, PositiveFeasible A b n ∧ IsMinOn (idealMixGibbs μ0 RT) {m | PositiveFeasible A b m} n := by
  sorry

/-- Existence and uniqueness of the positive equilibrium composition. -/
theorem idealMix_existsUnique_minimizer (μ0 : ι → ℝ) {RT : ℝ} (hRT : 0 < RT)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (hb : b ≠ 0) (hAtomsNonneg : ∀ k i, 0 ≤ A k i)
    (hEachSpeciesHasAtom : ∀ i, ∃ k, 0 < A k i)
    (hFeasible : ∃ p, PositiveFeasible A b p) :
    ∃! n, PositiveFeasible A b n ∧
      IsMinOn (idealMixGibbs μ0 RT) {m | PositiveFeasible A b m} n := by
  sorry

end Coelestis.Thermodynamics
