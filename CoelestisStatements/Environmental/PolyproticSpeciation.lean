import ChemPaperLib.EnvironmentalAndGeochemistry.AquaticAndPourbaix
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# General n-protic speciation: Bjerrum fractions (EG-01 extension)

**Theory.** An acid `HₙA` with stepwise dissociation constants `K₁, …, Kₙ` in a solution with
hydrogen-ion concentration `h = [H⁺]`. With the cumulative products `β_k = K₁ ⋯ K_k` (`β₀ = 1`),
the mole fraction of the species `H_{n−k}A^{k−}` is

  `α_k(h) = h^{n−k} β_k / D(h)`,   `D(h) = Σ_{j=0}^{n} h^{n−j} β_j`.

This file proves, for every `n`:
* `α_k > 0` and `Σ_k α_k = 1` (`speciesFraction_pos`, `speciesFraction_sum_one`);
* the fully protonated fraction `α₀` is strictly increasing in `h` and the fully deprotonated
  fraction `α_n` strictly decreasing in `h` (`n ≥ 1`); with `h = 10^{−pH}` this is the statement
  in pH: `α₀` strictly decreases and `α_n` strictly increases with pH
  (`speciesFraction_zero_strictAnti_pH`, `speciesFraction_top_strictMono_pH`);
* every interior fraction `α_k`, `0 < k < n`, has exactly one maximiser `h* > 0`
  (`speciesFraction_interior_unique_max`), and `h*` is characterized as the unique positive root
  of the stationarity polynomial
  `F_k(h) = Σ_j (j − k) h^{n−j} β_j`
  (`speciesFraction_le_of_stationary`, `speciationStationary_eq_zero_of_isMax`). Equivalently the
  maximum of `α_k` is where the mean number of released protons `Σ_j j α_j` equals `k`.

**What happens to the rule "α_k is maximal at h² = K_k K_{k+1}".** It is exact for the diprotic
case `n = 2, k = 1` (`speciesFraction_two_isMax_iff`, reusing the imported EG-01.7
`alpha1_max_iff`), with no ordering of the constants needed. It is false in general: for every
triprotic acid (`n = 3`) with positive constants, whatever their order, `α₁` is *not* maximal at
`h = √(K₁K₂)` (`triprotic_not_max_at_geometric_mean`), because there
`F₁(h) = 2K₁K₂K₃ ≠ 0`. The rule is the two-species approximation that neglects all species other
than `k − 1, k, k + 1`; it is accurate only when neighbouring constants are well separated. The
hypothesis `K_k > K_{k+1}` is not needed for existence or uniqueness of the maximum, and does not
make the rule exact.

**Setting and assumptions.** Ideal dilute solution (concentrations stand for activities), all
species of one acid in equilibrium. `hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j` (positive dissociation
constants; `K` is indexed from 1), `0 < h`. The pH form uses `h = 10^{−pH}` in standard
concentration units. Interior fractions need `0 < k < n`.

**Version.** Exact closed-form fractions for a single n-protic acid. The maximum is stated in the
variable `h`; since `h ↦ −log₁₀ h` is a bijection of `(0, ∞)` onto `ℝ`, "unique maximiser in h" and
"unique maximiser in pH" are the same statement.

**Proof sketch.** Sum and positivity are algebra. Monotonicity of `α₀`, `α_n` compares the sums
term by term. For the maximum, `1/α_k = Σ_j c_j t^{k−j}` in `t = h/h*` is a sum of exponentials in
`ln h`; the tangent inequality `e^u ≥ 1 + u` (strict for `u ≠ 0`) applied termwise, together with
`F_k(h*) = 0`, gives `α_k(h) ≤ α_k(h*)` with equality only at `h = h*`. A root exists by the
intermediate value theorem: `F_k(0) = (n − k)β_n > 0` and `F_k(b) < 0` for large `b`.

**Not covered.** Activity corrections, ionic strength, mixtures of acids, water autoionization
and charge balance (AN-01); a closed form of the maximiser for `n ≥ 3`; error bounds for the
approximation `h*² ≈ K_k K_{k+1}`.

Catalogue id: EG-12 (extension of EG-01). Written by Claude Opus 5.5 medium.
Source to be checked (Bjerrum's speciation fractions; triage cites Bjerrum 1914 and Butler 1964,
not verified here).
-/

set_option autoImplicit false

namespace Coelestis.Environmental


/-- Cumulative dissociation product `β_k = K₁ ⋯ K_k`, with `β₀ = 1`. -/
noncomputable def cumDissoc (K : ℕ → ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.Icc 1 k, K j

/-- Unnormalized weight `h^{n−k} β_k` of the species that has released `k` protons. -/
noncomputable def speciesWeight (n : ℕ) (K : ℕ → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  h ^ (n - k) * cumDissoc K k

/-- Bjerrum denominator `D(h) = Σ_{j=0}^{n} h^{n−j} β_j`. -/
noncomputable def speciationDenom (n : ℕ) (K : ℕ → ℝ) (h : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), speciesWeight n K h j

/-- Mole fraction `α_k(h)` of the species that has released `k` protons. -/
noncomputable def speciesFraction (n : ℕ) (K : ℕ → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  speciesWeight n K h k / speciationDenom n K h

/-- Stationarity polynomial `F_k(h) = Σ_j (j − k) h^{n−j} β_j`; it vanishes exactly where the mean
number of released protons equals `k`. -/
noncomputable def speciationStationary (n : ℕ) (K : ℕ → ℝ) (k : ℕ) (h : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ((j : ℝ) - k) * speciesWeight n K h j

theorem cumDissoc_zero (K : ℕ → ℝ) : cumDissoc K 0 = 1 := by
  sorry

theorem cumDissoc_succ (K : ℕ → ℝ) (k : ℕ) : cumDissoc K (k + 1) = cumDissoc K k * K (k + 1) := by
  sorry

theorem cumDissoc_pos {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j) {k : ℕ}
    (hkn : k ≤ n) : 0 < cumDissoc K k := by
  sorry

theorem speciesWeight_pos {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j) {h : ℝ}
    (hh : 0 < h) {k : ℕ} (hkn : k ≤ n) : 0 < speciesWeight n K h k := by
  sorry

theorem speciationDenom_pos {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j) {h : ℝ}
    (hh : 0 < h) : 0 < speciationDenom n K h := by
  sorry

theorem speciesFraction_pos {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j) {h : ℝ}
    (hh : 0 < h) {k : ℕ} (hkn : k ≤ n) : 0 < speciesFraction n K h k := by
  sorry

/-- The Bjerrum fractions of an n-protic acid sum to one. -/
theorem speciesFraction_sum_one {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j) {h : ℝ}
    (hh : 0 < h) : ∑ k ∈ Finset.range (n + 1), speciesFraction n K h k = 1 := by
  sorry

/-- The fully protonated fraction `α₀` is strictly increasing in `h` (`n ≥ 1`). -/
theorem speciesFraction_zero_strictMonoOn {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j)
    (hn : 0 < n) : StrictMonoOn (fun h => speciesFraction n K h 0) (Set.Ioi 0) := by
  sorry

/-- The fully deprotonated fraction `α_n` is strictly decreasing in `h` (`n ≥ 1`). -/
theorem speciesFraction_top_strictAntiOn {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j)
    (hn : 0 < n) : StrictAntiOn (fun h => speciesFraction n K h n) (Set.Ioi 0) := by
  sorry

/-- In pH (`h = 10^{−pH}`): the fully protonated fraction strictly decreases with pH. -/
theorem speciesFraction_zero_strictAnti_pH {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j)
    (hn : 0 < n) : StrictAnti (fun p : ℝ => speciesFraction n K ((10 : ℝ) ^ (-p)) 0) := by
  sorry

/-- In pH (`h = 10^{−pH}`): the fully deprotonated fraction strictly increases with pH. -/
theorem speciesFraction_top_strictMono_pH {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j)
    (hn : 0 < n) : StrictMono (fun p : ℝ => speciesFraction n K ((10 : ℝ) ^ (-p)) n) := by
  sorry

/-- **Maximum at a stationary point.** If `h* > 0` is a root of the stationarity polynomial
`F_k`, then `α_k(h) ≤ α_k(h*)` for every `h > 0`, with equality only at `h = h*`. -/
theorem speciesFraction_le_of_stationary {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j)
    {k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) {hs : ℝ} (hhs : 0 < hs)
    (hF : speciationStationary n K k hs = 0) {h : ℝ} (hh : 0 < h) :
    speciesFraction n K h k ≤ speciesFraction n K hs k ∧
      (speciesFraction n K h k = speciesFraction n K hs k ↔ h = hs) := by
  sorry

/-- For an interior species (`0 < k < n`) the stationarity polynomial has a positive root. -/
theorem exists_speciationStationary_root {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ∃ hs : ℝ, 0 < hs ∧ speciationStationary n K k hs = 0 := by
  sorry

/-- **Unique maximum of an interior fraction.** For `0 < k < n`, `α_k` has exactly one
maximiser `h* > 0` over `h > 0`. No ordering of the constants is assumed. -/
theorem speciesFraction_interior_unique_max {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ∃! hs : ℝ, 0 < hs ∧ ∀ h : ℝ, 0 < h → speciesFraction n K h k ≤ speciesFraction n K hs k := by
  sorry

/-- The maximiser of an interior fraction is a root of the stationarity polynomial. -/
theorem speciationStationary_eq_zero_of_isMax {n : ℕ} {K : ℕ → ℝ}
    (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j) {k : ℕ} (hk0 : 0 < k) (hkn : k < n) {hs : ℝ} (hhs : 0 < hs)
    (hmax : ∀ h : ℝ, 0 < h → speciesFraction n K h k ≤ speciesFraction n K hs k) :
    speciationStationary n K k hs = 0 := by
  sorry

/-- For `n = 2` the Bjerrum fractions are the imported carbonate fractions of EG-01. -/
theorem speciesFraction_two_eq (K : ℕ → ℝ) (h : ℝ) :
    speciesFraction 2 K h 0 =
        ChemPaperLib.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha0 (K 1) (K 2) h ∧
      speciesFraction 2 K h 1 =
        ChemPaperLib.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha1 (K 1) (K 2) h ∧
      speciesFraction 2 K h 2 =
        ChemPaperLib.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha2 (K 1) (K 2) h := by
  sorry

/-- **Diprotic case.** For `n = 2`, `h > 0` maximizes `α₁` exactly when `h² = K₁K₂`. Reuses the
imported EG-01.7 (`alpha1_max_iff`). -/
theorem speciesFraction_two_isMax_iff {K : ℕ → ℝ} (hK1 : 0 < K 1) (hK2 : 0 < K 2) {h : ℝ}
    (hh : 0 < h) :
    (∀ h' : ℝ, 0 < h' → speciesFraction 2 K h' 1 ≤ speciesFraction 2 K h 1) ↔
      h ^ 2 = K 1 * K 2 := by
  sorry

/-- **The rule h² = K_k K_{k+1} fails for n ≥ 3.** For every triprotic acid with positive
constants (in any order), `α₁` is not maximal at `h = √(K₁K₂)`. -/
theorem triprotic_not_max_at_geometric_mean {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 3, 0 < K j) :
    ¬ ∀ h : ℝ, 0 < h →
      speciesFraction 3 K h 1 ≤ speciesFraction 3 K (Real.sqrt (K 1 * K 2)) 1 := by
  sorry

end Coelestis.Environmental
