import CoelestisStatements.Thermodynamics.FiniteGibbsEntropyLimit
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Partial
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exp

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

-- ==== appended: R-POOL-5 (Claude Opus 5.5 medium, 2026-12-25) ====
/-! Appended at registration (2026-12-25 round) from the module `CoelestisStatements.Thermodynamics.ThirdLawFreshBaths`. -/
section

/-!
# TH-23 · Unattainability with repeated fresh finite baths: a minimum-eigenvalue floor

**Theory.** The unattainability part of the third law: a finite-dimensional system cannot be
cooled to absolute zero (a state with an empty excited sector, i.e. a singular density matrix
supported on the ground space) by any finite number of operations, each of which couples the
system to a fresh finite bath by an arbitrary joint unitary and then discards the bath.

**Version.** Finite system, finitely many steps, each step with its own finite bath (the bath
dimensions and states may differ from step to step), fresh baths uncorrelated with the system,
arbitrary joint unitaries. The quantity controlled is the minimum eigenvalue of the system's
density matrix, expressed as the Loewner floor `ρ ≥ m • 1`. This extends TH-23.1 (one joint
unitary, populations of the diagonal) to repeated operations and to the full spectrum.

**Setting and assumptions.**
* System index type `σ` (finite); bath of step `k` indexed by a finite type `ι k`.
* Initial system state `ρ 0` with `ρ 0 - m₀ • 1` positive semidefinite, `m₀ ≥ 0`.
* Bath state `γ k` of step `k` with `γ k - g k • 1` positive semidefinite, `g k ≥ 0`.
  For a Gibbs bath (`bathGibbs β E`, `β ≥ 0`, energies `E ≤ Emax`) such a `g` is
  `exp(-β Emax)/Z` (`bathGibbs_floor`).
* Step map `ρ (k+1) = Tr_B (U k (ρ k ⊗ γ k) U kᴴ)` with `U k` unitary on the joint space;
  `Tr_B` is Tau Ceti's `Matrix.partialTraceRight`.

**Results.**
* `fresh_bath_floor_step`: one step maps the floor `m` to `m · |ι| · g`.
* `fresh_baths_floor`: after `n` steps, `ρ n ≥ (m₀ ∏_{k<n} |ι k| g k) • 1`.
* `eigenvalues_ge_of_floor`: a Loewner floor bounds every eigenvalue of a Hermitian matrix.
* `fresh_gibbs_baths_min_eigenvalue`: with Gibbs baths and a positive initial floor, every
  eigenvalue of `ρ n` is at least `m₀ ∏_{k<n} |ι k| exp(-β_k Emax_k)/Z_k > 0`; in particular
  `ρ n` is never singular, so no finite sequence of such operations reaches the ground space.

**Proof sketch.** `ρ ⊗ γ - m g 1 = (ρ - m1) ⊗ (γ - g1) + g (ρ - m1) ⊗ 1 + m 1 ⊗ (γ - g1)` is a
sum of Kronecker products of positive semidefinite matrices; unitary conjugation preserves the
floor because `U Uᴴ = 1`; the partial trace preserves positivity and sends `1` to `|ι| • 1`.

**Not covered.** Infinitely many steps (the floor tends to zero, and the quantitative rate is
the Masanes–Oppenheim third law, TH-35); infinite-dimensional baths; correlated or reused baths;
non-unitary (general CPTP) steps; work cost.

Catalogue id TH-23 (proposed TH-23.4 to TH-23.7).
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker BigOperators

namespace Coelestis.Thermodynamics

noncomputable section

/-- Gibbs state of a finite bath with energies `E` at inverse temperature `β`, diagonal in the
energy basis. -/
def bathGibbs {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ) (E : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun b => ((Real.exp (-β * E b) / ∑ b', Real.exp (-β * E b') : ℝ) : ℂ)

/-- The Gibbs floor `exp(-β Emax)/Z` of a bath whose energies are bounded by `Emax`. -/
def bathGibbsFloor {ι : Type*} [Fintype ι] (β : ℝ) (E : ι → ℝ) (Emax : ℝ) : ℝ :=
  Real.exp (-β * Emax) / ∑ b, Real.exp (-β * E b)

/-- A Loewner floor `A - c • 1 ≥ 0` bounds every eigenvalue of a Hermitian matrix from below. -/
theorem eigenvalues_ge_of_floor {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {c : ℝ} (hFloor : (A - (c : ℂ) • (1 : Matrix n n ℂ)).PosSemidef)
    (i : n) : c ≤ hA.eigenvalues i := by
  sorry

/-- The Gibbs state of a bath with energies at most `Emax`, at `β ≥ 0`, lies above
`exp(-β Emax)/Z` times the identity. -/
theorem bathGibbs_floor {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {β : ℝ}
    (hβ : 0 ≤ β) (E : ι → ℝ) {Emax : ℝ} (hE : ∀ b, E b ≤ Emax) :
    (bathGibbs β E - ((bathGibbsFloor β E Emax : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  sorry

/-- One step: a system above `m • 1`, a fresh bath above `g • 1`, any joint unitary, then the
bath is traced out; the reduced system state lies above `(m · |ι| · g) • 1`. -/
theorem fresh_bath_floor_step {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] {ρ : Matrix σ σ ℂ} {γ : Matrix ι ι ℂ} {m g : ℝ} (hm : 0 ≤ m) (hg : 0 ≤ g)
    (hρ : (ρ - (m : ℂ) • (1 : Matrix σ σ ℂ)).PosSemidef)
    (hγ : (γ - (g : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef)
    {U : Matrix (σ × ι) (σ × ι) ℂ} (hU : U ∈ Matrix.unitaryGroup (σ × ι) ℂ) :
    (partialTraceRight (U * (ρ ⊗ₖ γ) * Uᴴ) -
      ((m * Fintype.card ι * g : ℝ) : ℂ) • (1 : Matrix σ σ ℂ)).PosSemidef := by
  sorry

/-- Repeated fresh baths: after `n` steps the system lies above
`(m₀ ∏_{k<n} |ι k| g k) • 1`. -/
theorem fresh_baths_floor {σ : Type*} [Fintype σ] [DecidableEq σ] (ι : ℕ → Type*)
    [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (γ : ∀ k, Matrix (ι k) (ι k) ℂ) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k)
    (hγ : ∀ k, (γ k - (g k : ℂ) • (1 : Matrix (ι k) (ι k) ℂ)).PosSemidef)
    (U : ∀ k, Matrix (σ × ι k) (σ × ι k) ℂ) (hU : ∀ k, U k ∈ Matrix.unitaryGroup (σ × ι k) ℂ)
    (ρ : ℕ → Matrix σ σ ℂ)
    (hStep : ∀ k, ρ (k + 1) = partialTraceRight (U k * (ρ k ⊗ₖ γ k) * (U k)ᴴ))
    {m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hρ₀ : (ρ 0 - (m₀ : ℂ) • (1 : Matrix σ σ ℂ)).PosSemidef) (n : ℕ) :
    (ρ n - ((m₀ * ∏ k ∈ Finset.range n, ((Fintype.card (ι k) : ℝ) * g k) : ℝ) : ℂ) •
      (1 : Matrix σ σ ℂ)).PosSemidef := by
  sorry

/-- Unattainability with repeated fresh Gibbs baths: starting from a full-rank state with
minimum eigenvalue at least `m₀ > 0`, after `n` operations with fresh nonempty Gibbs baths at
inverse temperatures `β k ≥ 0` (energies at most `Emax k`) and arbitrary joint unitaries, every
eigenvalue of the system state is at least the positive floor
`m₀ ∏_{k<n} |ι k| exp(-β_k Emax_k)/Z_k`. -/
theorem fresh_gibbs_baths_min_eigenvalue {σ : Type*} [Fintype σ] [DecidableEq σ]
    (ι : ℕ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] [∀ k, Nonempty (ι k)]
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (E : ∀ k, ι k → ℝ) (Emax : ℕ → ℝ)
    (hE : ∀ k b, E k b ≤ Emax k)
    (U : ∀ k, Matrix (σ × ι k) (σ × ι k) ℂ) (hU : ∀ k, U k ∈ Matrix.unitaryGroup (σ × ι k) ℂ)
    (ρ : ℕ → Matrix σ σ ℂ)
    (hStep : ∀ k, ρ (k + 1) =
      partialTraceRight (U k * (ρ k ⊗ₖ bathGibbs (β k) (E k)) * (U k)ᴴ))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hρ₀ : (ρ 0 - (m₀ : ℂ) • (1 : Matrix σ σ ℂ)).PosSemidef) (n : ℕ) :
    0 < m₀ * ∏ k ∈ Finset.range n,
        ((Fintype.card (ι k) : ℝ) * bathGibbsFloor (β k) (E k) (Emax k)) ∧
      ∃ hHerm : (ρ n).IsHermitian, ∀ i,
        m₀ * ∏ k ∈ Finset.range n,
            ((Fintype.card (ι k) : ℝ) * bathGibbsFloor (β k) (E k) (Emax k)) ≤
          hHerm.eigenvalues i := by
  sorry

end

end Coelestis.Thermodynamics

end
