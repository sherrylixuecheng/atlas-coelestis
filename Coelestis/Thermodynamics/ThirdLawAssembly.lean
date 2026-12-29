import Coelestis.Thermodynamics.FiniteGibbsEntropyLimit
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

private theorem thirdLaw_diag_eq [DecidableEq σ] [DecidableEq ι] (β : ℝ) (ε : σ → ℝ)
    (E : ι → ℝ) (U : Matrix (σ × ι) (σ × ι) ℂ) (y : σ × ι) :
    ((U * thirdLawGibbs β ε E * Uᴴ) y y).re =
      ∑ x, Complex.normSq (U y x) * (thirdLawWeight β ε E x / thirdLawPartition β ε E) := by
  rw [thirdLawGibbs, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have h : U y x * ((thirdLawWeight β ε E x / thirdLawPartition β ε E : ℝ) : ℂ) * star (U y x) =
      ((Complex.normSq (U y x) * (thirdLawWeight β ε E x / thirdLawPartition β ε E) : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm (U y x), mul_assoc, Complex.mul_conj]
    push_cast; ring
  rw [h, Complex.ofReal_re]

private theorem thirdLaw_row_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix κ κ ℂ) (hU : U ∈ Matrix.unitaryGroup κ ℂ) (y : κ) :
    ∑ x, Complex.normSq (U y x) = 1 := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_one, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Matrix.one_apply_eq] using
    congrArg (fun M : Matrix κ κ ℂ => M y y) (Matrix.mem_unitaryGroup_iff.mp hU)

/-- **(TH-23.1) Population floor: no joint unitary empties a target level.** A finite target
and a nonempty finite bath start in the joint Gibbs state at `β > 0`. After any joint unitary,
every target level `s` has population at least `|ι| e^{-β(εmax + Emax)}/Z > 0`. -/
theorem thirdLaw_population_floor [DecidableEq σ] [DecidableEq ι] [Nonempty ι]
    {β εmax Emax : ℝ} (ε : σ → ℝ) (E : ι → ℝ) (hBeta : 0 < β)
    (hTarget : ∀ s, ε s ≤ εmax) (hBath : ∀ b, E b ≤ Emax)
    (U : Matrix (σ × ι) (σ × ι) ℂ) (hUnitary : U ∈ Matrix.unitaryGroup (σ × ι) ℂ) (s : σ) :
    0 < thirdLawFloor β ε E εmax Emax ∧
      thirdLawFloor β ε E εmax Emax ≤ thirdLawTargetPopulation β ε E U s := by
  have : Nonempty σ := ⟨s⟩
  let w := Real.exp (-β * (εmax + Emax))
  have hZ : 0 < thirdLawPartition β ε E :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hCard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hWeight (x : σ × ι) : w ≤ thirdLawWeight β ε E x := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (add_le_add (hTarget x.1) (hBath x.2)) (by linarith)
  have hRow (b : ι) : w ≤ ∑ x, Complex.normSq (U (s, b) x) * thirdLawWeight β ε E x := by
    calc
      w = ∑ x, Complex.normSq (U (s, b) x) * w := by
        rw [← Finset.sum_mul, thirdLaw_row_sum U hUnitary, one_mul]
      _ ≤ ∑ x, Complex.normSq (U (s, b) x) * thirdLawWeight β ε E x :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hWeight x) (Complex.normSq_nonneg _)
  have hPop : thirdLawTargetPopulation β ε E U s =
      (∑ b : ι, ∑ x, Complex.normSq (U (s, b) x) * thirdLawWeight β ε E x) /
        thirdLawPartition β ε E := by
    rw [thirdLawTargetPopulation, Complex.re_sum]
    simp only [thirdLaw_diag_eq, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  constructor
  · exact div_pos (mul_pos hCard (Real.exp_pos _)) hZ
  · rw [hPop, thirdLawFloor]
    apply div_le_div_of_nonneg_right _ hZ.le
    calc
      (Fintype.card ι : ℝ) * w = ∑ _ : ι, w := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun b _ => hRow b

private theorem thirdLaw_gibbs_le (ε : σ → ℝ) (β : ℝ) (g s : σ) :
    finiteGibbsProbability ε β s ≤ Real.exp (-(ε s - ε g) * β) := by
  unfold finiteGibbsProbability
  have hg : Real.exp (-ε g * β) ≤ ∑ j, Real.exp (-ε j * β) :=
    Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ g)
  calc
    Real.exp (-ε s * β) / ∑ j, Real.exp (-ε j * β) ≤
        Real.exp (-ε s * β) / Real.exp (-ε g * β) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hg
    _ = Real.exp (-(ε s - ε g) * β) := by rw [← Real.exp_sub]; ring_nf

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
  obtain ⟨hFloorPos, hFloor⟩ :=
    thirdLaw_population_floor ε E hBeta hTarget hBath U hUnitary s
  rw [hGibbs s] at hFloor
  have hΔ : 0 < ε s - ε g := by linarith
  have hFloorExp : thirdLawFloor β ε E εmax Emax ≤ Real.exp (-(ε s - ε g) * (1 / T)) :=
    hFloor.trans (thirdLaw_gibbs_le ε (1 / T) g s)
  have hExpLtOne : Real.exp (-(ε s - ε g) * (1 / T)) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hΔ) (by positivity))
  have hDenom : 0 < -Real.log (thirdLawFloor β ε E εmax Emax) :=
    neg_pos.mpr (Real.log_neg hFloorPos (hFloorExp.trans_lt hExpLtOne))
  have hLog : Real.log (thirdLawFloor β ε E εmax Emax) ≤ -(ε s - ε g) * (1 / T) := by
    simpa only [Real.log_exp] using Real.log_le_log hFloorPos hFloorExp
  apply (div_le_iff₀ hDenom).mpr
  have h1 : Real.log (thirdLawFloor β ε E εmax Emax) * T ≤ -(ε s - ε g) := by
    have := mul_le_mul_of_nonneg_right hLog hTemperature.le
    rwa [mul_assoc, one_div, inv_mul_cancel₀ hTemperature.ne', mul_one] at this
  linarith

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
          (ε s - ε g) / (-Real.log (thirdLawFloor β ε E εmax Emax)) ≤ T) :=
  ⟨finite_gibbs_nernst H₁ H₂ hH₁ hH₂ hGround₁ hGround₂ hDegeneracy,
    fun U hU s => thirdLaw_population_floor ε E hBeta hTarget hBath U hU s,
    fun U hU _ hT hGibbs g s hGap =>
      thirdLaw_temperature_bound ε E hBeta hTarget hBath U hU hT hGibbs g s hGap⟩

end

end Coelestis.Thermodynamics

-- ==== appended: R-POOL-5 (Claude Opus 5.5 medium, 2026-12-25) ====
/-! Appended at registration (2026-12-25 round) from the module `Coelestis.Thermodynamics.ThirdLawFreshBaths`. -/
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
  have hnorm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hv : (star ⇑(hA.eigenvectorBasis i) ⬝ᵥ ⇑(hA.eigenvectorBasis i) : ℂ) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hnorm]
    simp
  have hq := hFloor.re_dotProduct_nonneg (⇑(hA.eigenvectorBasis i))
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, hv] at hq
  have hre : RCLike.re (star ⇑(hA.eigenvectorBasis i) ⬝ᵥ (A *ᵥ ⇑(hA.eigenvectorBasis i)) -
      (c : ℂ) • (1 : ℂ)) =
      RCLike.re (star ⇑(hA.eigenvectorBasis i) ⬝ᵥ (A *ᵥ ⇑(hA.eigenvectorBasis i))) - c := by
    simp
  rw [hA.eigenvalues_eq i]
  linarith

/-- The Gibbs state of a bath with energies at most `Emax`, at `β ≥ 0`, lies above
`exp(-β Emax)/Z` times the identity. -/
theorem bathGibbs_floor {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {β : ℝ}
    (hβ : 0 ≤ β) (E : ι → ℝ) {Emax : ℝ} (hE : ∀ b, E b ≤ Emax) :
    (bathGibbs β E - ((bathGibbsFloor β E Emax : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  have hZ : 0 < ∑ b, Real.exp (-β * E b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have hdiff : bathGibbs β E - ((bathGibbsFloor β E Emax : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
      Matrix.diagonal fun b =>
        ((Real.exp (-β * E b) / ∑ b', Real.exp (-β * E b') - bathGibbsFloor β E Emax : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [bathGibbs]
    · simp [bathGibbs, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hdiff]
  refine PosSemidef.diagonal fun b => ?_
  have hle : Real.exp (-β * Emax) ≤ Real.exp (-β * E b) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hβ (sub_nonneg.mpr (hE b))])
  have hfl : bathGibbsFloor β E Emax ≤ Real.exp (-β * E b) / ∑ b', Real.exp (-β * E b') :=
    div_le_div_of_nonneg_right hle hZ.le
  simp only [Pi.zero_apply]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr hfl)

/-- One step: a system above `m • 1`, a fresh bath above `g • 1`, any joint unitary, then the
bath is traced out; the reduced system state lies above `(m · |ι| · g) • 1`. -/
theorem fresh_bath_floor_step {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] {ρ : Matrix σ σ ℂ} {γ : Matrix ι ι ℂ} {m g : ℝ} (hm : 0 ≤ m) (hg : 0 ≤ g)
    (hρ : (ρ - (m : ℂ) • (1 : Matrix σ σ ℂ)).PosSemidef)
    (hγ : (γ - (g : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef)
    {U : Matrix (σ × ι) (σ × ι) ℂ} (hU : U ∈ Matrix.unitaryGroup (σ × ι) ℂ) :
    (partialTraceRight (U * (ρ ⊗ₖ γ) * Uᴴ) -
      ((m * Fintype.card ι * g : ℝ) : ℂ) • (1 : Matrix σ σ ℂ)).PosSemidef := by
  set P := ρ - (m : ℂ) • (1 : Matrix σ σ ℂ) with hP
  set Q := γ - (g : ℂ) • (1 : Matrix ι ι ℂ) with hQ
  have hρP : ρ = P + (m : ℂ) • (1 : Matrix σ σ ℂ) := by rw [hP, sub_add_cancel]
  have hγQ : γ = Q + (g : ℂ) • (1 : Matrix ι ι ℂ) := by rw [hQ, sub_add_cancel]
  have hm' : (0 : ℂ) ≤ (m : ℂ) := Complex.zero_le_real.mpr hm
  have hg' : (0 : ℂ) ≤ (g : ℂ) := Complex.zero_le_real.mpr hg
  -- the joint product state lies above `(m g) • 1`
  have hJoint : (ρ ⊗ₖ γ - ((m * g : ℝ) : ℂ) • (1 : Matrix (σ × ι) (σ × ι) ℂ)).PosSemidef := by
    have hsplit : ρ ⊗ₖ γ - ((m * g : ℝ) : ℂ) • (1 : Matrix (σ × ι) (σ × ι) ℂ) =
        P ⊗ₖ Q + ((g : ℂ) • (P ⊗ₖ (1 : Matrix ι ι ℂ)) +
          (m : ℂ) • ((1 : Matrix σ σ ℂ) ⊗ₖ Q)) := by
      rw [hρP, hγQ]
      simp only [add_kronecker, kronecker_add, smul_kronecker, kronecker_smul,
        one_kronecker_one]
      push_cast
      module
    rw [hsplit]
    exact (hρ.kronecker hγ).add (((hρ.kronecker PosSemidef.one).smul hg').add
      ((PosSemidef.one.kronecker hγ).smul hm'))
  -- unitary conjugation keeps the floor
  have hUU : U * Uᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hU
    rwa [star_eq_conjTranspose] at h
  set c : ℂ := ((m * g : ℝ) : ℂ) with hc
  have hConj : (U * (ρ ⊗ₖ γ) * Uᴴ - c • (1 : Matrix (σ × ι) (σ × ι) ℂ)).PosSemidef := by
    have h := hJoint.mul_mul_conjTranspose_same U
    have heq : U * (ρ ⊗ₖ γ - c • (1 : Matrix (σ × ι) (σ × ι) ℂ)) * Uᴴ =
        U * (ρ ⊗ₖ γ) * Uᴴ - c • (1 : Matrix (σ × ι) (σ × ι) ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rwa [heq] at h
  -- the partial trace keeps positivity and sends `1` to `|ι| • 1`
  have hPT := hConj.partialTraceRight
  have hlin : partialTraceRight (U * (ρ ⊗ₖ γ) * Uᴴ - c • (1 : Matrix (σ × ι) (σ × ι) ℂ)) =
      partialTraceRight (U * (ρ ⊗ₖ γ) * Uᴴ) -
        c • partialTraceRight (1 : Matrix (σ × ι) (σ × ι) ℂ) := by
    rw [sub_eq_add_neg, partialTraceRight_add, ← neg_smul, partialTraceRight_smul, neg_smul,
      ← sub_eq_add_neg]
  rw [hlin, partialTraceRight_one, smul_smul] at hPT
  have hs : c * (Fintype.card ι : ℂ) = ((m * Fintype.card ι * g : ℝ) : ℂ) := by
    rw [hc]
    push_cast
    ring
  rwa [hs] at hPT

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
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]
    exact hρ₀
  | succ n ih =>
    have hfloor : 0 ≤ m₀ * ∏ k ∈ Finset.range n, ((Fintype.card (ι k) : ℝ) * g k) :=
      mul_nonneg hm₀ (Finset.prod_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (hg k))
    have h := fresh_bath_floor_step hfloor (hg n) ih (hγ n) (hU n)
    rw [hStep n, Finset.prod_range_succ]
    have hs : m₀ * ((∏ k ∈ Finset.range n, ((Fintype.card (ι k) : ℝ) * g k)) *
          ((Fintype.card (ι n) : ℝ) * g n)) =
        m₀ * (∏ k ∈ Finset.range n, ((Fintype.card (ι k) : ℝ) * g k)) *
          (Fintype.card (ι n) : ℝ) * g n := by
      ring
    rw [hs]
    exact h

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
  have hfl : ∀ k, 0 < bathGibbsFloor (β k) (E k) (Emax k) := fun k =>
    div_pos (Real.exp_pos _) (Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty)
  have hpos : 0 < m₀ * ∏ k ∈ Finset.range n,
      ((Fintype.card (ι k) : ℝ) * bathGibbsFloor (β k) (E k) (Emax k)) :=
    mul_pos hm₀ (Finset.prod_pos fun k _ => mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (hfl k))
  have hF := fresh_baths_floor ι (fun k => bathGibbs (β k) (E k))
    (fun k => bathGibbsFloor (β k) (E k) (Emax k)) (fun k => (hfl k).le)
    (fun k => bathGibbs_floor (hβ k) (E k) (hE k)) U hU ρ hStep hm₀.le hρ₀ n
  have hOne : (((m₀ * ∏ k ∈ Finset.range n,
      ((Fintype.card (ι k) : ℝ) * bathGibbsFloor (β k) (E k) (Emax k)) : ℝ) : ℂ) •
        (1 : Matrix σ σ ℂ)).IsHermitian :=
    (PosSemidef.one.smul (Complex.zero_le_real.mpr hpos.le)).isHermitian
  have hH : (ρ n).IsHermitian := by
    have h := hF.isHermitian.add hOne
    rwa [sub_add_cancel] at h
  exact ⟨hpos, hH, fun i => eigenvalues_ge_of_floor hH hF i⟩

end

end Coelestis.Thermodynamics

end
