import Coelestis.QuantumFoundations.WignerTwoNPlusOne
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Additivity of Rayleigh–Schrödinger coefficients for non-interacting subsystems (proof)

QM-30 · extension of QM-08 (relates to QM-06, CR-07).

**Theory.** Two subsystems `A` and `B` that do not interact have the composite Hamiltonian
`H(λ) = (H_A + λV_A) ⊗ 1 + 1 ⊗ (H_B + λV_B)`. If the composite reference level
`E_A⁽⁰⁾ + E_B⁽⁰⁾` is simple, its Rayleigh–Schrödinger corrections in intermediate normalization
are the Cauchy products of the factors' corrections,
`ψ⁽ⁿ⁾ = Σ_{i+j=n} ψ_A⁽ⁱ⁾ ⊗ ψ_B⁽ʲ⁾`, and the energy corrections add order by order,
`E⁽ⁿ⁾ = E_A⁽ⁿ⁾ + E_B⁽ⁿ⁾` for every `n`. In particular the order-`n` energy of the composite has
no cross term between `V_A` and `V_B` (size extensivity order by order).

**Setting.** Finite-dimensional, in the orthonormal eigenbasis of the unperturbed Hamiltonians,
using the all-order equations `RSEquations` and the recursive solution `rsState`, `rsEnergy` of
QM-08. Subsystem `A` has basis index `ιA`, `H_A = diagonal eA` with real `eA`, perturbation
`VA` and reference state `gA`; likewise for `B`. The composite has basis `ιA × ιB` (the Kronecker
ordering of `Matrix.kroneckerMap`), unperturbed energies `pairEnergy eA eB (i, j) = eA i + eB j`,
perturbation `pairPerturbation VA VB = VA ⊗ₖ 1 + 1 ⊗ₖ VB` and reference state `(gA, gB)`.
`pairHamiltonian_eq` checks that `diagonal (pairEnergy eA eB) + λ • pairPerturbation VA VB` is
the Kronecker form of `H(λ)` above.

**Assumptions.** Each is an explicit hypothesis where it is used.
* `hnd : Nondegenerate (pairEnergy eA eB) (gA, gB)`: the composite reference level is simple.
  This is not implied by simplicity of the two factor levels (for example `eA = (0, 1)`,
  `eB = (0, 1)`, reference `(1, 0)` is degenerate with `(0, 1)`). It implies simplicity of both
  factor levels.
* Hermiticity is not needed for the additivity statements; they hold for any complex `VA`, `VB`.
  `pairPerturbation_isHermitian` records that Hermitian `VA`, `VB` give a Hermitian composite
  perturbation, so the Hermitian results of QM-08 (reality of `E⁽ⁿ⁾`, the 2n+1 rule) apply to the
  composite.
* `rsEquations_productState` assumes only that the factor sequences solve their own
  `RSEquations`; no gap condition is needed for the product ansatz to be a solution.

**Statements.**
* `pairHamiltonian_eq`: the composite `H(λ)` is `(H_A + λV_A) ⊗ 1 + 1 ⊗ (H_B + λV_B)`.
* `pairPerturbation_isHermitian`: Hermitian factors give a Hermitian composite perturbation.
* `rsEquations_productState`: the product ansatz `productState ψA ψB` with energies
  `EA n + EB n` solves the composite all-order equations.
* `rsEquations_pair_unique`: for a simple composite level every solution of the composite
  equations is the product ansatz, with `E⁽ⁿ⁾ = E_A⁽ⁿ⁾ + E_B⁽ⁿ⁾` for all `n`.
* `rsState_pair`: the recursive composite corrections are the Cauchy products of the factor
  corrections, and `rsEnergy` is additive.
* `rsEnergy_pair_no_cross`: for `n ≥ 1`, the composite energy with both perturbations equals the
  sum of the composite energies with only `V_A` and with only `V_B` switched on.

**Not covered here.** Interacting subsystems (`V` not of the form `V_A ⊗ 1 + 1 ⊗ V_B`);
degenerate composite levels; size extensivity of truncated or approximate methods (for example
truncated configuration interaction or the linked-diagram theorem of many-body perturbation
theory); convergence of the series; infinite-dimensional Hamiltonians; more than two subsystems
(it follows by iteration but is not stated). Textbook source to be checked.

**Proof sketch.** Route: the product ansatz plus uniqueness (QM-08.2), not a direct induction
on the recursion. For a fixed basis index, read a solution of `RSEquations` as an identity of
formal power series in `λ` (`series_eq`, `order_of_series`):
`e_i ψ_i(λ) + λ (Vψ(λ))_i = E(λ) ψ_i(λ)`. For the composite, `ψ_{(i,j)}(λ) = ψ_{A,i}(λ) ψ_{B,j}(λ)`
and `(V ψ)_{(i,j)} = (V_A ψ_A)_i ψ_{B,j} + ψ_{A,i} (V_B ψ_B)_j` (`pair_mulVec_productState`), so
the composite identity is `ψ_{B,j}` times the `A` identity plus `ψ_{A,i}` times the `B` identity
(`linear_combination`). Uniqueness for a simple composite level (QM-08.2) then identifies every
solution, including the recursive one (QM-08.1), with the product ansatz.
Parent declarations used: `RSEquations`, `rsState`, `rsEnergy`, `rsEquations_rsState`,
`rsEquations_unique`.
Catalogue id: QM-30 (extension of QM-08). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.QuantumFoundations

open Matrix FQChem.StatePrep.PerturbationTheory
open scoped Kronecker

/-- Unperturbed energies of the composite system: `e(i, j) = eA i + eB j`. -/
noncomputable def pairEnergy {ιA ιB : Type*} (eA : ιA → ℝ) (eB : ιB → ℝ) : ιA × ιB → ℝ :=
  fun x => eA x.1 + eB x.2

/-- Perturbation of two non-interacting subsystems: `V_A ⊗ 1 + 1 ⊗ V_B`. -/
noncomputable def pairPerturbation {ιA ιB : Type*} [DecidableEq ιA] [DecidableEq ιB]
    (VA : Matrix ιA ιA ℂ) (VB : Matrix ιB ιB ℂ) : Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  VA ⊗ₖ (1 : Matrix ιB ιB ℂ) + (1 : Matrix ιA ιA ℂ) ⊗ₖ VB

/-- The product ansatz: the Cauchy product `ψ⁽ⁿ⁾ = Σ_{p=0}^{n} ψ_A⁽ᵖ⁾ ⊗ ψ_B⁽ⁿ⁻ᵖ⁾`, componentwise
`ψ⁽ⁿ⁾(i, j) = Σ_{p=0}^{n} ψ_A⁽ᵖ⁾ᵢ ψ_B⁽ⁿ⁻ᵖ⁾ⱼ`. -/
noncomputable def productState {ιA ιB : Type*} (ψA : ℕ → ιA → ℂ) (ψB : ℕ → ιB → ℂ) :
    ℕ → ιA × ιB → ℂ :=
  fun n x => ∑ p ∈ Finset.range (n + 1), ψA p x.1 * ψB (n - p) x.2

/-! ### Auxiliary lemmas -/

/-- Coefficients of a product of two power series as a `range` sum. -/
private lemma coeff_mk_mul_mk (f g : ℕ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk f * PowerSeries.mk g) =
      ∑ p ∈ Finset.range (n + 1), f p * g (n - p) := by
  rw [PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q => f p * g q) n

/-- A solution of `RSEquations`, read at one basis index as an identity of formal power series
in `λ`: `e_i ψ_i(λ) + λ (V ψ(λ))_i = E(λ) ψ_i(λ)`. -/
private lemma series_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → ℝ} {V : Matrix ι ι ℂ}
    {g : ι} {ψ : ℕ → ι → ℂ} {E : ℕ → ℂ} (h : RSEquations e V g ψ E) (i : ι) :
    PowerSeries.C (e i : ℂ) * PowerSeries.mk (fun n => ψ n i) +
        PowerSeries.X * PowerSeries.mk (fun n => (V *ᵥ ψ n) i) =
      PowerSeries.mk E * PowerSeries.mk (fun n => ψ n i) := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, coeff_mk_mul_mk]
  rcases n with _ | k
  · rw [PowerSeries.coeff_zero_X_mul, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
      h.reference, h.zeroth]
    by_cases hi : i = g
    · rw [hi]; ring
    · simp [Pi.single_apply, hi]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    exact h.order k i

/-- Conversely, the power-series identity at one basis index gives the order equations there. -/
private lemma order_of_series {ι : Type*} [Fintype ι] {e : ι → ℝ} {V : Matrix ι ι ℂ}
    {ψ : ℕ → ι → ℂ} {E : ℕ → ℂ} (i : ι)
    (hs : PowerSeries.C (e i : ℂ) * PowerSeries.mk (fun n => ψ n i) +
        PowerSeries.X * PowerSeries.mk (fun n => (V *ᵥ ψ n) i) =
      PowerSeries.mk E * PowerSeries.mk (fun n => ψ n i)) (k : ℕ) :
    (e i : ℂ) * ψ (k + 1) i + (V *ᵥ ψ k) i =
      ∑ j ∈ Finset.range (k + 2), E j * ψ (k + 1 - j) i := by
  have hc := congrArg (fun f : PowerSeries ℂ => PowerSeries.coeff (k + 1) f) hs
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_mk, coeff_mk_mul_mk] at hc
  exact hc

/-- `(V_A ⊗ 1)(u ⊗ w) = (V_A u) ⊗ w`, componentwise. -/
private lemma kron_left_mulVec {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιB]
    (VA : Matrix ιA ιA ℂ) (u : ιA → ℂ) (w : ιB → ℂ) (i : ιA) (j : ιB) :
    ((VA ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ fun x => u x.1 * w x.2) (i, j) = (VA *ᵥ u) i * w j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.kroneckerMap_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [Matrix.one_apply_eq]; ring
  · intro b _ hb
    rw [Matrix.one_apply_ne (Ne.symm hb)]; ring
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- `(1 ⊗ V_B)(u ⊗ w) = u ⊗ (V_B w)`, componentwise. -/
private lemma kron_right_mulVec {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (VB : Matrix ιB ιB ℂ) (u : ιA → ℂ) (w : ιB → ℂ) (i : ιA) (j : ιB) :
    (((1 : Matrix ιA ιA ℂ) ⊗ₖ VB) *ᵥ fun x => u x.1 * w x.2) (i, j) = u i * (VB *ᵥ w) j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.kroneckerMap_apply, Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.one_apply_eq]; ring
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.one_apply_ne (Ne.symm ha)]; ring
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The composite perturbation on a product vector. -/
private lemma pair_mulVec_prod {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (VA : Matrix ιA ιA ℂ) (VB : Matrix ιB ιB ℂ) (u : ιA → ℂ) (w : ιB → ℂ)
    (i : ιA) (j : ιB) :
    (pairPerturbation VA VB *ᵥ fun x => u x.1 * w x.2) (i, j) =
      (VA *ᵥ u) i * w j + u i * (VB *ᵥ w) j := by
  rw [pairPerturbation, Matrix.add_mulVec, Pi.add_apply, kron_left_mulVec, kron_right_mulVec]

/-- The composite perturbation on the product ansatz. -/
private lemma pair_mulVec_productState {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (VA : Matrix ιA ιA ℂ) (VB : Matrix ιB ιB ℂ)
    (ψA : ℕ → ιA → ℂ) (ψB : ℕ → ιB → ℂ) (n : ℕ) (i : ιA) (j : ιB) :
    (pairPerturbation VA VB *ᵥ productState ψA ψB n) (i, j) =
      ∑ p ∈ Finset.range (n + 1),
        ((VA *ᵥ ψA p) i * ψB (n - p) j + ψA p i * (VB *ᵥ ψB (n - p)) j) := by
  have hsplit : productState ψA ψB n =
      ∑ p ∈ Finset.range (n + 1), fun x : ιA × ιB => ψA p x.1 * ψB (n - p) x.2 := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [hsplit, Matrix.mulVec_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun p _ => pair_mulVec_prod VA VB (ψA p) (ψB (n - p)) i j

/-- A simple composite level forces a simple level of `A`. -/
private lemma nondegenerate_left {ιA ιB : Type*} {eA : ιA → ℝ} {eB : ιB → ℝ} {gA : ιA}
    {gB : ιB} (hnd : Nondegenerate (pairEnergy eA eB) (gA, gB)) : Nondegenerate eA gA := by
  intro i hi heq
  exact hnd (i, gB) (fun h => hi (congrArg Prod.fst h)) (by simp [pairEnergy, heq])

/-- A simple composite level forces a simple level of `B`. -/
private lemma nondegenerate_right {ιA ιB : Type*} {eA : ιA → ℝ} {eB : ιB → ℝ} {gA : ιA}
    {gB : ιB} (hnd : Nondegenerate (pairEnergy eA eB) (gA, gB)) : Nondegenerate eB gB := by
  intro j hj heq
  exact hnd (gA, j) (fun h => hj (congrArg Prod.snd h)) (by simp [pairEnergy, heq])

/-! ### Main results -/

/-- The composite Hamiltonian `diagonal (pairEnergy eA eB) + λ • pairPerturbation VA VB` is
`(H_A + λV_A) ⊗ 1 + 1 ⊗ (H_B + λV_B)` with `H_A = diagonal eA`, `H_B = diagonal eB`. -/
theorem pairHamiltonian_eq {ιA ιB : Type*} [DecidableEq ιA] [DecidableEq ιB]
    (eA : ιA → ℝ) (VA : Matrix ιA ιA ℂ) (eB : ιB → ℝ) (VB : Matrix ιB ιB ℂ) (t : ℂ) :
    diagonal (fun x => ((pairEnergy eA eB x : ℝ) : ℂ)) + t • pairPerturbation VA VB =
      (diagonal (fun i => (eA i : ℂ)) + t • VA) ⊗ₖ (1 : Matrix ιB ιB ℂ) +
        (1 : Matrix ιA ιA ℂ) ⊗ₖ (diagonal (fun j => (eB j : ℂ)) + t • VB) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [pairPerturbation, pairEnergy, Matrix.add_apply, Matrix.smul_apply,
    Matrix.kronecker_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Prod.mk.injEq, smul_eq_mul]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj] <;> ring

/-- Hermitian factor perturbations give a Hermitian composite perturbation. -/
theorem pairPerturbation_isHermitian {ιA ιB : Type*} [DecidableEq ιA] [DecidableEq ιB]
    (VA : Matrix ιA ιA ℂ) (VB : Matrix ιB ιB ℂ) (hVA : VA.IsHermitian) (hVB : VB.IsHermitian) :
    (pairPerturbation VA VB).IsHermitian := by
  unfold pairPerturbation
  refine Matrix.IsHermitian.add ?_ ?_
  · change (VA ⊗ₖ (1 : Matrix ιB ιB ℂ))ᴴ = VA ⊗ₖ (1 : Matrix ιB ιB ℂ)
    rw [Matrix.conjTranspose_kronecker, hVA.eq, Matrix.conjTranspose_one]
  · change ((1 : Matrix ιA ιA ℂ) ⊗ₖ VB)ᴴ = (1 : Matrix ιA ιA ℂ) ⊗ₖ VB
    rw [Matrix.conjTranspose_kronecker, hVB.eq, Matrix.conjTranspose_one]

/-- **The product ansatz solves the composite Rayleigh–Schrödinger equations.** If `(ψA, EA)`
and `(ψB, EB)` solve the all-order equations of the two subsystems, then the Cauchy product
`productState ψA ψB` with energies `EA n + EB n` solves those of the composite. No gap and no
Hermiticity are assumed. -/
theorem rsEquations_productState {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (eA : ιA → ℝ) (VA : Matrix ιA ιA ℂ) (gA : ιA) (ψA : ℕ → ιA → ℂ)
    (EA : ℕ → ℂ) (eB : ιB → ℝ) (VB : Matrix ιB ιB ℂ) (gB : ιB) (ψB : ℕ → ιB → ℂ) (EB : ℕ → ℂ)
    (hA : RSEquations eA VA gA ψA EA) (hB : RSEquations eB VB gB ψB EB) :
    RSEquations (pairEnergy eA eB) (pairPerturbation VA VB) (gA, gB) (productState ψA ψB)
      (fun n => EA n + EB n) := by
  refine ⟨?_, fun k => ?_, ?_, fun k x => ?_⟩
  · funext x
    obtain ⟨i, j⟩ := x
    by_cases hi : i = gA <;> by_cases hj : j = gB <;>
      simp [productState, hA.reference, hB.reference, Pi.single_apply, hi, hj]
  · simp only [productState]
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases p with _ | p
    · simp [hB.normalization]
    · simp [hA.normalization]
  · show EA 0 + EB 0 = _
    rw [hA.zeroth, hB.zeroth]
    simp [pairEnergy]
  · obtain ⟨i, j⟩ := x
    have hsA := series_eq hA i
    have hsB := series_eq hB j
    have hP : PowerSeries.mk (fun n => productState ψA ψB n (i, j)) =
        PowerSeries.mk (fun n => ψA n i) * PowerSeries.mk (fun n => ψB n j) := by
      refine PowerSeries.ext fun n => ?_
      exact (PowerSeries.coeff_mk _ _).trans
        (coeff_mk_mul_mk (fun n => ψA n i) (fun n => ψB n j) n).symm
    have hW : PowerSeries.mk
          (fun n => (pairPerturbation VA VB *ᵥ productState ψA ψB n) (i, j)) =
        PowerSeries.mk (fun n => (VA *ᵥ ψA n) i) * PowerSeries.mk (fun n => ψB n j) +
          PowerSeries.mk (fun n => ψA n i) * PowerSeries.mk (fun n => (VB *ᵥ ψB n) j) := by
      refine PowerSeries.ext fun n => ?_
      rw [PowerSeries.coeff_mk, map_add, coeff_mk_mul_mk, coeff_mk_mul_mk,
        pair_mulVec_productState, Finset.sum_add_distrib]
    have hE : PowerSeries.mk (fun n => EA n + EB n) =
        PowerSeries.mk EA + PowerSeries.mk EB := by
      refine PowerSeries.ext fun n => ?_
      simp
    have hC : PowerSeries.C ((pairEnergy eA eB (i, j) : ℝ) : ℂ) =
        PowerSeries.C (eA i : ℂ) + PowerSeries.C (eB j : ℂ) := by
      simp [pairEnergy]
    have hs : PowerSeries.C ((pairEnergy eA eB (i, j) : ℝ) : ℂ) *
          PowerSeries.mk (fun n => productState ψA ψB n (i, j)) +
        PowerSeries.X *
          PowerSeries.mk (fun n => (pairPerturbation VA VB *ᵥ productState ψA ψB n) (i, j)) =
        PowerSeries.mk (fun n => EA n + EB n) *
          PowerSeries.mk (fun n => productState ψA ψB n (i, j)) := by
      rw [hP, hW, hE, hC]
      linear_combination PowerSeries.mk (fun n => ψB n j) * hsA +
        PowerSeries.mk (fun n => ψA n i) * hsB
    exact order_of_series (e := pairEnergy eA eB) (V := pairPerturbation VA VB)
      (ψ := productState ψA ψB) (E := fun n => EA n + EB n) (i, j) hs k

/-- **Additivity of the energy corrections, for any solution.** For a simple composite level
(`hnd`), every solution `(ψ, E)` of the composite all-order equations is the product ansatz
built from any solutions of the factor equations, and `E⁽ⁿ⁾ = E_A⁽ⁿ⁾ + E_B⁽ⁿ⁾` for all `n`. -/
theorem rsEquations_pair_unique {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (eA : ιA → ℝ) (VA : Matrix ιA ιA ℂ) (gA : ιA) (ψA : ℕ → ιA → ℂ)
    (EA : ℕ → ℂ) (eB : ιB → ℝ) (VB : Matrix ιB ιB ℂ) (gB : ιB) (ψB : ℕ → ιB → ℂ) (EB : ℕ → ℂ)
    (hnd : Nondegenerate (pairEnergy eA eB) (gA, gB))
    (hA : RSEquations eA VA gA ψA EA) (hB : RSEquations eB VB gB ψB EB)
    (ψ : ℕ → ιA × ιB → ℂ) (E : ℕ → ℂ)
    (h : RSEquations (pairEnergy eA eB) (pairPerturbation VA VB) (gA, gB) ψ E) :
    ψ = productState ψA ψB ∧ E = fun n => EA n + EB n := by
  obtain ⟨hψ, hE⟩ := rsEquations_unique _ _ _ hnd ψ E h
  obtain ⟨hψ', hE'⟩ := rsEquations_unique _ _ _ hnd _ _
    (rsEquations_productState eA VA gA ψA EA eB VB gB ψB EB hA hB)
  exact ⟨hψ.trans hψ'.symm, hE.trans hE'.symm⟩

/-- **The recursive corrections of the composite.** For a simple composite level, the
recursive state corrections of the composite are the Cauchy products of those of the factors,
and the recursive energy corrections add: `E⁽ⁿ⁾ = E_A⁽ⁿ⁾ + E_B⁽ⁿ⁾` for every `n`. -/
theorem rsState_pair {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (eA : ιA → ℝ) (VA : Matrix ιA ιA ℂ) (gA : ιA) (eB : ιB → ℝ)
    (VB : Matrix ιB ιB ℂ) (gB : ιB) (hnd : Nondegenerate (pairEnergy eA eB) (gA, gB)) :
    rsState (pairEnergy eA eB) (pairPerturbation VA VB) (gA, gB) =
        productState (rsState eA VA gA) (rsState eB VB gB) ∧
      rsEnergy (pairEnergy eA eB) (pairPerturbation VA VB) (gA, gB) =
        fun n => rsEnergy eA VA gA n + rsEnergy eB VB gB n := by
  exact rsEquations_pair_unique eA VA gA (rsState eA VA gA) (rsEnergy eA VA gA) eB VB gB
    (rsState eB VB gB) (rsEnergy eB VB gB) hnd
    (rsEquations_rsState eA VA gA (nondegenerate_left hnd))
    (rsEquations_rsState eB VB gB (nondegenerate_right hnd)) _ _
    (rsEquations_rsState _ _ _ hnd)

/-- **No cross terms (size extensivity order by order).** For a simple composite level and
every order `n + 1 ≥ 1`, the composite energy correction with both perturbations switched on is
the sum of the composite corrections with only `V_A` and with only `V_B` switched on. -/
theorem rsEnergy_pair_no_cross {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (eA : ιA → ℝ) (VA : Matrix ιA ιA ℂ) (gA : ιA) (eB : ιB → ℝ)
    (VB : Matrix ιB ιB ℂ) (gB : ιB) (hnd : Nondegenerate (pairEnergy eA eB) (gA, gB)) (n : ℕ) :
    rsEnergy (pairEnergy eA eB) (pairPerturbation VA VB) (gA, gB) (n + 1) =
      rsEnergy (pairEnergy eA eB) (pairPerturbation VA 0) (gA, gB) (n + 1) +
        rsEnergy (pairEnergy eA eB) (pairPerturbation 0 VB) (gA, gB) (n + 1) := by
  have h1 := congrFun (rsState_pair eA VA gA eB VB gB hnd).2 (n + 1)
  have h2 := congrFun (rsState_pair eA VA gA eB 0 gB hnd).2 (n + 1)
  have h3 := congrFun (rsState_pair eA 0 gA eB VB gB hnd).2 (n + 1)
  have hA0 : rsEnergy eA 0 gA (n + 1) = 0 := by
    show ((0 : Matrix ιA ιA ℂ) *ᵥ rsState eA 0 gA n) gA = 0
    simp
  have hB0 : rsEnergy eB 0 gB (n + 1) = 0 := by
    show ((0 : Matrix ιB ιB ℂ) *ᵥ rsState eB 0 gB n) gB = 0
    simp
  rw [h1, h2, h3, hA0, hB0]
  ring

end Coelestis.QuantumFoundations
