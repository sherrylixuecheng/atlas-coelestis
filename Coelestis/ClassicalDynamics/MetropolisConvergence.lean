import FQChem.StatePrep.VariationalOptimization.VariationalMonteCarlo
import CRNT.Stochastic.ErgodicConvergence

/-!
# MD-27 · Convergence of the finite Metropolis chain to its target law

Setting: a finite nonempty state space `X`, a target weight `p : X → ℝ` with every
`p x > 0` (for Boltzmann sampling `p x = exp (-β E x)`), and a proposal matrix `q`
that is nonnegative, symmetric (`q x y = q y x`) and row-stochastic (`∑ y, q x y = 1`).
The transition probabilities are the Metropolis kernel `metropolis p q x y` of the vendored
fqchem module behind MD-05 (row convention: entry `(x, y)` is the probability of the step
`x → y`, rejected mass on the diagonal). `metropolisMatrix p q` is that kernel as a matrix and
`targetLaw p = p / ∑ p` is the normalized target. A distribution is a row vector `μ`, and the
distribution after `n` steps is `μ ᵥ* metropolisMatrix p q ^ n`.

Results:
* `metropolis_targetLaw_stationary`: the normalized target is stationary.
* `metropolis_l1_geometric`: if `δ ≤ q x y * min 1 (p y / p x)` for all `x, y`
  (diagonal included), the ℓ¹ distance to the target after `n` steps is at most
  `(1 - |X| δ) ^ n` times the initial distance, for every initial vector of total sum one.
* `metropolis_boltzmann_l1_geometric`: for Boltzmann weights with `β ≥ 0`, proposal entries at
  least `ε` and energy differences `E y - E x ≤ Δ`, the explicit floor
  `δ = ε * exp (-(β * Δ))` gives this rate.
* `metropolis_tendsto_targetLaw`: if every proposal entry, the diagonal included, is strictly
  positive, the `n`-step distribution converges entrywise to the target from every initial
  vector of total sum one. The limit is identified as the target itself.

Version: finite state space, symmetric proposal with all entries positive (one-step Doeblin
condition). Diagonal positivity matters: with `q x x = 0` a two-state chain with uniform target
is periodic and does not converge.

Convention bridge: fqchem's kernel is row-stochastic; the imported crnt-lean results (MD-26) are
column-stochastic. The proof applies them to the transpose, using
`μ ᵥ* M ^ n = (Mᵀ) ^ n *ᵥ μ`.

Proof sketch: off the diagonal `metropolis p q x y = q x y * min 1 (p y / p x)`; on the diagonal
the rejected mass is at least `q x x`. Hence every entry is at least `δ`, and the Doeblin
contraction `CRNT.pow_mulVec_l1_le_geometric` (MD-26.2) compares the chain started at `μ`
with the chain started at the stationary target (MD-05.2), which stays put.

Not covered: the general irreducible aperiodic theorem (proposals with zero entries, primitivity
only of a power), non-symmetric Metropolis–Hastings proposals, countable or continuous state
spaces, and mixing-time constants beyond the stated one-step Doeblin bound.

Catalogue id: corollary of MD-05 with MD-26. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open Filter Topology Matrix
open FQChem.StatePrep.VariationalOptimization.VariationalMonteCarlo (metropolis move rowSum stationary)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The finite Metropolis kernel as a row-stochastic matrix: entry `(x, y)` is the probability
of the step `x → y`. -/
noncomputable def metropolisMatrix (p : X → ℝ) (q : X → X → ℝ) : Matrix X X ℝ :=
  Matrix.of (metropolis p q)

/-- The normalized target law `p x / ∑ y, p y`. -/
noncomputable def targetLaw (p : X → ℝ) : X → ℝ := fun x => p x / ∑ y, p y

/-- The normalized target of a positive weight is a stationary row vector of the Metropolis
matrix. -/
theorem metropolis_targetLaw_stationary (p : X → ℝ) (q : X → X → ℝ)
    (hPos : ∀ x, 0 < p x) (hSymm : ∀ x y, q x y = q y x) :
    targetLaw p ᵥ* metropolisMatrix p q = targetLaw p := by
  funext y
  have hstat := stationary p q (fun x => (hPos x).le) hSymm y
  simp only [vecMul, dotProduct, targetLaw, metropolisMatrix, Matrix.of_apply]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, hstat]

private lemma metropolis_entry_ge (p : X → ℝ) (q : X → X → ℝ)
    (hPos : ∀ x, 0 < p x) (hNonneg : ∀ x y, 0 ≤ q x y) (hRows : ∀ x, ∑ y, q x y = 1)
    (x y : X) : q x y * min 1 (p y / p x) ≤ metropolis p q x y := by
  by_cases hxy : x = y
  · subst hxy
    have hmove : ∀ z, move p q x z + (if x = z then q x z else 0) ≤ q x z := by
      intro z
      unfold move
      split_ifs
      · simp
      · simpa using mul_le_of_le_one_right (hNonneg x z) (min_le_left _ _)
    have hsum : ∑ z, move p q x z + q x x ≤ 1 := by
      have h := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hmove z
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, hRows] at h
      simpa using h
    have hdiv : p x / p x = 1 := div_self (hPos x).ne'
    have hxx : move p q x x = 0 := by simp [move]
    have hmet : metropolis p q x x = 1 - ∑ z, move p q x z := by
      simp [metropolis, hxx]
    rw [hmet, hdiv, min_self, mul_one]
    linarith
  · simp [metropolis, move, hxy]

/-- **Doeblin rate.** If every proposal-times-acceptance weight is at least `δ`, the ℓ¹ distance
between the `n`-step distribution and the target contracts by `(1 - |X| δ) ^ n`. -/
theorem metropolis_l1_geometric [Nonempty X] (p : X → ℝ) (q : X → X → ℝ)
    (hPos : ∀ x, 0 < p x) (hNonneg : ∀ x y, 0 ≤ q x y) (hSymm : ∀ x y, q x y = q y x)
    (hRows : ∀ x, ∑ y, q x y = 1) {δ : ℝ} (hδ : ∀ x y, δ ≤ q x y * min 1 (p y / p x))
    (μ : X → ℝ) (hμ : ∑ x, μ x = 1) (n : ℕ) :
    ∑ x, |(μ ᵥ* metropolisMatrix p q ^ n) x - targetLaw p x|
      ≤ (1 - (Fintype.card X : ℝ) * δ) ^ n * ∑ x, |μ x - targetLaw p x| := by
  set M := metropolisMatrix p q
  have hcol : ∀ j, ∑ i, Mᵀ i j = 1 := fun j => by
    simpa [M, metropolisMatrix] using rowSum p q j
  have hδ' : ∀ i j, δ ≤ Mᵀ i j := fun i j =>
    (hδ j i).trans (metropolis_entry_ge p q hPos hNonneg hRows j i)
  have hZ : 0 < ∑ y, p y := Finset.sum_pos (fun y _ => hPos y) Finset.univ_nonempty
  have hπ : ∑ x, targetLaw p x = 1 := by
    simp only [targetLaw]
    rw [← Finset.sum_div, div_self hZ.ne']
  have hfix : ∀ k : ℕ, (Mᵀ ^ k) *ᵥ targetLaw p = targetLaw p := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_transpose,
        metropolis_targetLaw_stationary p q hPos hSymm]
  have key := CRNT.pow_mulVec_l1_le_geometric Mᵀ hcol hδ' μ (targetLaw p) hμ hπ n
  rw [hfix n, ← Matrix.transpose_pow, Matrix.mulVec_transpose] at key
  exact key

/-- **Convergence.** With a symmetric, row-stochastic proposal whose entries are all strictly
positive (the diagonal included) and a positive target weight, the Metropolis chain started
from any vector of total sum one converges entrywise to the normalized target. -/
theorem metropolis_tendsto_targetLaw [Nonempty X] (p : X → ℝ) (q : X → X → ℝ)
    (hPos : ∀ x, 0 < p x) (hProp : ∀ x y, 0 < q x y) (hSymm : ∀ x y, q x y = q y x)
    (hRows : ∀ x, ∑ y, q x y = 1) (μ : X → ℝ) (hμ : ∑ x, μ x = 1) :
    Tendsto (fun n => μ ᵥ* metropolisMatrix p q ^ n) atTop (𝓝 (targetLaw p)) := by
  obtain ⟨xy, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (X × X))
    (fun xy => q xy.1 xy.2 * min 1 (p xy.2 / p xy.1))
    ⟨(Classical.arbitrary X, Classical.arbitrary X), Finset.mem_univ _⟩
  set δ := q xy.1 xy.2 * min 1 (p xy.2 / p xy.1)
  have hδpos : 0 < δ :=
    mul_pos (hProp _ _) (lt_min one_pos (div_pos (hPos _) (hPos _)))
  have hδ : ∀ x y, δ ≤ q x y * min 1 (p y / p x) := fun x y => hmin (x, y) (Finset.mem_univ _)
  set c : ℝ := 1 - (Fintype.card X : ℝ) * δ
  have hNonneg : ∀ x y, 0 ≤ q x y := fun x y => (hProp x y).le
  have hc0 : 0 ≤ c := by
    have h1 : (Fintype.card X : ℝ) * δ ≤ 1 := by
      have := hRows (Classical.arbitrary X)
      calc (Fintype.card X : ℝ) * δ = ∑ _y : X, δ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ y, q (Classical.arbitrary X) y := Finset.sum_le_sum fun y _ =>
            (hδ _ y).trans (mul_le_of_le_one_right (hNonneg _ _) (min_le_left _ _))
        _ = 1 := this
    simp only [c]; linarith
  have hc1 : c < 1 := by
    have : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    simp only [c]; nlinarith
  have hlim : Tendsto (fun n => c ^ n * ∑ x, |μ x - targetLaw p x|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const
      (∑ x, |μ x - targetLaw p x|)
  rw [tendsto_pi_nhds]
  intro x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (metropolis_l1_geometric p q hPos hNonneg hSymm hRows hδ μ hμ n)
  exact Finset.single_le_sum (f := fun x => |(μ ᵥ* metropolisMatrix p q ^ n) x - targetLaw p x|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ x)

/-- **Boltzmann rate with an explicit Doeblin floor.** For `p x = exp (-(β * E x))` with
`β ≥ 0`, proposal entries at least `ε`, and every energy rise `E y - E x` at most `Δ`,
the ℓ¹ distance to the Boltzmann law contracts by `(1 - |X| ε exp (-(β Δ))) ^ n`. -/
theorem metropolis_boltzmann_l1_geometric [Nonempty X] (E : X → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (q : X → X → ℝ) (hNonneg : ∀ x y, 0 ≤ q x y) (hSymm : ∀ x y, q x y = q y x)
    (hRows : ∀ x, ∑ y, q x y = 1) {ε Δ : ℝ} (hFloor : ∀ x y, ε ≤ q x y)
    (hGap : ∀ x y, E y - E x ≤ Δ) (μ : X → ℝ) (hμ : ∑ x, μ x = 1) (n : ℕ) :
    ∑ x, |(μ ᵥ* metropolisMatrix (fun x => Real.exp (-(β * E x))) q ^ n) x
        - targetLaw (fun x => Real.exp (-(β * E x))) x|
      ≤ (1 - (Fintype.card X : ℝ) * (ε * Real.exp (-(β * Δ)))) ^ n
        * ∑ x, |μ x - targetLaw (fun x => Real.exp (-(β * E x))) x| := by
  refine metropolis_l1_geometric _ q (fun x => Real.exp_pos _) hNonneg hSymm hRows ?_ μ hμ n
  intro x y
  have hΔ : 0 ≤ Δ := by simpa using hGap x x
  have hratio : Real.exp (-(β * E y)) / Real.exp (-(β * E x)) = Real.exp (-(β * (E y - E x))) := by
    rw [← Real.exp_sub]; ring_nf
  rw [hratio]
  have hle1 : Real.exp (-(β * Δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hle2 : Real.exp (-(β * Δ)) ≤ Real.exp (-(β * (E y - E x))) :=
    Real.exp_le_exp.mpr (by nlinarith [hGap x y])
  have hm : Real.exp (-(β * Δ)) ≤ min 1 (Real.exp (-(β * (E y - E x)))) := le_min hle1 hle2
  calc ε * Real.exp (-(β * Δ)) ≤ q x y * Real.exp (-(β * Δ)) :=
        mul_le_mul_of_nonneg_right (hFloor x y) (Real.exp_pos _).le
    _ ≤ q x y * min 1 (Real.exp (-(β * (E y - E x)))) :=
        mul_le_mul_of_nonneg_left hm (hNonneg x y)

end Coelestis.ClassicalDynamics
