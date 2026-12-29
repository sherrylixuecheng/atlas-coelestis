import Coelestis.Nonequilibrium.NetworkCurrentPathMoments
import Coelestis.Nonequilibrium.StationaryNetworkScore
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# NE-16 · Thermodynamic uncertainty relation for stationary finite Markov jump processes

Theory. For a stationary finite Markov jump process and any antisymmetric current
`J_T = Σ_jumps d(x, y)` counted on `[0, T]`, the finite-time thermodynamic uncertainty relation
`Var(J_T) / ⟨J_T⟩² ≥ 2 / (T σ)` holds, where `σ` is the stationary entropy production rate
(Barato–Seifert 2015, conjecture; Gingrich–Horowitz–Perunov–England 2016, long-time proof;
Pietzonka–Ritort–Seifert 2017 and Horowitz–Gingrich 2017, finite time). Stated here in the
cross-multiplied form `2 ⟨J_T⟩² ≤ Var(J_T) · T σ`, which also covers a zero mean current.

Setting and assumptions. A finite state space `V`; a generator `Q` with nonnegative off-diagonal
rates and zero row sums; microscopic reversibility `Q x y > 0 → Q y x > 0`; a strictly positive
normalized stationary law `π` (`π Q = 0`); an antisymmetric increment `d` (`d y x = -d x y`).
Irreducibility is not assumed: any positive stationary law works.

Model of the process (uniformization). For a rate `Λ` at least every escape rate `-Q x x`, the
process started from `π` makes a Poisson(`ΛT`) number of steps of the stochastic matrix
`P = I + Q/Λ`, started from `π`; self-loops of `P` are fictitious jumps and carry no current
(`d x x = 0`). `jumpCurrentExpect Q π d Λ T f` is `E[f(J_T)]` in this representation, built from
the `n`-step path expectation `networkPathExpectation` (NE-41) and Mathlib's `poissonMeasure`.
`jump_current_mean_formula` and `jump_current_second_moment_hasSum` show that the first two
moments are `T Σ π_x Q_xy d_xy` and `T Σ π_x Q_xy d_xy² + 2 Σ_j T^(j+2)/(j+2)! (πB) Q^j (B 1)`
(`B x y = Q x y d x y`), so they do not depend on `Λ`; the uncertainty relation is therefore
stated for every `Λ > 0`.

Proof sketch. Exact `n`-step moments of a quadratic in the running sum (backward recursion). A
virtual perturbation `Q_xy (1 + θ F_xy)`, `F = (π_x Q_xy − π_y Q_yx)/(π_x Q_xy + π_y Q_yx)`, keeps
`π` stationary and scales the mean current by `1 + θ`; its uniformized score `ζ` has zero drift and
zero stationary inflow, so `0 ≤ E[(J − μ + tZ)²] = Var + 2tμ + t² ΛT E[ζ²]` for all `t`. The
discriminant gives `μ² ≤ Var · T (Σ π Q F² + R(Λ))`, with `2 Σ π Q F² ≤ σ` edge by edge (NE-43)
and a self-loop remainder `R(Λ) → 0` as `Λ → ∞`; the moments do not depend on `Λ`.

Not covered: non-stationary initial laws, continuous diffusions, the long-time (large deviation)
form, and a construction of the jump process as a measure on càdlàg paths (the uniformized
representation is the definition used here).

Catalogue id: NE-16. Written by Claude Opus 5.5 medium.
-/

-- ==== appended: R-NE16 (Claude Opus 5.5 medium, 2026-12-25) ====
set_option autoImplicit false
open scoped BigOperators NNReal Matrix
open Finset

namespace Coelestis.Nonequilibrium

/-- The uniformized one-step kernel `P = I + Q/Λ`. -/
noncomputable def uniformizedKernel {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (Λ : ℝ) : Matrix V V ℝ :=
  1 + Λ⁻¹ • Q

/-- Expectation of `f(J_T)` for the counting current with increments `d`. -/
noncomputable def jumpCurrentExpect {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, (ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * T))).real {n} *
    networkPathExpectation (fun x y => uniformizedKernel Q Λ x y) π d n (fun _ s => f s)

/-- Mean of the counting current `J_T`. -/
noncomputable def jumpCurrentMean {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ) : ℝ :=
  jumpCurrentExpect Q π d Λ T id

/-- Variance of the counting current `J_T`. -/
noncomputable def jumpCurrentVariance {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ) : ℝ :=
  jumpCurrentExpect Q π d Λ T (fun s => s ^ 2) - jumpCurrentMean Q π d Λ T ^ 2

/-- Stationary entropy production rate `σ = Σ_{x≠y} π_x Q_xy log(π_x Q_xy / (π_y Q_yx))`. -/
noncomputable def markovEntropyRate {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) : ℝ :=
  ∑ x, ∑ y, if x = y then 0 else π x * Q x y * Real.log (π x * Q x y / (π y * Q y x))

/-- The flux matrix `B x y = Q x y * d x y`. -/
noncomputable def currentFlux {V : Type*} (Q : Matrix V V ℝ) (d : V → V → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun x y => Q x y * d x y

/-- The current correlation coefficient `(π B) Q^j (B 1)`. -/
noncomputable def currentCorrelation {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (j : ℕ) : ℝ :=
  Matrix.vecMul π (currentFlux Q d) ⬝ᵥ ((Q ^ j) *ᵥ (currentFlux Q d *ᵥ fun _ => 1))

section Proofs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Stationary inflow of the increment `g` into each state. -/
private noncomputable def inflow (P : Matrix V V ℝ) (π : V → ℝ) (g : V → V → ℝ) : V → ℝ :=
  fun y => ∑ x, π x * P x y * g x y

/-- Conditional one-step mean of the increment `g`. -/
private noncomputable def drift (P : Matrix V V ℝ) (g : V → V → ℝ) : V → ℝ :=
  fun x => ∑ y, P x y * g x y

/-- Stationary one-step second moment of `g`. -/
private noncomputable def stepSq (P : Matrix V V ℝ) (π : V → ℝ) (g : V → V → ℝ) : ℝ :=
  ∑ x, π x * ∑ y, P x y * g x y ^ 2

/-- Accumulated drift `Σ_{i<k} P^i h`. -/
private noncomputable def driftSum (P : Matrix V V ℝ) (g : V → V → ℝ) (k : ℕ) : V → ℝ :=
  ∑ i ∈ range k, (P ^ i) *ᵥ drift P g

omit [DecidableEq V] in
private theorem npe_nonneg (P : Matrix V V ℝ) (π : V → ℝ) (g : V → V → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hπ : ∀ i, 0 ≤ π i) (n : ℕ) (f : V → ℝ → ℝ)
    (hf : ∀ i s, 0 ≤ f i s) : 0 ≤ networkPathExpectation P π g n f := by
  induction n generalizing f with
  | zero => exact Finset.sum_nonneg fun i _ => mul_nonneg (hπ i) (hf i 0)
  | succ n ih =>
    exact ih _ fun i s => Finset.sum_nonneg fun j _ => mul_nonneg (hP i j) (hf j _)

private theorem pow_mulVec_one (P : Matrix V V ℝ) (hRow : ∀ i, ∑ j, P i j = 1) (k : ℕ) :
    (P ^ k) *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    have h1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
      funext i; simp [Matrix.mulVec, dotProduct, hRow i]
    rw [h1, ih]

/-- Exact `n`-step expectation of a quadratic in the running sum. -/
private theorem npe_quad (P : Matrix V V ℝ) (π : V → ℝ) (g : V → V → ℝ)
    (hRow : ∀ i, ∑ j, P i j = 1) (hStat : ∀ j, ∑ i, π i * P i j = π j)
    (c : ℝ) (n : ℕ) (a b : V → ℝ) :
    networkPathExpectation (fun x y => P x y) π g n (fun i s => a i + b i * s + c * s ^ 2) =
      ∑ i, π i * a i + ∑ k ∈ range n, inflow P π g ⬝ᵥ ((P ^ k) *ᵥ b) +
        c * (n * stepSq P π g + 2 * ∑ k ∈ range n, inflow P π g ⬝ᵥ driftSum P g k) := by
  induction n generalizing a b with
  | zero => simp [networkPathExpectation]
  | succ n ih =>
    set a' : V → ℝ := fun i => ∑ j, P i j * (a j + b j * g i j + c * g i j ^ 2) with ha'
    set b' : V → ℝ := P *ᵥ b + (2 * c) • drift P g with hb'
    have hStep : (fun i s => ∑ j, P i j * (a j + b j * (s + g i j) + c * (s + g i j) ^ 2)) =
        fun i s => a' i + b' i * s + c * s ^ 2 := by
      funext i s
      have hTerm : ∀ j, P i j * (a j + b j * (s + g i j) + c * (s + g i j) ^ 2) =
          P i j * (a j + b j * g i j + c * g i j ^ 2) +
            (P i j * b j + 2 * c * (P i j * g i j)) * s + c * s ^ 2 * P i j := by
        intro j; ring
      rw [Finset.sum_congr rfl fun j _ => hTerm j, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hRow i,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [ha', hb', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, drift, Finset.mul_sum]
      ring
    have hUnfold : networkPathExpectation (fun x y => P x y) π g (n + 1) (fun i s => a i + b i * s + c * s ^ 2) =
        networkPathExpectation (fun x y => P x y) π g n (fun i s => a' i + b' i * s + c * s ^ 2) := by
      rw [← hStep]; rfl
    rw [hUnfold, ih]
    -- the new constant term
    have hA : ∑ i, π i * a' i =
        ∑ i, π i * a i + inflow P π g ⬝ᵥ b + c * stepSq P π g := by
      have hSplit : ∀ i, π i * a' i = ∑ j, π i * P i j * a j +
          ∑ j, π i * P i j * g i j * b j + c * (π i * ∑ j, P i j * g i j ^ 2) := by
        intro i
        simp only [ha', Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp only [hSplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, hStat j]
      · rw [Finset.sum_comm]
        simp only [inflow, dotProduct, Finset.sum_mul]
    have hB : ∀ k, inflow P π g ⬝ᵥ ((P ^ k) *ᵥ b') =
        inflow P π g ⬝ᵥ ((P ^ (k + 1)) *ᵥ b) +
          2 * c * (inflow P π g ⬝ᵥ ((P ^ k) *ᵥ drift P g)) := by
      intro k
      rw [hb', Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        Matrix.mulVec_mulVec, ← pow_succ, smul_eq_mul]
    have hG : ∀ k, driftSum P g (k + 1) = driftSum P g k + (P ^ k) *ᵥ drift P g := by
      intro k; simp [driftSum, Finset.sum_range_succ]
    simp only [hA, hB, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun k => inflow P π g ⬝ᵥ ((P ^ k) *ᵥ b)),
      Finset.sum_range_succ' (fun k => inflow P π g ⬝ᵥ driftSum P g k)]
    simp only [hG, dotProduct_add, Finset.sum_add_distrib, pow_zero, Matrix.one_mulVec]
    have h0 : driftSum P g 0 = 0 := by simp [driftSum]
    rw [h0, dotProduct_zero, ← Finset.mul_sum]
    push_cast
    ring

/-- Poisson factorial moments: `E[C(N, r)] = ρ^r / r!`. -/
private theorem poisson_choose_hasSum (ρ : ℝ≥0) (r : ℕ) :
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure ρ).real {n} * (n.choose r : ℝ))
      ((ρ : ℝ) ^ r / r.factorial) := by
  rw [← hasSum_nat_add_iff' r]
  have hZero : ∑ i ∈ range r,
      (ProbabilityTheory.poissonMeasure ρ).real {i} * (i.choose r : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]; simp
  rw [hZero, sub_zero]
  have hBase := (ProbabilityTheory.hasSum_one_poissonMeasure ρ).mul_left
    ((ρ : ℝ) ^ r / r.factorial)
  rw [mul_one] at hBase
  convert hBase using 1
  funext n
  rw [ProbabilityTheory.poissonMeasure_real_singleton]
  have hFact : ((n + r).factorial : ℝ) =
      ((n + r).choose r : ℝ) * n.factorial * r.factorial := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n r).symm
  have hC : ((n + r).choose r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left r n)).ne'
  rw [hFact, pow_add]
  field_simp

/-- Pascal step for binomial sums. -/
private theorem pascal_sum (f : ℕ → ℝ) (i : ℕ) :
    ∑ j ∈ range (i + 2), ((i + 1).choose j : ℝ) * f j =
      ∑ j ∈ range (i + 1), (i.choose j : ℝ) * f j +
        ∑ j ∈ range (i + 1), (i.choose j : ℝ) * f (j + 1) := by
  rw [Finset.sum_range_succ' _ (i + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [Finset.sum_range_succ (fun j => (i.choose (j + 1) : ℝ) * f (j + 1)),
    Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
    Finset.sum_range_succ' (fun j => (i.choose j : ℝ) * f j) i,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  ring

/-- Binomial expansion of `u (I + M)^i v`. -/
private theorem dot_binomial (M : Matrix V V ℝ) (u : V → ℝ) (i : ℕ) (v : V → ℝ) :
    u ⬝ᵥ (((1 + M) ^ i) *ᵥ v) =
      ∑ j ∈ range (i + 1), (i.choose j : ℝ) * (u ⬝ᵥ ((M ^ j) *ᵥ v)) := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ih,
      pascal_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_mulVec, ← pow_succ]
    ring

/-- `Σ_{k<n} Σ_{j≤k} C(k,j) α_j = Σ_{j<n} C(n,j+1) α_j`. -/
private theorem hockey_one (α : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, ∑ j ∈ range (k + 1), (k.choose j : ℝ) * α j =
      ∑ j ∈ range n, (n.choose (j + 1) : ℝ) * α j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun j => (n.choose (j + 1) : ℝ) * α j),
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    ring

/-- `Σ_{k<n} Σ_{j<k} C(k,j+1) α_j = Σ_{j<n} C(n,j+2) α_j`. -/
private theorem hockey_two (α : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, ∑ j ∈ range k, (k.choose (j + 1) : ℝ) * α j =
      ∑ j ∈ range n, (n.choose (j + 2) : ℝ) * α j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun j => (n.choose (j + 1) : ℝ) * α j),
      Finset.sum_range_succ (fun j => (n.choose (j + 1 + 1) : ℝ) * α j),
      Nat.choose_succ_self, Nat.choose_eq_zero_of_lt (by omega : n < n + 1 + 1)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    ring

/-- The accumulated drift pairing in binomial form, for `P = I + M`. -/
private theorem drift_pairing_binomial (M : Matrix V V ℝ) (u h : V → ℝ) (n : ℕ) :
    ∑ k ∈ range n, u ⬝ᵥ (∑ i ∈ range k, ((1 + M) ^ i) *ᵥ h) =
      ∑ j ∈ range n, (n.choose (j + 2) : ℝ) * (u ⬝ᵥ ((M ^ j) *ᵥ h)) := by
  have hInner : ∀ k, u ⬝ᵥ (∑ i ∈ range k, ((1 + M) ^ i) *ᵥ h) =
      ∑ j ∈ range k, (k.choose (j + 1) : ℝ) * (u ⬝ᵥ ((M ^ j) *ᵥ h)) := by
    intro k
    rw [dotProduct_sum]
    simp only [dot_binomial]
    exact hockey_one _ k
  simp only [hInner]
  exact hockey_two _ n

/-- Entries of matrix powers grow at most geometrically. -/
private theorem pow_entry_le (M : Matrix V V ℝ) (j : ℕ) (x y : V) :
    |(M ^ j) x y| ≤ (∑ a, ∑ b, |M a b|) ^ j := by
  induction j generalizing x y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply, pow_succ]
    calc |∑ z, (M ^ j) x z * M z y| ≤ ∑ z, |(M ^ j) x z * M z y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z, (∑ a, ∑ b, |M a b|) ^ j * |M z y| := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (ih x z) (abs_nonneg _)
      _ = (∑ a, ∑ b, |M a b|) ^ j * ∑ z, |M z y| := by rw [Finset.mul_sum]
      _ ≤ (∑ a, ∑ b, |M a b|) ^ j * ∑ a, ∑ b, |M a b| := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) _)
          exact Finset.sum_le_sum fun z _ =>
            Finset.single_le_sum (f := fun b => |M z b|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ y)

private theorem pairing_pow_le (M : Matrix V V ℝ) (u h : V → ℝ) (j : ℕ) :
    |u ⬝ᵥ ((M ^ j) *ᵥ h)| ≤
      (∑ x, ∑ y, |u x| * |h y|) * (∑ a, ∑ b, |M a b|) ^ j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  calc |∑ x, ∑ y, u x * ((M ^ j) x y * h y)| ≤ ∑ x, ∑ y, |u x * ((M ^ j) x y * h y)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x, ∑ y, |u x| * |h y| * (∑ a, ∑ b, |M a b|) ^ j := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_mul]
        have := pow_entry_le M j x y
        have h1 : 0 ≤ |u x| := abs_nonneg _
        have h2 : 0 ≤ |h y| := abs_nonneg _
        calc |u x| * (|(M ^ j) x y| * |h y|) = |u x| * |h y| * |(M ^ j) x y| := by ring
          _ ≤ |u x| * |h y| * (∑ a, ∑ b, |M a b|) ^ j :=
            mul_le_mul_of_nonneg_left this (mul_nonneg h1 h2)

omit [Fintype V] [DecidableEq V] in
/-- Interchange of the Poisson clock with the binomial expansion. -/
private theorem poisson_binomial_hasSum (ρ : ℝ≥0) (α : ℕ → ℝ) (K R : ℝ) (hK : 0 ≤ K)
    (hR : 0 ≤ R) (hα : ∀ j, |α j| ≤ K * R ^ j) :
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure ρ).real {n} *
        ∑ j ∈ range n, (n.choose (j + 2) : ℝ) * α j)
      (∑' j : ℕ, α j * ((ρ : ℝ) ^ (j + 2) / (j + 2).factorial)) := by
  set p : ℕ → ℝ := fun n => (ProbabilityTheory.poissonMeasure ρ).real {n} with hp
  have hp0 : ∀ n, 0 ≤ p n := fun n => by
    simp only [hp, ProbabilityTheory.poissonMeasure_real_singleton]; positivity
  set F : ℕ × ℕ → ℝ := fun q => p q.2 * (q.2.choose (q.1 + 2) : ℝ) * α q.1 with hF
  set G : ℕ × ℕ → ℝ := fun q => p q.2 * (q.2.choose (q.1 + 2) : ℝ) * (K * R ^ q.1) with hG
  have hG0 : 0 ≤ G := fun q => by
    simp only [hG, Pi.zero_apply]
    exact mul_nonneg (mul_nonneg (hp0 _) (Nat.cast_nonneg _)) (mul_nonneg hK (pow_nonneg hR _))
  have hRow : ∀ j, HasSum (fun n => G (j, n)) (K * R ^ j * ((ρ : ℝ) ^ (j + 2) / (j + 2).factorial)) := by
    intro j
    have := (poisson_choose_hasSum ρ (j + 2)).mul_right (K * R ^ j)
    convert this using 1
    ring
  have hGs : Summable G := by
    rw [summable_prod_of_nonneg hG0]
    refine ⟨fun j => (hRow j).summable, ?_⟩
    simp only [fun j => (hRow j).tsum_eq]
    have hBound := ((Real.summable_pow_div_factorial (R * ρ)).mul_left (K * (ρ : ℝ) ^ 2))
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hBound
    · positivity
    · have hFac : ((j.factorial : ℝ)) ≤ (j + 2).factorial := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hjpos : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
      have hnum : 0 ≤ K * R ^ j * (ρ : ℝ) ^ (j + 2) := by positivity
      calc K * R ^ j * ((ρ : ℝ) ^ (j + 2) / (j + 2).factorial)
          = K * R ^ j * (ρ : ℝ) ^ (j + 2) / (j + 2).factorial := by ring
        _ ≤ K * R ^ j * (ρ : ℝ) ^ (j + 2) / j.factorial :=
          div_le_div_of_nonneg_left hnum hjpos hFac
        _ = K * (ρ : ℝ) ^ 2 * ((R * ρ) ^ j / j.factorial) := by ring
  have hFs : Summable F := by
    refine Summable.of_norm_bounded hGs fun q => ?_
    simp only [hF, hG, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 _), Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hα _) (mul_nonneg (hp0 _) (Nat.cast_nonneg _))
  obtain ⟨A, hA⟩ := hFs
  have hCol : HasSum (fun j : ℕ => α j * ((ρ : ℝ) ^ (j + 2) / (j + 2).factorial)) A := by
    refine hA.prod_fiberwise fun j => ?_
    have := (poisson_choose_hasSum ρ (j + 2)).mul_right (α j)
    convert this using 1
    ring
  have hSwap : HasSum (fun q : ℕ × ℕ => p q.1 * (q.1.choose (q.2 + 2) : ℝ) * α q.2) A :=
    (Equiv.hasSum_iff (Equiv.prodComm ℕ ℕ)).mpr hA
  have hByN : HasSum (fun n : ℕ => p n * ∑ j ∈ range n, (n.choose (j + 2) : ℝ) * α j) A := by
    refine hSwap.prod_fiberwise fun n => ?_
    have hFin : HasSum (fun j : ℕ => p n * (n.choose (j + 2) : ℝ) * α j)
        (∑ j ∈ range n, p n * (n.choose (j + 2) : ℝ) * α j) := by
      refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
      have hjn : n < j + 2 := by
        have := Finset.mem_range.not.mp hj
        omega
      rw [Nat.choose_eq_zero_of_lt hjn, Nat.cast_zero, mul_zero, zero_mul]
    convert hFin using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← hCol.tsum_eq] at hByN
  exact hByN

/-! ### The uniformized kernel -/

private theorem kernel_apply (Q : Matrix V V ℝ) (Λ : ℝ) (x y : V) :
    uniformizedKernel Q Λ x y = (if x = y then 1 else 0) + Q x y / Λ := by
  simp [uniformizedKernel, Matrix.one_apply, div_eq_inv_mul]

private theorem kernel_row (Q : Matrix V V ℝ) (Λ : ℝ) (hRow : ∀ x, ∑ y, Q x y = 0) (x : V) :
    ∑ y, uniformizedKernel Q Λ x y = 1 := by
  simp only [kernel_apply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← Finset.sum_div, hRow x, zero_div, add_zero]

private theorem kernel_stat (Q : Matrix V V ℝ) (π : V → ℝ) (Λ : ℝ)
    (hStat : ∀ y, ∑ x, π x * Q x y = 0) (y : V) :
    ∑ x, π x * uniformizedKernel Q Λ x y = π y := by
  simp only [kernel_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have : ∑ x, π x * (Q x y / Λ) = (∑ x, π x * Q x y) / Λ := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_; ring
  rw [this, hStat y, zero_div, add_zero]

private theorem kernel_mul_pow (Q : Matrix V V ℝ) (Λ : ℝ) (g : V → V → ℝ)
    (hdiag : ∀ x, g x x = 0) (m : ℕ) (hm : m ≠ 0) (x y : V) :
    uniformizedKernel Q Λ x y * g x y ^ m = Q x y * g x y ^ m / Λ := by
  by_cases hxy : x = y
  · subst hxy; simp [hdiag, zero_pow hm]
  · simp [kernel_apply, hxy]; ring

private theorem poisson_mean_hasSum (ρ : ℝ≥0) :
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure ρ).real {n} * (n : ℝ)) (ρ : ℝ) := by
  have := poisson_choose_hasSum ρ 1
  simp only [Nat.choose_one_right, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at this
  exact this

/-- First moment of the skeleton current after `n` steps. -/
private theorem npe_mean (P : Matrix V V ℝ) (π : V → ℝ) (g : V → V → ℝ)
    (hRow : ∀ i, ∑ j, P i j = 1) (hStat : ∀ j, ∑ i, π i * P i j = π j) (n : ℕ) :
    networkPathExpectation (fun x y => P x y) π g n (fun _ s => s) =
      n * ∑ y, ∑ x, π x * P x y * g x y := by
  have hq := npe_quad P π g hRow hStat 0 n 0 (fun _ => 1)
  have hf : (fun (_ : V) (s : ℝ) => s) =
      fun i s => (0 : V → ℝ) i + (fun _ => (1 : ℝ)) i * s + 0 * s ^ 2 := by
    funext i s; simp
  rw [hf, hq]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, zero_mul, add_zero,
    pow_mulVec_one P hRow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp [inflow, dotProduct]

/-- Second moment of the skeleton current after `n` steps, for `P = I + M`. -/
private theorem npe_second (P M : Matrix V V ℝ) (hP : P = 1 + M) (π : V → ℝ) (g : V → V → ℝ)
    (hRow : ∀ i, ∑ j, P i j = 1) (hStat : ∀ j, ∑ i, π i * P i j = π j) (n : ℕ) :
    networkPathExpectation (fun x y => P x y) π g n (fun _ s => s ^ 2) =
      n * stepSq P π g + 2 * ∑ j ∈ range n, (n.choose (j + 2) : ℝ) *
        (inflow P π g ⬝ᵥ ((M ^ j) *ᵥ drift P g)) := by
  have hq := npe_quad P π g hRow hStat 1 n 0 0
  have hf : (fun (_ : V) (s : ℝ) => s ^ 2) =
      fun i s => (0 : V → ℝ) i + (0 : V → ℝ) i * s + 1 * s ^ 2 := by
    funext i s; simp
  have hb := drift_pairing_binomial M (inflow P π g) (drift P g) n
  rw [← hP] at hb
  rw [hf, hq, ← hb]
  simp [driftSum]

private theorem kernel_mean_rate (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ : ℝ)
    (hdiag : ∀ x, d x x = 0) :
    ∑ y, ∑ x, π x * uniformizedKernel Q Λ x y * d x y =
      (∑ x, ∑ y, π x * Q x y * d x y) / Λ := by
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have := kernel_mul_pow Q Λ d hdiag 1 one_ne_zero x y
  simp only [pow_one] at this
  rw [mul_assoc, this]; ring

/-- The uniformized mean current equals `T Σ π_x Q_xy d_xy`, whatever the rate `Λ`. -/
theorem jump_current_mean_formula (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ)
    (hRow : ∀ x, ∑ y, Q x y = 0) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hT : 0 ≤ T) :
    jumpCurrentExpect Q π d Λ T id = T * ∑ x, ∑ y, π x * Q x y * d x y := by
  have hdiag : ∀ x, d x x = 0 := fun x => by linarith [hAnti x x]
  have hρ : ((Real.toNNReal (Λ * T) : ℝ≥0) : ℝ) = Λ * T :=
    Real.coe_toNNReal _ (mul_nonneg hΛ.le hT)
  have hm1 := kernel_mean_rate Q π d Λ hdiag
  have hHas := (poisson_mean_hasSum (Real.toNNReal (Λ * T))).mul_right
    ((∑ x, ∑ y, π x * Q x y * d x y) / Λ)
  unfold jumpCurrentExpect
  simp only [id_eq, npe_mean (uniformizedKernel Q Λ) π d (kernel_row Q Λ hRow)
    (kernel_stat Q π Λ hStat), hm1]
  rw [show (fun n : ℕ => (ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * T))).real {n} *
      (n * ((∑ x, ∑ y, π x * Q x y * d x y) / Λ))) = fun n : ℕ =>
      (ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * T))).real {n} * n *
        ((∑ x, ∑ y, π x * Q x y * d x y) / Λ) from funext fun n => by ring, hHas.tsum_eq, hρ]
  field_simp

/-- The uniformized second moment, in a form free of `Λ`. -/
theorem jump_current_second_moment_hasSum (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ)
    (Λ T : ℝ) (hRow : ∀ x, ∑ y, Q x y = 0) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hT : 0 ≤ T) :
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * T))).real {n} *
        networkPathExpectation (fun x y => uniformizedKernel Q Λ x y) π d n (fun _ s => s ^ 2))
      (T * ∑ x, ∑ y, π x * Q x y * d x y ^ 2 +
        2 * ∑' j : ℕ, T ^ (j + 2) / (j + 2).factorial * currentCorrelation Q π d j) := by
  have hdiag : ∀ x, d x x = 0 := fun x => by linarith [hAnti x x]
  set M : Matrix V V ℝ := Λ⁻¹ • Q with hM
  set P : Matrix V V ℝ := uniformizedKernel Q Λ with hPdef
  have hP : P = 1 + M := rfl
  set ρ := Real.toNNReal (Λ * T)
  have hρ : (ρ : ℝ) = Λ * T := Real.coe_toNNReal _ (mul_nonneg hΛ.le hT)
  set u := inflow P π d
  set h := drift P d
  simp only [npe_second P M hP π d (kernel_row Q Λ hRow) (kernel_stat Q π Λ hStat)]
  have hα : ∀ j, |u ⬝ᵥ ((M ^ j) *ᵥ h)| ≤
      (∑ x, ∑ y, |u x| * |h y|) * (∑ a, ∑ b, |M a b|) ^ j :=
    pairing_pow_le M u h
  have h2 := poisson_binomial_hasSum ρ (fun j => u ⬝ᵥ ((M ^ j) *ᵥ h)) _ _
    (by positivity) (by positivity) hα
  have h1 := (poisson_mean_hasSum ρ).mul_right (stepSq P π d)
  have hSum := h1.add (h2.mul_left 2)
  convert hSum using 1
  · funext n; ring
  · -- identify the two terms with their generator forms
    have hStep : stepSq P π d = (∑ x, ∑ y, π x * Q x y * d x y ^ 2) / Λ := by
      unfold stepSq
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hPdef, kernel_mul_pow Q Λ d hdiag 2 two_ne_zero x y]; ring
    have hu : u = Λ⁻¹ • Matrix.vecMul π (currentFlux Q d) := by
      funext y
      simp only [u, inflow, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        currentFlux, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := kernel_mul_pow Q Λ d hdiag 1 one_ne_zero x y
      simp only [pow_one] at this
      rw [mul_assoc, hPdef, this]; ring
    have hh : h = Λ⁻¹ • (currentFlux Q d *ᵥ fun _ => (1 : ℝ)) := by
      funext x
      simp only [h, drift, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        currentFlux, Matrix.of_apply, Finset.mul_sum, mul_one]
      refine Finset.sum_congr rfl fun y _ => ?_
      have := kernel_mul_pow Q Λ d hdiag 1 one_ne_zero x y
      simp only [pow_one] at this
      rw [hPdef, this]; ring
    have hTerm : ∀ j : ℕ, u ⬝ᵥ ((M ^ j) *ᵥ h) * ((ρ : ℝ) ^ (j + 2) / (j + 2).factorial) =
        T ^ (j + 2) / (j + 2).factorial * currentCorrelation Q π d j := by
      intro j
      rw [hu, hh, hM, smul_pow, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, hρ]
      simp only [smul_eq_mul, currentCorrelation]
      have hΛ0 : Λ ≠ 0 := hΛ.ne'
      simp only [inv_pow]
      field_simp
      ring
    rw [hStep, tsum_congr hTerm, hρ]
    field_simp

/-! ### The virtual-perturbation score -/

/-- Edge score `(a_xy − a_yx)/(a_xy + a_yx)` with stationary one-way fluxes `a_xy = π_x Q_xy`. -/
private noncomputable def edgeScore (Q : Matrix V V ℝ) (π : V → ℝ) (x y : V) : ℝ :=
  (π x * Q x y - π y * Q y x) / (π x * Q x y + π y * Q y x)

/-- Rate-weighted edge score leaving `x`. -/
private noncomputable def scoreOut (Q : Matrix V V ℝ) (π : V → ℝ) (x : V) : ℝ :=
  ∑ y, Q x y * edgeScore Q π x y

/-- Score increments of the uniformized chain; the self-loop term restores zero drift. -/
private noncomputable def skeletonScore (Q : Matrix V V ℝ) (π : V → ℝ) (Λ : ℝ) (x y : V) : ℝ :=
  if x = y then -scoreOut Q π x / (Λ + Q x x) else edgeScore Q π x y

omit [Fintype V] [DecidableEq V] in
private theorem edgeScore_self (Q : Matrix V V ℝ) (π : V → ℝ) (x : V) :
    edgeScore Q π x x = 0 := by
  simp [edgeScore]

omit [Fintype V] [DecidableEq V] in
private theorem edgeScore_swap (Q : Matrix V V ℝ) (π : V → ℝ) (x y : V) :
    edgeScore Q π y x = -edgeScore Q π x y := by
  unfold edgeScore
  rw [add_comm (π y * Q y x), ← neg_div, neg_sub]

omit [Fintype V] [DecidableEq V] in
private theorem edgeScore_flux (Q : Matrix V V ℝ) (π : V → ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hPos : ∀ x, 0 < π x) (x y : V) :
    edgeScore Q π x y * (π x * Q x y + π y * Q y x) = π x * Q x y - π y * Q y x := by
  by_cases hxy : x = y
  · subst hxy; simp [edgeScore_self]
  have ha : 0 ≤ π x * Q x y := mul_nonneg (hPos x).le (hOff x y hxy)
  have hb : 0 ≤ π y * Q y x := mul_nonneg (hPos y).le (hOff y x (Ne.symm hxy))
  by_cases hs : π x * Q x y + π y * Q y x = 0
  · have h1 : π x * Q x y = 0 := by linarith
    have h2 : π y * Q y x = 0 := by linarith
    rw [hs, h1, h2]; ring
  · exact div_mul_cancel₀ _ hs

private theorem kernel_sum_left (Q : Matrix V V ℝ) (Λ : ℝ) (x : V) (w : V → ℝ) :
    ∑ y, uniformizedKernel Q Λ x y * w y = w x + (∑ y, Q x y * w y) / Λ := by
  simp only [kernel_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

private theorem kernel_sum_right (Q : Matrix V V ℝ) (Λ : ℝ) (y : V) (w : V → ℝ) :
    ∑ x, w x * uniformizedKernel Q Λ x y = w y + (∑ x, w x * Q x y) / Λ := by
  simp only [kernel_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The score has zero conditional mean (it is a likelihood score). -/
private theorem score_drift_zero (Q : Matrix V V ℝ) (π : V → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hEsc : ∀ x, 0 < Λ + Q x x) :
    drift (uniformizedKernel Q Λ) (skeletonScore Q π Λ) = 0 := by
  funext x
  simp only [drift, Pi.zero_apply]
  rw [kernel_sum_left Q Λ x (fun y => skeletonScore Q π Λ x y)]
  have hSum : ∑ y, Q x y * skeletonScore Q π Λ x y =
      scoreOut Q π x + Q x x * skeletonScore Q π Λ x x := by
    have hy : ∀ y, Q x y * skeletonScore Q π Λ x y = Q x y * edgeScore Q π x y +
        if x = y then Q x x * skeletonScore Q π Λ x x else 0 := by
      intro y
      by_cases hxy : x = y
      · subst hxy; simp [edgeScore_self]
      · simp [skeletonScore, hxy]
    rw [Finset.sum_congr rfl fun y _ => hy y, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [scoreOut]
  rw [hSum]
  have hx := (hEsc x).ne'
  simp only [skeletonScore, ite_true]
  field_simp
  ring

/-- Stationarity is preserved by the virtual perturbation: the score has zero inflow. -/
private theorem score_inflow_zero (Q : Matrix V V ℝ) (π : V → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hPos : ∀ x, 0 < π x) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hEsc : ∀ x, 0 < Λ + Q x x) :
    inflow (uniformizedKernel Q Λ) π (skeletonScore Q π Λ) = 0 := by
  funext y
  simp only [inflow, Pi.zero_apply]
  have hRe : ∀ x, π x * uniformizedKernel Q Λ x y * skeletonScore Q π Λ x y =
      (π x * skeletonScore Q π Λ x y) * uniformizedKernel Q Λ x y := fun x => by ring
  simp only [hRe]
  rw [kernel_sum_right Q Λ y (fun x => π x * skeletonScore Q π Λ x y)]
  -- the total edge-score inflow
  have hIn : ∑ x, π x * skeletonScore Q π Λ x y * Q x y =
      ∑ x, π x * Q x y * edgeScore Q π x y + π y * Q y y * skeletonScore Q π Λ y y := by
    have hx : ∀ x, π x * skeletonScore Q π Λ x y * Q x y = π x * Q x y * edgeScore Q π x y +
        if x = y then π y * Q y y * skeletonScore Q π Λ y y else 0 := by
      intro x
      by_cases hxy : x = y
      · subst hxy; simp [edgeScore_self]; ring
      · simp [skeletonScore, hxy]; ring
    rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hBal : ∑ x, π x * Q x y * edgeScore Q π x y = π y * scoreOut Q π y := by
    have hTerm : ∀ x, π x * Q x y * edgeScore Q π x y - π y * (Q y x * edgeScore Q π y x) =
        π x * Q x y - π y * Q y x := by
      intro x
      rw [edgeScore_swap Q π x y, ← edgeScore_flux Q π hOff hPos x y]; ring
    have hTot : ∑ x, (π x * Q x y * edgeScore Q π x y - π y * (Q y x * edgeScore Q π y x)) = 0 := by
      simp only [hTerm, Finset.sum_sub_distrib, hStat y, ← Finset.mul_sum, hRow y, mul_zero,
        sub_zero]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hTot
    unfold scoreOut
    linarith
  rw [hIn, hBal]
  have hy := (hEsc y).ne'
  have hΛ0 := hΛ.ne'
  simp only [skeletonScore, ite_true]
  field_simp
  ring

/-- Mixed one-step moment of current and score equals the mean current rate. -/
private theorem cross_eq_mean (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hPos : ∀ x, 0 < π x)
    (hAnti : ∀ x y, d y x = -d x y) :
    ∑ x, π x * ∑ y, uniformizedKernel Q Λ x y * (d x y * skeletonScore Q π Λ x y) =
      ∑ x, π x * ∑ y, uniformizedKernel Q Λ x y * d x y := by
  have hdiag : ∀ x, d x x = 0 := fun x => by linarith [hAnti x x]
  have hL : ∀ x y, uniformizedKernel Q Λ x y * (d x y * skeletonScore Q π Λ x y) =
      Q x y * d x y * edgeScore Q π x y / Λ := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp [hdiag, edgeScore_self]
    · simp [kernel_apply, skeletonScore, hxy]; ring
  have hR : ∀ x y, uniformizedKernel Q Λ x y * d x y = Q x y * d x y / Λ := by
    intro x y
    have := kernel_mul_pow Q Λ d hdiag 1 one_ne_zero x y
    simpa using this
  simp only [hL, hR, Finset.mul_sum]
  -- symmetrize both sides
  have hKey : ∑ x, ∑ y, π x * Q x y * d x y * edgeScore Q π x y =
      ∑ x, ∑ y, π x * Q x y * d x y := by
    have hA : 2 * ∑ x, ∑ y, π x * Q x y * d x y * edgeScore Q π x y =
        ∑ x, ∑ y, d x y * (π x * Q x y - π y * Q y x) := by
      rw [two_mul]
      nth_rewrite 2 [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hAnti x y, edgeScore_swap Q π x y, ← edgeScore_flux Q π hOff hPos x y]; ring
    have hB : 2 * ∑ x, ∑ y, π x * Q x y * d x y =
        ∑ x, ∑ y, d x y * (π x * Q x y - π y * Q y x) := by
      rw [two_mul]
      nth_rewrite 2 [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hAnti x y]; ring
    linarith
  have hL' : ∑ x, ∑ y, π x * (Q x y * d x y * edgeScore Q π x y / Λ) =
      (∑ x, ∑ y, π x * Q x y * d x y * edgeScore Q π x y) / Λ := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => ?_; ring
  have hR' : ∑ x, ∑ y, π x * (Q x y * d x y / Λ) = (∑ x, ∑ y, π x * Q x y * d x y) / Λ := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => ?_; ring
  rw [hL', hR', hKey]

/-- Fisher information of the skeleton score, per unit `Λ`. -/
private theorem score_information (Q : Matrix V V ℝ) (π : V → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hEsc : ∀ x, 0 < Λ + Q x x) :
    Λ * stepSq (uniformizedKernel Q Λ) π (skeletonScore Q π Λ) =
      ∑ x, π x * ∑ y, Q x y * edgeScore Q π x y ^ 2 +
        ∑ x, π x * (scoreOut Q π x ^ 2 / (Λ + Q x x)) := by
  unfold stepSq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [kernel_sum_left Q Λ x (fun y => skeletonScore Q π Λ x y ^ 2)]
  have hSq : ∑ y, Q x y * skeletonScore Q π Λ x y ^ 2 =
      ∑ y, Q x y * edgeScore Q π x y ^ 2 + Q x x * skeletonScore Q π Λ x x ^ 2 := by
    have hy : ∀ y, Q x y * skeletonScore Q π Λ x y ^ 2 = Q x y * edgeScore Q π x y ^ 2 +
        if x = y then Q x x * skeletonScore Q π Λ x x ^ 2 else 0 := by
      intro y
      by_cases hxy : x = y
      · subst hxy; simp [edgeScore_self]
      · simp [skeletonScore, hxy]
    rw [Finset.sum_congr rfl fun y _ => hy y, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  rw [hSq]
  have hx := (hEsc x).ne'
  have hΛ0 := hΛ.ne'
  simp only [skeletonScore, ite_true]
  field_simp
  ring

/-- The edge Fisher information is at most half the entropy production rate. -/
private theorem edge_information_le (Q : Matrix V V ℝ) (π : V → ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRev : ∀ x y, 0 < Q x y → 0 < Q y x)
    (hPos : ∀ x, 0 < π x) :
    2 * ∑ x, π x * ∑ y, Q x y * edgeScore Q π x y ^ 2 ≤
      ∑ x, ∑ y, if x = y then 0 else
        π x * Q x y * Real.log (π x * Q x y / (π y * Q y x)) := by
  set e : V → V → ℝ := fun x y => if x = y then 0 else
    π x * Q x y * Real.log (π x * Q x y / (π y * Q y x)) with he
  have hPair : ∀ x y, 2 * ((π x * Q x y + π y * Q y x) * edgeScore Q π x y ^ 2) ≤
      e x y + e y x := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp [he, edgeScore_self]
    have hyx : y ≠ x := Ne.symm hxy
    simp only [he, hxy, hyx, ite_false]
    rcases (hOff x y hxy).lt_or_eq with hQ | hQ
    · have hQ' := hRev x y hQ
      have ha : 0 < π x * Q x y := mul_pos (hPos x) hQ
      have hb : 0 < π y * Q y x := mul_pos (hPos y) hQ'
      have hInfo := network_score_information (E := Unit) (fun _ => π x * Q x y)
        (fun _ => π y * Q y x) (fun _ => ha) (fun _ => hb)
      simp only [Finset.univ_unique, Finset.sum_singleton] at hInfo
      have hLog : Real.log (π y * Q y x / (π x * Q x y)) =
          -Real.log (π x * Q x y / (π y * Q y x)) := by
        rw [← inv_div, Real.log_inv]
      rw [hLog]
      have hS : networkScore (π x * Q x y) (π y * Q y x) = edgeScore Q π x y := rfl
      rw [hS] at hInfo
      nlinarith [hInfo]
    · have hQ' : Q y x = 0 := by
        by_contra hne
        have := hRev y x (lt_of_le_of_ne (hOff y x hyx) (Ne.symm hne))
        linarith
      rw [← hQ, hQ']; simp [edgeScore]
  have hLHS : 2 * ∑ x, π x * ∑ y, Q x y * edgeScore Q π x y ^ 2 =
      (∑ x, ∑ y, 2 * ((π x * Q x y + π y * Q y x) * edgeScore Q π x y ^ 2)) / 2 := by
    have hSw : ∑ x, ∑ y, π y * Q y x * edgeScore Q π x y ^ 2 =
        ∑ x, ∑ y, π x * Q x y * edgeScore Q π x y ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [edgeScore_swap Q π y x]; ring
    have hExp : ∑ x, ∑ y, 2 * ((π x * Q x y + π y * Q y x) * edgeScore Q π x y ^ 2) =
        2 * (∑ x, ∑ y, π x * Q x y * edgeScore Q π x y ^ 2 +
          ∑ x, ∑ y, π y * Q y x * edgeScore Q π x y ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_; ring
    rw [hExp, hSw]
    have : ∀ x, π x * ∑ y, Q x y * edgeScore Q π x y ^ 2 =
        ∑ y, π x * Q x y * edgeScore Q π x y ^ 2 := fun x => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; ring
    simp only [this]
    ring
  have hRHS : ∑ x, ∑ y, (e x y + e y x) = 2 * ∑ x, ∑ y, e x y := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y => e y x)]
    ring
  have hSum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hPair x y
  rw [hLHS]
  rw [hRHS] at hSum
  linarith

/-! ### Cramér–Rao bound for the uniformized model -/

/-- Centered second moment of the score-perturbed skeleton sum. -/
private theorem npe_centered (P : Matrix V V ℝ) (π : V → ℝ) (d ζ : V → V → ℝ)
    (hRow : ∀ i, ∑ j, P i j = 1) (hStat : ∀ j, ∑ i, π i * P i j = π j)
    (hIn : inflow P π ζ = 0) (hDr : drift P ζ = 0) (μ t : ℝ) (n : ℕ) :
    networkPathExpectation (fun x y => P x y) π (fun x y => d x y + t * ζ x y) n
        (fun _ s => (s - μ) ^ 2) =
      networkPathExpectation (fun x y => P x y) π d n (fun _ s => s ^ 2)
        - 2 * μ * (n * ∑ y, ∑ x, π x * P x y * d x y) + μ ^ 2 * ∑ i, π i
        + n * (stepSq P π (fun x y => d x y + t * ζ x y) - stepSq P π d) := by
  have hInG : inflow P π (fun x y => d x y + t * ζ x y) = inflow P π d := by
    funext y
    have h0 := congrFun hIn y
    simp only [inflow, Pi.zero_apply] at h0
    simp only [inflow, mul_add, Finset.sum_add_distrib]
    have : ∑ x, π x * P x y * (t * ζ x y) = t * ∑ x, π x * P x y * ζ x y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, h0, mul_zero, add_zero]
  have hDrG : drift P (fun x y => d x y + t * ζ x y) = drift P d := by
    funext x
    have h0 := congrFun hDr x
    simp only [drift, Pi.zero_apply] at h0
    simp only [drift, mul_add, Finset.sum_add_distrib]
    have : ∑ y, P x y * (t * ζ x y) = t * ∑ y, P x y * ζ x y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, h0, mul_zero, add_zero]
  have hDS : ∀ k, driftSum P (fun x y => d x y + t * ζ x y) k = driftSum P d k := fun k => by
    simp only [driftSum, hDrG]
  have hq1 := npe_quad P π (fun x y => d x y + t * ζ x y) hRow hStat 1 n
    (fun _ => μ ^ 2) (fun _ => -2 * μ)
  have hq0 := npe_quad P π d hRow hStat 1 n 0 0
  have hf1 : (fun (_ : V) (s : ℝ) => (s - μ) ^ 2) = fun i s =>
      (fun _ => μ ^ 2 : V → ℝ) i + (fun _ => -2 * μ : V → ℝ) i * s + 1 * s ^ 2 := by
    funext i s; ring
  have hf0 : (fun (_ : V) (s : ℝ) => s ^ 2) =
      fun i s => (0 : V → ℝ) i + (0 : V → ℝ) i * s + 1 * s ^ 2 := by
    funext i s; simp
  have hConst : ∀ k, (P ^ k) *ᵥ (fun _ => -2 * μ) = fun _ => -2 * μ := by
    intro k
    have : (fun _ : V => -2 * μ) = (-2 * μ) • (fun _ : V => (1 : ℝ)) := by
      funext; simp
    rw [this, Matrix.mulVec_smul, pow_mulVec_one P hRow]
  have hc : inflow P π d ⬝ᵥ (fun _ => -2 * μ) = -2 * μ * ∑ y, ∑ x, π x * P x y * d x y := by
    simp only [dotProduct, inflow]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hf1, hq1, hf0, hq0, hInG]
  simp only [hDS, hConst, hc, Matrix.mulVec_zero, dotProduct_zero, Finset.sum_const_zero,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Pi.zero_apply, mul_zero,
    ← Finset.sum_mul]
  ring

/-- Cauchy–Schwarz with the virtual-perturbation score at one uniformization rate. -/
private theorem uncertainty_at (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hPos : ∀ x, 0 < π x) (hNorm : ∑ x, π x = 1) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hEsc : ∀ x, 0 < Λ + Q x x) (hT : 0 ≤ T)
    (μ X : ℝ) (hμ : μ = T * ∑ x, ∑ y, π x * Q x y * d x y)
    (hX : X = T * ∑ x, ∑ y, π x * Q x y * d x y ^ 2 +
        2 * ∑' j : ℕ, T ^ (j + 2) / (j + 2).factorial * currentCorrelation Q π d j) :
    0 ≤ X - μ ^ 2 ∧
      μ ^ 2 ≤ T * (∑ x, π x * ∑ y, Q x y * edgeScore Q π x y ^ 2 +
        ∑ x, π x * (scoreOut Q π x ^ 2 / (Λ + Q x x))) * (X - μ ^ 2) := by
  have hdiag : ∀ x, d x x = 0 := fun x => by linarith [hAnti x x]
  set P : Matrix V V ℝ := uniformizedKernel Q Λ with hPdef
  set ζ := skeletonScore Q π Λ with hζ
  set ρ := Real.toNNReal (Λ * T)
  have hρ : (ρ : ℝ) = Λ * T := Real.coe_toNNReal _ (mul_nonneg hΛ.le hT)
  have hRowP := kernel_row Q Λ hRow
  have hStatP := kernel_stat Q π Λ hStat
  have hP0 : ∀ i j, 0 ≤ P i j := by
    intro i j
    rw [hPdef, kernel_apply]
    by_cases hij : i = j
    · subst hij
      have : 0 < 1 + Q i i / Λ := by
        have := hEsc i
        rw [show 1 + Q i i / Λ = (Λ + Q i i) / Λ by field_simp]
        positivity
      simpa using this.le
    · simp only [hij, ite_false, zero_add]
      exact div_nonneg (hOff i j hij) hΛ.le
  have hIn := score_inflow_zero Q π Λ hΛ hOff hRow hPos hStat hEsc
  have hDr := score_drift_zero Q π Λ hΛ hEsc
  set m1 := ∑ y, ∑ x, π x * P x y * d x y with hm1
  have hm1v : m1 = (∑ x, ∑ y, π x * Q x y * d x y) / Λ := kernel_mean_rate Q π d Λ hdiag
  have hρm1 : (ρ : ℝ) * m1 = μ := by rw [hρ, hm1v, hμ]; field_simp
  set cross := ∑ x, π x * ∑ y, P x y * (d x y * ζ x y) with hcross
  have hcross1 : cross = m1 := by
    rw [hcross, cross_eq_mean Q π d Λ hOff hPos hAnti, hm1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  have hStepT : ∀ t, stepSq P π (fun x y => d x y + t * ζ x y) - stepSq P π d =
      2 * t * cross + t ^ 2 * stepSq P π ζ := by
    intro t
    unfold stepSq
    rw [hcross, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hXs := jump_current_second_moment_hasSum Q π d Λ T hRow hStat hAnti hΛ hT
  rw [← hX] at hXs
  have hN := poisson_mean_hasSum ρ
  have h1 : HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure ρ).real {n}) 1 := by
    have := poisson_choose_hasSum ρ 0
    simpa using this
  have hQuad : ∀ t : ℝ, 0 ≤ ((ρ : ℝ) * stepSq P π ζ) * (t * t) + (2 * μ) * t + (X - μ ^ 2) := by
    intro t
    have hSum := (hXs.add (hN.mul_right (-2 * μ * m1 + (2 * t * cross + t ^ 2 * stepSq P π ζ)))).add
      (h1.mul_right (μ ^ 2 * ∑ i, π i))
    have hTerm : ∀ n : ℕ, (ProbabilityTheory.poissonMeasure ρ).real {n} *
        networkPathExpectation (fun x y => P x y) π (fun x y => d x y + t * ζ x y) n
          (fun _ s => (s - μ) ^ 2) =
        (ProbabilityTheory.poissonMeasure ρ).real {n} *
            networkPathExpectation (fun x y => P x y) π d n (fun _ s => s ^ 2) +
          (ProbabilityTheory.poissonMeasure ρ).real {n} * n *
            (-2 * μ * m1 + (2 * t * cross + t ^ 2 * stepSq P π ζ)) +
          (ProbabilityTheory.poissonMeasure ρ).real {n} * (μ ^ 2 * ∑ i, π i) := by
      intro n
      rw [npe_centered P π d ζ hRowP hStatP hIn hDr μ t n, hStepT t, ← hm1]
      ring
    have hSum' : HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure ρ).real {n} *
        networkPathExpectation (fun x y => P x y) π (fun x y => d x y + t * ζ x y) n
          (fun _ s => (s - μ) ^ 2))
        (X + (ρ : ℝ) * (-2 * μ * m1 + (2 * t * cross + t ^ 2 * stepSq P π ζ)) +
          1 * (μ ^ 2 * ∑ i, π i)) := by
      convert hSum using 1
      funext n
      exact hTerm n
    have hNonneg : 0 ≤ X + (ρ : ℝ) * (-2 * μ * m1 + (2 * t * cross + t ^ 2 * stepSq P π ζ)) +
        1 * (μ ^ 2 * ∑ i, π i) := by
      refine hSum'.nonneg fun n => mul_nonneg ?_ ?_
      · rw [ProbabilityTheory.poissonMeasure_real_singleton]; positivity
      · exact npe_nonneg _ π _ (fun i j => hP0 i j) (fun i => (hPos i).le) n _
          (fun _ s => sq_nonneg _)
    rw [hNorm, hcross1] at hNonneg
    have : (ρ : ℝ) * (-2 * μ * m1 + (2 * t * m1 + t ^ 2 * stepSq P π ζ)) =
        -2 * μ * ((ρ : ℝ) * m1) + 2 * t * ((ρ : ℝ) * m1) + (ρ : ℝ) * stepSq P π ζ * t ^ 2 := by
      ring
    rw [this, hρm1] at hNonneg
    nlinarith [hNonneg]
  have hVar : 0 ≤ X - μ ^ 2 := by simpa using hQuad 0
  have hDisc := discrim_le_zero hQuad
  rw [discrim] at hDisc
  have hInfo := score_information Q π Λ hΛ hEsc
  rw [← hPdef, ← hζ] at hInfo
  refine ⟨hVar, ?_⟩
  have hρs : (ρ : ℝ) * stepSq P π ζ = T * (∑ x, π x * ∑ y, Q x y * edgeScore Q π x y ^ 2 +
      ∑ x, π x * (scoreOut Q π x ^ 2 / (Λ + Q x x))) := by
    rw [hρ, ← hInfo]; ring
  rw [← hρs]
  nlinarith [hDisc]

/-- The finite-time TUR for the stationary counting current (cross-multiplied form). -/
theorem markov_jump_current_uncertainty (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ)
    (Λ T : ℝ) (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x) (hNorm : ∑ x, π x = 1)
    (hStat : ∀ y, ∑ x, π x * Q x y = 0) (hAnti : ∀ x y, d y x = -d x y)
    (hΛ : 0 < Λ) (hT : 0 ≤ T) :
    2 * jumpCurrentMean Q π d Λ T ^ 2 ≤
      jumpCurrentVariance Q π d Λ T * (T * markovEntropyRate Q π) := by
  set μ := T * ∑ x, ∑ y, π x * Q x y * d x y with hμ
  set X := T * ∑ x, ∑ y, π x * Q x y * d x y ^ 2 +
    2 * ∑' j : ℕ, T ^ (j + 2) / (j + 2).factorial * currentCorrelation Q π d j with hX
  have hMean : jumpCurrentMean Q π d Λ T = μ :=
    jump_current_mean_formula Q π d Λ T hRow hStat hAnti hΛ hT
  have hSecond : jumpCurrentExpect Q π d Λ T (fun s => s ^ 2) = X :=
    (jump_current_second_moment_hasSum Q π d Λ T hRow hStat hAnti hΛ hT).tsum_eq
  have hVarEq : jumpCurrentVariance Q π d Λ T = X - μ ^ 2 := by
    unfold jumpCurrentVariance; rw [hSecond, hMean]
  rw [hMean, hVarEq]
  set A := ∑ x, π x * ∑ y, Q x y * edgeScore Q π x y ^ 2 with hA
  set R : ℝ → ℝ := fun L => ∑ x, π x * (scoreOut Q π x ^ 2 / (L + Q x x)) with hR
  have hEnt : 2 * A ≤ markovEntropyRate Q π := edge_information_le Q π hOff hRev hPos
  set E := ∑ x, |Q x x| + 1 with hE
  have hBound : ∀ L, E ≤ L → 2 * μ ^ 2 ≤
      (X - μ ^ 2) * (T * markovEntropyRate Q π) + 2 * (T * (X - μ ^ 2)) * R L := by
    intro L hL
    have hEsc : ∀ x, 0 < L + Q x x := by
      intro x
      have h1 : |Q x x| ≤ ∑ y, |Q y y| :=
        Finset.single_le_sum (f := fun y => |Q y y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
      have h2 := neg_abs_le (Q x x)
      linarith
    have hLpos : 0 < L := by
      have : 0 ≤ ∑ y, |Q y y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    obtain ⟨hVar, hCR⟩ := uncertainty_at Q π d L T hOff hRow hPos hNorm hStat hAnti hLpos hEsc hT
      μ X hμ hX
    have hTV : 0 ≤ T * (X - μ ^ 2) := mul_nonneg hT hVar
    nlinarith [mul_le_mul_of_nonneg_left hEnt hTV]
  -- let the uniformization rate tend to infinity
  have hRlim : Filter.Tendsto R Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun L : ℝ => ∑ x, π x * (scoreOut Q π x ^ 2 / (L + Q x x)))
        Filter.atTop (nhds (∑ _x : V, (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun x _ => ?_
      have hden : Filter.Tendsto (fun L : ℝ => L + Q x x) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id
      simpa using (tendsto_const_nhds.div_atTop hden).const_mul (π x)
    simpa using this
  have hLim : Filter.Tendsto (fun L => (X - μ ^ 2) * (T * markovEntropyRate Q π) +
      2 * (T * (X - μ ^ 2)) * R L) Filter.atTop
      (nhds ((X - μ ^ 2) * (T * markovEntropyRate Q π) + 2 * (T * (X - μ ^ 2)) * 0)) :=
    tendsto_const_nhds.add (hRlim.const_mul _)
  rw [mul_zero, add_zero] at hLim
  exact ge_of_tendsto hLim (Filter.eventually_atTop.mpr ⟨E, hBound⟩)

/-- Ratio form `Var(J_T)/⟨J_T⟩² ≥ 2/(T σ)`. -/
theorem markov_jump_current_uncertainty_ratio (Q : Matrix V V ℝ) (π : V → ℝ)
    (d : V → V → ℝ) (Λ T : ℝ) (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x) (hNorm : ∑ x, π x = 1)
    (hStat : ∀ y, ∑ x, π x * Q x y = 0) (hAnti : ∀ x y, d y x = -d x y)
    (hΛ : 0 < Λ) (hT : 0 ≤ T) (hMean : jumpCurrentMean Q π d Λ T ≠ 0)
    (hσ : 0 < T * markovEntropyRate Q π) :
    2 / (T * markovEntropyRate Q π) ≤
      jumpCurrentVariance Q π d Λ T / jumpCurrentMean Q π d Λ T ^ 2 := by
  have hCross := markov_jump_current_uncertainty Q π d Λ T hOff hRow hRev hPos hNorm hStat hAnti
    hΛ hT
  rw [div_le_div_iff₀ hσ (pow_pos (abs_pos.mpr hMean) 2 |>.trans_eq (sq_abs _))]
  linarith

end Proofs

end Coelestis.Nonequilibrium
