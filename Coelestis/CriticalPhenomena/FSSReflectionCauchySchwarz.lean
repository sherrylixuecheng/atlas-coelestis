import Mathlib

/-!
# CP-18 · Finite reflection positivity of the exponential cross-coupling

For finitely many configurations with real boundary coordinates, the
kernel exp(Σ Jᵢ xᵢ yᵢ), with Jᵢ ≥ 0, is positive semidefinite.
For one coordinate expand the exponential into squared moments.
For several coordinates combine the kernels by the Schur product theorem.
The result covers arbitrary real boundary vectors, including components
of O(N) spins, sampled on a finite set. Passing to Gibbs measures on
continuous spins and deriving the infrared bound require further steps.
-/

section

set_option autoImplicit false
open Matrix
open scoped BigOperators Matrix

namespace Coelestis.CriticalPhenomena

theorem fss_exp_rank_one_kernel {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (Matrix.of fun i j => Real.exp (u i * u j)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [Matrix.conjTranspose_apply, mul_comm]
  intro x
  rw [star_trivial]
  change 0 ≤ ∑ i, x i * ∑ j, Real.exp (u i * u j) * x j
  let term (n : ℕ) (i j : ι) :=
    x i * ((u i * u j) ^ n / (n.factorial : ℝ)) * x j
  have hterm (i j : ι) :
      HasSum (fun n => term n i j) (x i * Real.exp (u i * u j) * x j) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (((NormedSpace.expSeries_div_hasSum_exp (u i * u j)).mul_left (x i)).mul_right (x j))
  have hsum :
      HasSum (fun n => ∑ i, ∑ j, term n i j)
        (∑ i, ∑ j, x i * Real.exp (u i * u j) * x j) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ => hterm i j))
  have hsquare (n : ℕ) :
      (∑ i, ∑ j, term n i j) = (∑ i, x i * (u i) ^ n) ^ 2 / (n.factorial : ℝ) := by
    rw [pow_two, Finset.sum_mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [term]
    rw [mul_pow]
    ring
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [← hsum.tsum_eq]
  exact tsum_nonneg (fun n => by rw [hsquare]; positivity)

theorem fss_reflection_kernel {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (J : κ → ℝ) (hJ : ∀ k ∈ S, 0 ≤ J k) (u : κ → ι → ℝ) :
    (Matrix.of fun i j => Real.exp (∑ k ∈ S, J k * (u k i * u k j))).PosSemidef := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using fss_exp_rank_one_kernel (fun _ : ι => 0)
  | insert k S hk ih =>
    have hRest : ∀ j ∈ S, 0 ≤ J j := fun j hj => hJ j (Finset.mem_insert_of_mem hj)
    have hK :
        (Matrix.of fun i j => Real.exp (J k * (u k i * u k j))).PosSemidef := by
      have hJk := hJ k (Finset.mem_insert_self _ _)
      convert fss_exp_rank_one_kernel (fun i => Real.sqrt (J k) * u k i) using 1
      ext i j
      apply congrArg Real.exp
      calc
        _ = Real.sqrt (J k) ^ 2 * (u k i * u k j) := by rw [Real.sq_sqrt hJk]
        _ = _ := by ring
    have hS := ih hRest
    convert hK.hadamard hS using 1
    ext i j
    simp [Finset.sum_insert hk, Real.exp_add, Matrix.hadamard_apply]

end Coelestis.CriticalPhenomena

namespace Coelestis.CriticalPhenomena

theorem fss_reflection_kernel_diag_nonneg {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (J : κ → ℝ) (hJ : ∀ k ∈ S, 0 ≤ J k) (u : κ → ι → ℝ)
    (i : ι) :
    0 ≤ Real.exp (∑ k ∈ S, J k * (u k i * u k i)) := by
  positivity

end Coelestis.CriticalPhenomena

end

/-!
# CP-18 · Cauchy–Schwarz for a finite reflected Gibbs weight

The cross-reflection exponential kernel and the weights of either
half define a positive quadratic form. Apply its discriminant to
compare the partition weight with mismatched halves to the two
weights with identical reflected halves. This is the two-half
reflection step of chessboard estimates. Iteration on the lattice
and the infinite-volume infrared conclusion are separate.
-/

section

set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators

namespace Coelestis.CriticalPhenomena

theorem fss_reflection_cauchy_schwarz {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (J : κ → ℝ) (hJ : ∀ k ∈ S, 0 ≤ J k) (u : κ → ι → ℝ)
    (a b : ι → ℝ) :
    let K : Matrix ι ι ℝ :=
      Matrix.of fun i j => Real.exp (∑ k ∈ S, J k * (u k i * u k j))
    (a ⬝ᵥ (K *ᵥ b)) ^ 2 ≤ (a ⬝ᵥ (K *ᵥ a)) * (b ⬝ᵥ (K *ᵥ b)) := by
  intro K
  have hK : K.PosSemidef := fss_reflection_kernel S J hJ u
  have hsym : Kᵀ = K := by
    ext i j
    simpa [Matrix.transpose_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hK.isHermitian.eq i) j
  have hflip : b ⬝ᵥ (K *ᵥ a) = a ⬝ᵥ (K *ᵥ b) := by
    have h := Matrix.dotProduct_transpose_mulVec (A := K) (x := a) (y := b)
    rw [hsym] at h
    exact h.symm
  have hquad (t : ℝ) :
      0 ≤ (a ⬝ᵥ (K *ᵥ a)) * (t * t) + 2 * (a ⬝ᵥ (K *ᵥ b)) * t +
        (b ⬝ᵥ (K *ᵥ b)) := by
    have h := hK.dotProduct_mulVec_nonneg (t • a + b)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hflip] at h
    nlinarith only [h]
  have h := discrim_le_zero hquad
  unfold discrim at h
  nlinarith only [h]

theorem fss_reflection_quadratic_nonneg {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (J : κ → ℝ) (hJ : ∀ k ∈ S, 0 ≤ J k) (u : κ → ι → ℝ)
    (a : ι → ℝ) :
    0 ≤ a ⬝ᵥ ((Matrix.of fun i j =>
      Real.exp (∑ k ∈ S, J k * (u k i * u k j))) *ᵥ a) := by
  exact (fss_reflection_kernel S J hJ u).dotProduct_mulVec_nonneg a

end Coelestis.CriticalPhenomena

end
