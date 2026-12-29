import Coelestis.QuantumInformation.LoccTreeMonotone
import ThreeQubitMajorization.Basic

/-!
# Spectral majorization under finite adaptive pure-state LOCC · QI-16

A complete local measurement tree acts on a bipartite coefficient matrix.
Its positive spectral tails, with thresholds scaled by the branch probability,
can only increase on average. If every terminal branch is proportional to a
normalized target, this gives all Schmidt majorization inequalities.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix ThreeQubitMajorization
open scoped ComplexOrder

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- On every branch the terminal coefficient matrix is a scalar multiple of the target. -/
def LOCCTree.allLeavesOnRay : LOCCTree m n → Matrix m n ℂ → Matrix m n ℂ → Prop
  | .leaf, Ψ, Φ => ∃ z : ℂ, Ψ = z • Φ
  | .alice M _ next, Ψ, Φ => ∀ j, (next j).allLeavesOnRay (M j * Ψ) Φ
  | .bob N _ next, Ψ, Φ => ∀ j, (next j).allLeavesOnRay (Ψ * (N j)ᵀ) Φ

/-- Positive spectral tail with threshold scaled by the unnormalized state weight. -/
noncomputable def loccSchmidtTail (t : ℝ) (Ψ : Matrix m n ℂ) : ℝ :=
  posTrace (isHermitian_sub_real_one (isHermitian_conjTranspose_mul_self Ψ)
    (t * (Ψᴴ * Ψ).trace.re))

private theorem posTrace_congr {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    posTrace hA = posTrace hB := by
  subst B
  rfl

private theorem gram_posTrace_eq (Ψ : Matrix m n ℂ) {s : ℝ} (hs : 0 ≤ s) :
    posTrace (isHermitian_sub_real_one (isHermitian_conjTranspose_mul_self Ψ) s) =
      posTrace (isHermitian_sub_real_one (isHermitian_mul_conjTranspose_self Ψ) s) := by
  classical
  let hL := isHermitian_mul_conjTranspose_self Ψ
  let hR := isHermitian_conjTranspose_mul_self Ψ
  have hRoots := congrArg Polynomial.roots (Matrix.charpoly_mul_comm' Ψ Ψᴴ)
  have hLne : (Ψ * Ψᴴ).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hRne : (Ψᴴ * Ψ).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hLne),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hRne),
    Polynomial.roots_X_pow, Polynomial.roots_X_pow,
    Multiset.nsmul_singleton, Multiset.nsmul_singleton,
    hL.roots_charpoly_eq_eigenvalues₀, hR.roots_charpoly_eq_eigenvalues₀] at hRoots
  have hSum := congrArg (fun roots : Multiset ℂ => (roots.map fun z => max (z.re - s) 0).sum)
    hRoots
  have hz : max (-s) 0 = 0 := max_eq_right (neg_nonpos.mpr hs)
  rw [posTrace_sub_scalar_eq, posTrace_sub_scalar_eq]
  simpa [Function.comp_def, hz, hL, hR, Finset.sum] using hSum.symm

private theorem trace_gram_nonnegative (Ψ : Matrix m n ℂ) : 0 ≤ (Ψᴴ * Ψ).trace.re := by
  rw [re_trace_eq_sum_eigenvalues (isHermitian_conjTranspose_mul_self Ψ)]
  exact Finset.sum_nonneg fun i _ => Matrix.eigenvalues_conjTranspose_mul_self_nonneg Ψ i

private theorem loccSchmidtTail_left (t : ℝ) (ht : 0 ≤ t) (Ψ : Matrix m n ℂ) :
    loccSchmidtTail t Ψ = posTrace
      (isHermitian_sub_real_one (isHermitian_mul_conjTranspose_self Ψ)
        (t * (Ψ * Ψᴴ).trace.re)) := by
  unfold loccSchmidtTail
  rw [Matrix.trace_mul_comm Ψ Ψᴴ]
  exact gram_posTrace_eq Ψ (mul_nonneg ht (trace_gram_nonnegative Ψ))

private theorem trace_scaled_gram {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℝ) :
    (((c : ℂ) • A).trace).re = c * A.trace.re := by
  rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
  simp

private theorem tail_of_sum {ι : Type} [Fintype ι] [DecidableEq ι] {j : Type} [Fintype j]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (F : j → Matrix ι ι ℂ)
    (hF : ∀ i, (F i).IsHermitian) (hSum : A = ∑ i, F i) (t : ℝ) :
    posTrace (isHermitian_sub_real_one hA (t * A.trace.re)) ≤
      ∑ i, posTrace (isHermitian_sub_real_one (hF i) (t * (F i).trace.re)) := by
  let G := fun i => F i - ((t * (F i).trace.re : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
  have hG (i : j) : (G i).IsHermitian := isHermitian_sub_real_one (hF i) _
  have hEq : A - ((t * A.trace.re : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) = ∑ i, G i := by
    dsimp [G]
    rw [hSum, Finset.sum_sub_distrib, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum,
      Finset.sum_smul]
  rw [posTrace_congr _ (isHermitian_sum Finset.univ G (fun i _ => hG i)) hEq]
  exact posTrace_sum_le Finset.univ G hG

private theorem alice_gram_sum {k : ℕ} (M : Fin k → Matrix m m ℂ)
    (hM : ∑ j, (M j)ᴴ * M j = 1) (Ψ : Matrix m n ℂ) :
    Ψᴴ * Ψ = ∑ j, (M j * Ψ)ᴴ * (M j * Ψ) := by
  calc
    Ψᴴ * Ψ = Ψᴴ * (∑ j, (M j)ᴴ * M j) * Ψ := by rw [hM, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem bob_gram_sum {k : ℕ} (N : Fin k → Matrix n n ℂ)
    (hN : ∑ j, (N j)ᴴ * N j = 1) (Ψ : Matrix m n ℂ) :
    Ψ * Ψᴴ = ∑ j, (Ψ * (N j)ᵀ) * (Ψ * (N j)ᵀ)ᴴ := by
  have hT : ∑ j, (N j)ᵀ * ((N j)ᵀ)ᴴ = 1 := by
    have h := congrArg Matrix.transpose hN
    rw [Matrix.transpose_sum, Matrix.transpose_one] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_mul]; rfl
  calc
    Ψ * Ψᴴ = Ψ * (∑ j, (N j)ᵀ * ((N j)ᵀ)ᴴ) * Ψᴴ := by rw [hT, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem loccSchmidtTail_smul (t : ℝ) (z : ℂ) (Ψ : Matrix m n ℂ) :
    loccSchmidtTail t (z • Ψ) = Complex.normSq z * loccSchmidtTail t Ψ := by
  have hz : star z * z = (Complex.normSq z : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have hGram : (z • Ψ)ᴴ * (z • Ψ) = (Complex.normSq z : ℂ) • (Ψᴴ * Ψ) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz]
  have hScaled : (z • Ψ)ᴴ * (z • Ψ) -
      ((t * ((z • Ψ)ᴴ * (z • Ψ)).trace.re : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
      Complex.normSq z • (Ψᴴ * Ψ - ((t * (Ψᴴ * Ψ).trace.re : ℝ) : ℂ) • 1) := by
    have hSmul (A : Matrix n n ℂ) : Complex.normSq z • A = (Complex.normSq z : ℂ) • A := by
      ext i j
      simp [Complex.real_smul]
    rw [hGram, trace_scaled_gram, hSmul, smul_sub, smul_smul, ← Complex.ofReal_mul]
    rw [show t * (Complex.normSq z * (Ψᴴ * Ψ).trace.re) =
      Complex.normSq z * (t * (Ψᴴ * Ψ).trace.re) by ring]
  unfold loccSchmidtTail
  rw [posTrace_congr _ (isHermitian_real_smul (isHermitian_sub_real_one
    (isHermitian_conjTranspose_mul_self Ψ) _) _) hScaled,
    posTrace_smul _ (Complex.normSq_nonneg z)]

private theorem leafSum_tail_eq (t : ℝ) (T : LOCCTree m n) (Ψ Φ : Matrix m n ℂ)
    (hTarget : (Φᴴ * Φ).trace.re = 1) (hLeaves : T.allLeavesOnRay Ψ Φ) :
    T.leafSum (loccSchmidtTail t) Ψ =
      T.leafSum (fun Γ => (Γᴴ * Γ).trace.re) Ψ * loccSchmidtTail t Φ := by
  induction T generalizing Ψ with
  | leaf =>
      obtain ⟨z, rfl⟩ := hLeaves
      simp only [LOCCTree.leafSum]
      rw [loccSchmidtTail_smul]
      have hz : star z * z = (Complex.normSq z : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz,
        trace_scaled_gram, hTarget, mul_one]
  | alice M hComplete next ih =>
      simp only [LOCCTree.leafSum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => ih j _ (hLeaves j)
  | bob N hComplete next ih =>
      simp only [LOCCTree.leafSum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => ih j _ (hLeaves j)

private theorem tail_of_nonpositive {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {t : ℝ} (ht : t ≤ 0) :
    posTrace (isHermitian_sub_real_one hA.isHermitian t) = A.trace.re - (Fintype.card ι : ℝ) * t := by
  rw [posTrace_sub_scalar_eq hA.isHermitian t, re_trace_eq_sum_eigenvalues₀ hA.isHermitian]
  have hNonneg (i : Fin (Fintype.card ι)) : 0 ≤ hA.isHermitian.eigenvalues₀ i := by
    simpa [Matrix.IsHermitian.eigenvalues] using
      hA.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin _) i)
  simp_rw [fun i => max_eq_left (sub_nonneg.mpr (ht.trans (hNonneg i)))]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A finite adaptive LOCC protocol cannot decrease a nonnegative-threshold Schmidt tail
on average. -/
theorem loccSchmidtTail_le_leafSum (t : ℝ) (ht : 0 ≤ t) (T : LOCCTree m n)
    (Ψ : Matrix m n ℂ) : loccSchmidtTail t Ψ ≤ T.leafSum (loccSchmidtTail t) Ψ := by
  apply T.le_leafSum
  · intro k M hM Ψ
    exact tail_of_sum (isHermitian_conjTranspose_mul_self Ψ) _
      (fun j => isHermitian_conjTranspose_mul_self (M j * Ψ)) (alice_gram_sum M hM Ψ) t
  · intro k N hN Ψ
    simp_rw [loccSchmidtTail_left t ht]
    exact tail_of_sum (isHermitian_mul_conjTranspose_self Ψ) _
      (fun j => isHermitian_mul_conjTranspose_self (Ψ * (N j)ᵀ)) (bob_gram_sum N hN Ψ) t

/-- A deterministic finite adaptive pure-state protocol requires spectral majorization,
with source squared Schmidt coefficients majorized by the target's. -/
theorem nielsen_of_adaptive_pure_protocol (T : LOCCTree m n) (Ψ Φ : Matrix m n ℂ)
    (hSource : (Ψᴴ * Ψ).trace.re = 1) (hTarget : (Φᴴ * Φ).trace.re = 1)
    (hLeaves : T.allLeavesOnRay Ψ Φ) :
    Majorizes (isHermitian_conjTranspose_mul_self Ψ) (isHermitian_conjTranspose_mul_self Φ) := by
  apply majorizes_of_forall_posTrace_le _ _ (hSource.trans hTarget.symm)
  intro t
  by_cases ht : 0 ≤ t
  · have h := loccSchmidtTail_le_leafSum t ht T Ψ
    rw [leafSum_tail_eq t T Ψ Φ hTarget hLeaves, LOCCTree.leafSum_trace, hSource, one_mul] at h
    simpa only [loccSchmidtTail, hSource, hTarget, mul_one] using h
  · rw [tail_of_nonpositive (Matrix.posSemidef_conjTranspose_mul_self Ψ) (le_of_not_ge ht),
      tail_of_nonpositive (Matrix.posSemidef_conjTranspose_mul_self Φ) (le_of_not_ge ht),
      hSource, hTarget]

end Coelestis.QuantumInformation
