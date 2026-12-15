import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import QIT.Util.Matrix

/-!
# The finite-dimensional nonsecular Redfield generator (QD-12)

In the interaction picture and units ℏ = 1, assume the second-order Born–Markov
equation with the present reduced state held fixed inside its memory integral.
For each outer system coupling A, K(s) is the sum of the retarded system
couplings weighted by their bath correlations with A. Its integral is the
corresponding integrated bath response. The ordered bath correlations in the
double commutator are complex conjugates for Hermitian couplings and bath state.
We evaluate the partial trace for each pair of product couplings, commute the
resulting real-linear expression with the integral, and check trace and Hermiticity.
Choosing the measure restricted to the positive delay half-line gives the
Born–Markov integral of Breuer and Petruccione §3.3.1, eq. (3.118).
The weak-coupling and Markov approximations, decay of bath correlations, and
positivity of the resulting evolution are outside this algebraic derivation.
-/

namespace Coelestis.QuantumDynamics

open scoped Matrix Matrix.Norms.Elementwise
open MeasureTheory

variable {ι β κ : Type*} [Fintype ι] [Fintype β]

/-- One outer channel of the nonsecular Redfield generator. The inner channels
and their complex correlation weights are collected in K. -/
noncomputable def redfieldTerm (A K ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (K * ρ * A - A * (K * ρ)) + (A * (ρ * Kᴴ) - ρ * Kᴴ * A)

private theorem kroneckerProduct_mul (A T : Matrix ι ι ℂ) (B D : Matrix β β ℂ) :
    Matrix.kronecker A B * Matrix.kronecker T D = Matrix.kronecker (A * T) (B * D) :=
  (Matrix.mul_kronecker_mul A T B D).symm

/-- For a pair of product couplings, tracing out the bath evaluates the negative
double commutator as the Redfield term with one ordered bath correlation. -/
theorem redfield_pair_partialTrace (A T ρ : Matrix ι ι ℂ)
    (B D σ : Matrix β β ℂ) (hT : T.IsHermitian) (hB : B.IsHermitian)
    (hD : D.IsHermitian) (hσ : σ.IsHermitian) :
    let P := Matrix.kronecker A B;
    let Q := Matrix.kronecker T D;
    let R := Matrix.kronecker ρ σ;
    -QIT.partialTraceB (P * (Q * R - R * Q) - (Q * R - R * Q) * P) =
      redfieldTerm A ((B * D * σ).trace • T) ρ := by
  dsimp only []
  have hc₄ : (σ * D * B).trace = (D * B * σ).trace :=
    (Matrix.trace_mul_cycle D B σ).symm
  have hreverse : star ((B * D * σ).trace) = (D * B * σ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hB.eq, hD.eq, hσ.eq, ← Matrix.mul_assoc, hc₄]
  have hc₁ : (B * (D * σ)).trace = (B * D * σ).trace := by rw [Matrix.mul_assoc]
  have hc₂ : (B * (σ * D)).trace = (D * B * σ).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle' B σ D
  have hc₃ : (D * σ * B).trace = (B * D * σ).trace := Matrix.trace_mul_cycle D σ B
  simp only [mul_sub, sub_mul, kroneckerProduct_mul, QIT.partialTraceB_sub,
    QIT.partialTraceB_kronecker, redfieldTerm,
    Matrix.conjTranspose_smul, hT.eq, hreverse, smul_mul_assoc, mul_smul_comm, hc₁, hc₂, hc₃, hc₄]
  change -(((B * D * σ).trace • (A * (T * ρ)) - (D * B * σ).trace • (A * (ρ * T))) -
    ((B * D * σ).trace • (T * ρ * A) - (D * B * σ).trace • (ρ * T * A))) = _
  abel

private noncomputable def redfieldTermCLM (A ρ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K => redfieldTerm A K ρ
      map_add' := by
        intro K L
        simp only [redfieldTerm, Matrix.conjTranspose_add, add_mul, mul_add]
        abel
      map_smul' := by
        intro c K
        simp only [redfieldTerm, RingHom.id_apply, Matrix.conjTranspose_smul, star_trivial,
          smul_mul_assoc, mul_smul_comm, smul_add, smul_sub] }

set_option backward.isDefEq.respectTransparency false in
/-- Integrating the second-order, time-local kernel gives the nonsecular generator
with integrated correlation-weighted couplings. For the Markov upper limit take
the delay measure to be Lebesgue measure on positive delays. -/
theorem redfield_integral_eq_generator [Fintype κ] (μ : Measure ℝ)
    (A : κ → Matrix ι ι ℂ) (K : κ → ℝ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (hK : ∀ a, Integrable (K a) μ) :
    (∫ s, ∑ a, redfieldTerm (A a) (K a s) ρ ∂μ) =
      ∑ a, redfieldTerm (A a) (∫ s, K a s ∂μ) ρ := by
  rw [integral_finsetSum (f := fun a s => redfieldTerm (A a) (K a s) ρ)
    _ (fun a _ => (redfieldTermCLM (A a) ρ).integrable_comp (hK a))]
  exact Finset.sum_congr rfl fun a _ => (redfieldTermCLM (A a) ρ).integral_comp_comm (hK a)

/-- The nonsecular generator has trace zero and maps Hermitian matrices to
Hermitian matrices for Hermitian outer couplings. -/
theorem redfield_generator_trace_hermitian [Fintype κ] (A K : κ → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (hA : ∀ a, (A a).IsHermitian) (hρ : ρ.IsHermitian) :
    (∑ a, redfieldTerm (A a) (K a) ρ).trace = 0 ∧
      (∑ a, redfieldTerm (A a) (K a) ρ).IsHermitian := by
  constructor
  · rw [Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro a _
    simp only [redfieldTerm, Matrix.trace_add, Matrix.trace_sub]
    rw [Matrix.trace_mul_comm (K a * ρ) (A a), Matrix.trace_mul_comm (ρ * (K a)ᴴ) (A a)]
    simp
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [redfieldTerm, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ.eq, (hA a).eq]
    abel

end Coelestis.QuantumDynamics
