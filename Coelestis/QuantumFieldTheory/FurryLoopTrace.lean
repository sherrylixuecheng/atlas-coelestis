import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Charge-conjugation reversal of a fermion loop (QF-23)

Each entry of the loop records a photon vertex, the following fermion propagator,
and that propagator with reversed momentum. In a finite spinor basis we assume
the charge-conjugation identities for these matrices. Transposition reverses the
order, and similarity preserves the trace. The vertex matrices supply one minus
sign per photon attachment, so opposite loop orientations cancel for odd length.

This is a spinor-trace identity at matched momenta. Identifying the paired graph
weights, integrating the loop momenta with a compatible regulator, and deriving
the full QED amplitude from Feynman rules are outside its scope.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spinor trace in the forward loop orientation. -/
noncomputable def forwardLoopTrace
    (loop : List (Matrix ι ι ℂ × Matrix ι ι ℂ × Matrix ι ι ℂ)) : ℂ :=
  Matrix.trace (loop.map (fun block => block.1 * block.2.1)).prod

/-- Spinor trace in the reverse loop orientation, with reversed propagator momenta. -/
noncomputable def reverseLoopTrace
    (loop : List (Matrix ι ι ℂ × Matrix ι ι ℂ × Matrix ι ι ℂ)) : ℂ :=
  Matrix.trace (loop.reverse.map (fun block => block.2.2 * block.1)).prod

/-- The reversed spinor trace differs by one minus sign per photon vertex. -/
theorem reverseLoopTrace_parity
    (loop : List (Matrix ι ι ℂ × Matrix ι ι ℂ × Matrix ι ι ℂ))
    (C D : Matrix ι ι ℂ) (hCD : C * D = 1) (hDC : D * C = 1)
    (hVertex : ∀ block ∈ loop, C * block.1ᵀ * D = -block.1)
    (hPropagator : ∀ block ∈ loop, C * block.2.1ᵀ * D = block.2.2) :
    forwardLoopTrace loop = (-1 : ℂ) ^ loop.length * reverseLoopTrace loop := by
  have hConjMul (A B : Matrix ι ι ℂ) :
      C * (A * B)ᵀ * D = (C * Bᵀ * D) * (C * Aᵀ * D) := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc D C, hDC, Matrix.one_mul]
  have hProduct :
      C * ((loop.map (fun block => block.1 * block.2.1)).prod)ᵀ * D =
        ((-1 : ℂ) ^ loop.length) •
          (loop.reverse.map (fun block => block.2.2 * block.1)).prod := by
    induction loop with
    | nil => simp [hCD]
    | cons block rest ih =>
      have hVertexHead := hVertex block (List.mem_cons_self)
      have hPropagatorHead := hPropagator block (List.mem_cons_self)
      have hRest := ih
        (fun b hb => hVertex b (List.mem_cons_of_mem _ hb))
        (fun b hb => hPropagator b (List.mem_cons_of_mem _ hb))
      rw [List.map_cons, List.prod_cons, hConjMul, hConjMul, hRest,
        hVertexHead, hPropagatorHead, List.reverse_cons, List.map_append,
        List.prod_append]
      simp [pow_succ, mul_neg]
  have hTrace (A : Matrix ι ι ℂ) : Matrix.trace (C * Aᵀ * D) = Matrix.trace A := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hDC, Matrix.one_mul,
      Matrix.trace_transpose]
  have h := congrArg Matrix.trace hProduct
  rwa [hTrace, Matrix.trace_smul, smul_eq_mul] at h

/-- The sum over both orientations of an odd-vertex loop vanishes. -/
theorem oddLoopTrace_pair_cancels
    (loop : List (Matrix ι ι ℂ × Matrix ι ι ℂ × Matrix ι ι ℂ))
    (C D : Matrix ι ι ℂ) (hCD : C * D = 1) (hDC : D * C = 1)
    (hVertex : ∀ block ∈ loop, C * block.1ᵀ * D = -block.1)
    (hPropagator : ∀ block ∈ loop, C * block.2.1ᵀ * D = block.2.2)
    (hOdd : Odd loop.length) :
    forwardLoopTrace loop + reverseLoopTrace loop = 0 := by
  rw [reverseLoopTrace_parity loop C D hCD hDC hVertex hPropagator,
    hOdd.neg_one_pow]
  simp

end Coelestis.QuantumFieldTheory
