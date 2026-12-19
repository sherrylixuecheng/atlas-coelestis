import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# QF-128 · Reflection positivity and time shifts for finite exponential kernels

Let a Euclidean two-point function be a finite sum of decaying exponentials with
nonnegative weights and energies. Reflection of one time gives a kernel in the
sum of the two positive times. Its Gram factor consists of the corresponding
weighted mode amplitudes. Positive-time translation on the amplitudes is a
nonnegative diagonal contraction semigroup. The Gram factor identifies the
nullspace quotient for finitely many time samples with the span of these
amplitudes. The results concern only two-point data and Euclidean time.
-/

set_option autoImplicit false

open Matrix
open scoped NNReal ComplexOrder

namespace Coelestis.QuantumFieldTheory

/-- Reflected Euclidean two-point kernel on a finite list of time samples. -/
noncomputable def finiteOSKernel {m n : Type*} [Fintype m]
    (E w : m → ℝ) (t : n → ℝ≥0) : Matrix n n ℂ :=
  fun i j => ↑(∑ k, w k * Real.exp (-(E k) * (t i + t j : ℝ)))

/-- Mode amplitudes of the time-sample vectors. -/
noncomputable def finiteOSModes {m n : Type*}
    (E w : m → ℝ) (t : n → ℝ≥0) : Matrix m n ℂ :=
  fun k i => ↑(Real.sqrt (w k) * Real.exp (-(E k) * (t i : ℝ)))

/-- Euclidean time translation in the energy basis. -/
noncomputable def finiteOSTransfer {m : Type*} [DecidableEq m]
    (E : m → ℝ) (τ : ℝ≥0) : Matrix m m ℂ :=
  Matrix.diagonal fun k => ↑(Real.exp (-(E k) * (τ : ℝ)))

/-- Reflection positivity follows from the exact Gram factorization of the kernel. -/
theorem finite_os_kernel_gram {m n : Type*} [Fintype m]
    (E w : m → ℝ) (hw : ∀ k, 0 ≤ w k) (t : n → ℝ≥0) :
    finiteOSKernel E w t = (finiteOSModes E w t)ᴴ * finiteOSModes E w t ∧
      (finiteOSKernel E w t).PosSemidef := by
  sorry

/-- Quotienting by the kernel radical gives exactly the span of the mode columns. -/
theorem finite_os_nullspace_quotient {m n : Type*} [Fintype m] [Fintype n]
    (E w : m → ℝ) (hw : ∀ k, 0 ≤ w k) (t : n → ℝ≥0) :
    Nonempty (((n → ℂ) ⧸ LinearMap.ker (finiteOSKernel E w t).mulVecLin) ≃ₗ[ℂ]
      LinearMap.range (finiteOSModes E w t).mulVecLin) := by
  sorry

/-- The transfer matrix advances every mode amplitude by the same positive time. -/
theorem finite_os_modes_time_shift {m n : Type*} [Fintype m] [DecidableEq m]
    (E w : m → ℝ) (t : n → ℝ≥0) (τ : ℝ≥0) :
    finiteOSModes E w (fun i => t i + τ) = finiteOSTransfer E τ * finiteOSModes E w t := by
  sorry

/-- Nonnegative energies give a nonnegative diagonal contraction semigroup. -/
theorem finite_os_transfer_semigroup {m : Type*} [Fintype m] [DecidableEq m]
    (E : m → ℝ) (hE : ∀ k, 0 ≤ E k) (s t : ℝ≥0) :
    finiteOSTransfer E 0 = 1 ∧
      finiteOSTransfer E (s + t) = finiteOSTransfer E s * finiteOSTransfer E t ∧
      (finiteOSTransfer E s).PosSemidef ∧ (1 - finiteOSTransfer E s).PosSemidef := by
  sorry

end Coelestis.QuantumFieldTheory
