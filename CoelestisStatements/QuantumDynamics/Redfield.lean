import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import QIT.Util.Matrix

/-!
# The finite-dimensional nonsecular Redfield generator (QD-12)

Assume the second-order interaction-picture Born–Markov kernel in units ℏ = 1.
The reduced state is evaluated at the present time inside the memory integral.
For each outer system coupling, the retarded system couplings are weighted by
the corresponding bath correlations and assumed integrable. The statements
evaluate the partial trace of a product-coupling pair, pass to integrated
couplings, and identify trace zero and Hermiticity of the generator.
The Born–Markov approximation and positivity of the evolution are outside the
scope of these statements.
-/

namespace Coelestis.QuantumDynamics

open scoped Matrix Matrix.Norms.Elementwise
open MeasureTheory

variable {ι β κ : Type*} [Fintype ι] [Fintype β]

/-- The contribution from one outer coupling and its weighted inner couplings. -/
noncomputable def redfieldTerm (A K ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (K * ρ * A - A * (K * ρ)) + (A * (ρ * Kᴴ) - ρ * Kᴴ * A)

theorem redfield_pair_partialTrace (A T ρ : Matrix ι ι ℂ)
    (B D σ : Matrix β β ℂ) (hT : T.IsHermitian) (hB : B.IsHermitian)
    (hD : D.IsHermitian) (hσ : σ.IsHermitian) :
    let P := Matrix.kronecker A B;
    let Q := Matrix.kronecker T D;
    let R := Matrix.kronecker ρ σ;
    -QIT.partialTraceB (P * (Q * R - R * Q) - (Q * R - R * Q) * P) =
      redfieldTerm A ((B * D * σ).trace • T) ρ := by
  sorry

set_option backward.isDefEq.respectTransparency false in
theorem redfield_integral_eq_generator [Fintype κ] (μ : Measure ℝ)
    (A : κ → Matrix ι ι ℂ) (K : κ → ℝ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (hK : ∀ a, Integrable (K a) μ) :
    (∫ s, ∑ a, redfieldTerm (A a) (K a s) ρ ∂μ) =
      ∑ a, redfieldTerm (A a) (∫ s, K a s ∂μ) ρ := by
  sorry

theorem redfield_generator_trace_hermitian [Fintype κ] (A K : κ → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (hA : ∀ a, (A a).IsHermitian) (hρ : ρ.IsHermitian) :
    (∑ a, redfieldTerm (A a) (K a) ρ).trace = 0 ∧
      (∑ a, redfieldTerm (A a) (K a) ρ).IsHermitian := by
  sorry

end Coelestis.QuantumDynamics
