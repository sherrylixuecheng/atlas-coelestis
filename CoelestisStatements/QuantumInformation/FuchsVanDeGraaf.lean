import QIT.States.TraceNorm.Distance
import QIT.Core.Pure

/-!
# QI-30 · Fuchs–van de Graaf inequalities (statements)

Finite-dimensional density matrices `ρ σ : QIT.State a` over a finite index type `a`.
The trace distance is `D(ρ, σ) = ½ ‖ρ − σ‖₁`, with Lean-QIT's trace norm
`‖M‖₁ = tr √(Mᴴ M)` (`QIT.traceNorm`, built on Mathlib's CFC square root). The root
(Uhlmann) fidelity is `F(ρ, σ) = Re tr √(√ρ σ √ρ)` with the same square root
(`QIT.psdSqrt`). The Fuchs–van de Graaf inequalities read
`1 − F(ρ, σ) ≤ D(ρ, σ) ≤ √(1 − F(ρ, σ)²)`.

Stated here:

* both bounds `1 − F ≤ D ≤ √(1 − F²)` for arbitrary finite-dimensional density matrices;
* pure states `|ψ⟩⟨ψ|`, `|φ⟩⟨φ|` (Lean-QIT `PureVector`, trace-normalized amplitude
  vectors): `F = |⟨ψ|φ⟩|` and `D = √(1 − |⟨ψ|φ⟩|²)`, so both inequalities hold and the
  upper bound is an equality;
* commuting states, given in a common orthonormal eigenbasis (`ρ = V diag(p) Vᴴ`,
  `σ = V diag(q) Vᴴ` with `Vᴴ V = 1`): `F = Σ √(pᵢ qᵢ)`, `D = ½ Σ |pᵢ − qᵢ|`, and the upper
  bound `D ≤ √(1 − F²)`.

The general upper bound uses unitary Gram alignment (QICLean) and Frobenius
Cauchy–Schwarz on the sum and difference of amplitudes. It needs no inverses.
Not covered: infinite-dimensional states and the
squared-fidelity convention. The eigenvalues `p`, `q` are not assumed nonnegative or
normalized; this follows from `ρ`, `σ` being states.
-/

namespace Coelestis.QuantumInformation

open QIT Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {a : Type*} [Fintype a] [DecidableEq a]

/-- Root (Uhlmann) fidelity `F(ρ, σ) = Re tr √(√ρ σ √ρ)`. -/
def fvdgFidelity (ρ σ : State a) : ℝ :=
  (psdSqrt (psdSqrt ρ.matrix * σ.matrix * psdSqrt ρ.matrix)).trace.re

/-- Trace distance `D(ρ, σ) = ½ ‖ρ − σ‖₁`, with `‖M‖₁ = tr √(Mᴴ M)`. -/
def fvdgTraceDistance (ρ σ : State a) : ℝ :=
  (1 / 2 : ℝ) * traceNorm (ρ.matrix - σ.matrix)

/-- The overlap `⟨ψ|φ⟩ = Σᵢ conj(ψᵢ) φᵢ` of two amplitude vectors. -/
def fvdgOverlap (ψ φ : PureVector a) : ℂ :=
  ∑ i, star (ψ.amp i) * φ.amp i

/-- QI-30.1. Fuchs–van de Graaf lower bound `1 − F(ρ, σ) ≤ D(ρ, σ)` for arbitrary
finite-dimensional density matrices. -/
theorem fvdg_lower (ρ σ : State a) : 1 - fvdgFidelity ρ σ ≤ fvdgTraceDistance ρ σ := by
  sorry

/-- QI-30.2. For pure states the root fidelity is the modulus of the overlap. -/
theorem fvdg_pure_fidelity (ψ φ : PureVector a) :
    fvdgFidelity ψ.state φ.state = ‖fvdgOverlap ψ φ‖ := by
  sorry

/-- QI-30.3. For pure states the trace distance is `√(1 − |⟨ψ|φ⟩|²)`. -/
theorem fvdg_pure_traceDistance (ψ φ : PureVector a) :
    fvdgTraceDistance ψ.state φ.state = √(1 - ‖fvdgOverlap ψ φ‖ ^ 2) := by
  sorry

/-- QI-30.4. Fuchs–van de Graaf for pure states: the lower bound holds and the upper bound
is an equality. -/
theorem fvdg_pure (ψ φ : PureVector a) :
    1 - fvdgFidelity ψ.state φ.state ≤ fvdgTraceDistance ψ.state φ.state ∧
      fvdgTraceDistance ψ.state φ.state = √(1 - fvdgFidelity ψ.state φ.state ^ 2) := by
  sorry

/-- QI-30.5. For commuting states, written in a common orthonormal eigenbasis, the root
fidelity is the classical Bhattacharyya coefficient `Σ √(pᵢ qᵢ)`. -/
theorem fvdg_commuting_fidelity (ρ σ : State a) (V : CMatrix a) (hV : Vᴴ * V = 1)
    (p q : a → ℝ)
    (hρ : ρ.matrix = V * diagonal (fun i => (p i : ℂ)) * Vᴴ)
    (hσ : σ.matrix = V * diagonal (fun i => (q i : ℂ)) * Vᴴ) :
    fvdgFidelity ρ σ = ∑ i, √(p i * q i) := by
  sorry

/-- QI-30.6. For commuting states the trace distance is the total-variation distance
`½ Σ |pᵢ − qᵢ|` of the eigenvalue distributions. -/
theorem fvdg_commuting_traceDistance (ρ σ : State a) (V : CMatrix a) (hV : Vᴴ * V = 1)
    (p q : a → ℝ)
    (hρ : ρ.matrix = V * diagonal (fun i => (p i : ℂ)) * Vᴴ)
    (hσ : σ.matrix = V * diagonal (fun i => (q i : ℂ)) * Vᴴ) :
    fvdgTraceDistance ρ σ = 1 / 2 * ∑ i, |p i - q i| := by
  sorry

/-- QI-30.7. Fuchs–van de Graaf upper bound `D ≤ √(1 − F²)` for commuting states. -/
theorem fvdg_commuting_upper (ρ σ : State a) (V : CMatrix a) (hV : Vᴴ * V = 1)
    (p q : a → ℝ)
    (hρ : ρ.matrix = V * diagonal (fun i => (p i : ℂ)) * Vᴴ)
    (hσ : σ.matrix = V * diagonal (fun i => (q i : ℂ)) * Vᴴ) :
    fvdgTraceDistance ρ σ ≤ √(1 - fvdgFidelity ρ σ ^ 2) := by
  sorry

/-- QI-30.8. The upper bound for arbitrary finite-dimensional states, including singular
noncommuting mixtures. -/
theorem fvdg_upper (ρ σ : State a) :
    fvdgTraceDistance ρ σ ≤ √(1 - fvdgFidelity ρ σ ^ 2) := by
  sorry

/-- Proof auxiliary · Complex multiplication by conjugation gives squared modulus. -/
theorem fvdg_mul_star (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  sorry

/-- Proof auxiliary · Real part of a complex number times its conjugate. -/
theorem fvdg_re_mul_star (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  sorry

/-- Proof auxiliary · Real number as the difference of its positive and negative parts. -/
theorem fvdg_max_sub (x : ℝ) : max x 0 - max (-x) 0 = x := by
  sorry

/-- Proof auxiliary · Absolute value as the sum of positive and negative parts. -/
theorem fvdg_sign_mul (x : ℝ) :
    (if 0 ≤ x then (1 : ℝ) else -1) * x = max x 0 + max (-x) 0 := by
  sorry

/-- Proof auxiliary · The sign factor has square one. -/
theorem fvdg_sign_sq (x : ℝ) :
    (if 0 ≤ x then (1 : ℝ) else -1) * (if 0 ≤ x then (1 : ℝ) else -1) = 1 := by
  sorry

/-- Formalization result · Multiplication of diagonal matrices in an orthonormal basis. -/
theorem fvdg_conjDiag_mul (V : CMatrix a) (hV : Vᴴ * V = 1) (d e : a → ℂ) :
    (V * diagonal d * Vᴴ) * (V * diagonal e * Vᴴ) = V * diagonal (fun i => d i * e i) * Vᴴ := by
  sorry

/-- Proof auxiliary · Addition of matrices in a common diagonal basis. -/
theorem fvdg_conjDiag_add (V : CMatrix a) (d e : a → ℂ) :
    V * diagonal d * Vᴴ + V * diagonal e * Vᴴ = V * diagonal (fun i => d i + e i) * Vᴴ := by
  sorry

/-- Proof auxiliary · Subtraction of matrices in a common diagonal basis. -/
theorem fvdg_conjDiag_sub (V : CMatrix a) (d e : a → ℂ) :
    V * diagonal d * Vᴴ - V * diagonal e * Vᴴ = V * diagonal (fun i => d i - e i) * Vᴴ := by
  sorry

/-- Formalization result · Trace of a diagonal matrix in an orthonormal basis. -/
theorem fvdg_conjDiag_trace (V : CMatrix a) (hV : Vᴴ * V = 1) (d : a → ℂ) :
    (V * diagonal d * Vᴴ).trace = ∑ i, d i := by
  sorry

/-- Proof auxiliary · Hermiticity of a real diagonal matrix sandwiched by a matrix and its adjoint. -/
theorem fvdg_conjDiag_conjTranspose (V : CMatrix a) (r : a → ℝ) :
    (V * diagonal (fun i => (r i : ℂ)) * Vᴴ)ᴴ = V * diagonal (fun i => (r i : ℂ)) * Vᴴ := by
  sorry

/-- Formalization result · Positive square root under unitary conjugation. -/
theorem fvdg_psdSqrt_conj (S P : CMatrix a) (hS : Sᴴ * S = 1) (hP : P.PosSemidef) :
    psdSqrt (S * P * Sᴴ) = S * psdSqrt P * Sᴴ := by
  sorry

/-- Formalization result · Positive square root of a diagonalized nonnegative matrix. -/
theorem fvdg_psdSqrt_conjDiag (V : CMatrix a) (hV : Vᴴ * V = 1) (r : a → ℝ)
    (hr : ∀ i, 0 ≤ r i) :
    psdSqrt (V * diagonal (fun i => (r i : ℂ)) * Vᴴ) =
      V * diagonal (fun i => ((√(r i) : ℝ) : ℂ)) * Vᴴ := by
  sorry

/-- Formalization result · Probability normalization of a density matrix spectrum. -/
theorem fvdg_conjDiag_state {ρ : State a} {V : CMatrix a} (hV : Vᴴ * V = 1) {p : a → ℝ}
    (hρ : ρ.matrix = V * diagonal (fun i => (p i : ℂ)) * Vᴴ) :
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := by
  sorry

/-- Formalization result · Trace modulus bounded by the trace of the left positive square root. -/
theorem fvdg_norm_trace_le (M : CMatrix a) :
    ‖M.trace‖ ≤ (psdSqrt (M * Mᴴ)).trace.re := by
  sorry

/-- Formalization result · Real trace of a unitary times a Hermitian matrix is bounded by its trace norm. -/
theorem fvdg_re_trace_mul_le_traceNorm (S M : CMatrix a) (hS : Sᴴ * S = 1) (hM : Mᴴ = M) :
    (S * M).trace.re ≤ traceNorm M := by
  sorry

/-- Formalization result · Nonnegative real trace of a product of positive semidefinite matrices. -/
theorem fvdg_re_trace_mul_nonneg {P Q : CMatrix a} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  sorry

/-- Proof auxiliary · Normalized amplitude vector has unit inner product with itself. -/
theorem fvdg_amp_normalized (ψ : PureVector a) :
    (fun i => star (ψ.amp i)) ⬝ᵥ ψ.amp = 1 := by
  sorry

/-- Proof auxiliary · Conjugate symmetry of the amplitude inner product. -/
theorem fvdg_dot_star_swap (ψ φ : a → ℂ) :
    (fun i => star (φ i)) ⬝ᵥ ψ = star ((fun i => star (ψ i)) ⬝ᵥ φ) := by
  sorry

/-- Formalization result · Idempotence of the rank-one matrix of a unit vector. -/
theorem fvdg_rankOne_mul_self (ψ : a → ℂ) (hψ : (fun i => star (ψ i)) ⬝ᵥ ψ = 1) :
    rankOneMatrix ψ * rankOneMatrix ψ = rankOneMatrix ψ := by
  sorry

/-- Formalization result · Rank-one sandwich in terms of the two amplitude inner products. -/
theorem fvdg_rankOne_sandwich (ψ φ : a → ℂ) :
    rankOneMatrix ψ * rankOneMatrix φ * rankOneMatrix ψ =
      (((fun i => star (ψ i)) ⬝ᵥ φ) * ((fun i => star (φ i)) ⬝ᵥ ψ)) • rankOneMatrix ψ := by
  sorry

/-- Formalization result · Rank-one sandwich in terms of squared overlap. -/
theorem fvdg_rankOne_sandwich_norm (ψ φ : a → ℂ) :
    rankOneMatrix ψ * rankOneMatrix φ * rankOneMatrix ψ =
      ((‖(fun i => star (ψ i)) ⬝ᵥ φ‖ ^ 2 : ℝ) : ℂ) • rankOneMatrix ψ := by
  sorry

/-- Formalization result · Nested square-root trace for a trace-one projection with scalar compression. -/
theorem fvdg_fidelity_of_projection {P Q : CMatrix a} (hPpos : P.PosSemidef) (hPP : P * P = P)
    (t : ℝ) (ht : 0 ≤ t) (hPQP : P * Q * P = (t : ℂ) • P) (hP1 : P.trace = 1) :
    (psdSqrt (psdSqrt P * Q * psdSqrt P)).trace.re = √t := by
  sorry

/-- Formalization result · Trace-norm distance between two Hermitian trace-one projections. -/
theorem fvdg_traceNorm_sub_of_projections {P Q : CMatrix a} (hPh : Pᴴ = P) (hQh : Qᴴ = Q)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (t : ℝ)
    (hPQP : P * Q * P = (t : ℂ) • P) (hQPQ : Q * P * Q = (t : ℂ) • Q)
    (hP1 : P.trace = 1) (hQ1 : Q.trace = 1) :
    t ≤ 1 ∧ traceNorm (P - Q) = 2 * √(1 - t) := by
  sorry

/-- Classical total variation bound in terms of the Bhattacharyya coefficient. -/
theorem fvdg_classical_upper (p q : a → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    1 / 2 * ∑ i, |p i - q i| ≤ √(1 - (∑ i, √(p i * q i)) ^ 2) := by
  sorry


end

end Coelestis.QuantumInformation
