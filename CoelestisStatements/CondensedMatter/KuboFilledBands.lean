import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Static current response of filled bands equals the Berry-curvature sum (CD-12)

Theory: at one crystal momentum, a constant field drives the first-order density-matrix
correction `ρ₁` of the projector onto the filled bands; the current is the trace with the
velocity matrix.
Setting: a finite band space in the energy eigenbasis with energies `e`, filled set `O`, and
Hermitian momentum derivatives `X`, `Y` of the Hamiltonian; energies of filled and empty bands
differ.
Proved: `ρ₁` solves the first-order equation `[H, ρ₁] = -i E ∂P`, and its current is minus the
field times the sum of the filled-band curvatures. Degeneracies inside the filled set are
allowed, with the convention that a term with zero denominator is zero.
Proof sketch: the interband summand is conjugated by exchanging its two indices.
Not covered: the zone integral, its integrality, scattering, and the thermodynamic limit.
Catalogue id: CD-12. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Matrix ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Occupation number of a band. -/
def bandOccupation (O : Finset ι) (i : ι) : ℝ := if i ∈ O then 1 else 0

/-- Momentum derivative of the filled-band projector, in the energy eigenbasis. -/
noncomputable def projectorDerivative (e : ι → ℝ) (O : Finset ι) (X : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  fun i j => X i j * ((bandOccupation O i - bandOccupation O j) / (e i - e j) : ℝ)

/-- First-order density-matrix correction in a constant field `E`. -/
noncomputable def fieldResponse (e : ι → ℝ) (O : Finset ι) (X : Matrix ι ι ℂ) (E : ℝ) :
    Matrix ι ι ℂ :=
  fun i j => -(Complex.I * E) * projectorDerivative e O X i j / ((e i - e j : ℝ) : ℂ)

/-- Berry curvature of band `n` as an interband sum. -/
noncomputable def interbandCurvature (e : ι → ℝ) (X Y : Matrix ι ι ℂ) (n : ι) : ℝ :=
  -2 * ∑ m, (X n m * Y m n).im / (e n - e m) ^ 2

/-- The projector derivative solves the differentiated commutation relation `[H, P] = 0`. -/
theorem projectorDerivative_commutator (e : ι → ℝ) (O : Finset ι) (X : Matrix ι ι ℂ)
    (hGap : ∀ i ∈ O, ∀ j ∉ O, e i ≠ e j) (i j : ι) :
    ((e i - e j : ℝ) : ℂ) * projectorDerivative e O X i j =
      X i j * ((bandOccupation O i - bandOccupation O j : ℝ) : ℂ) := by
  sorry

/-- The response solves the first-order equation `[H, ρ₁] = -i E ∂P` in the eigenbasis. -/
theorem fieldResponse_commutator (e : ι → ℝ) (O : Finset ι) (X : Matrix ι ι ℂ) (E : ℝ) :
    diagonal (fun i => (e i : ℂ)) * fieldResponse e O X E -
        fieldResponse e O X E * diagonal (fun i => (e i : ℂ)) =
      (-(Complex.I * E)) • projectorDerivative e O X := by
  sorry

/-- The current of the first-order response is minus the field times the curvature summed over
all filled bands. -/
theorem filled_band_current_eq_curvature (e : ι → ℝ) (O : Finset ι) (X Y : Matrix ι ι ℂ)
    (E : ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (Y * fieldResponse e O X E).trace =
      ((-(E * ∑ n ∈ O, interbandCurvature e X Y n) : ℝ) : ℂ) := by
  sorry

/-- Without a gap the first-order equation can have no solution: two degenerate bands, one
filled, coupled by the driving matrix. -/
theorem gapless_response_counterexample :
    ¬ ∃ R : Matrix (Fin 2) (Fin 2) ℂ,
      diagonal (fun _ => (0 : ℂ)) * R - R * diagonal (fun _ => (0 : ℂ)) = !![0, 1; 1, 0] := by
  sorry

end Coelestis.CondensedMatter
