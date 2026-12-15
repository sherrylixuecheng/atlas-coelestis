import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Graph energy (CG-13)

For a finite simple graph, graph energy is the sum of absolute adjacency
eigenvalues. Coulson's integral can be written as a sum of real spectral
kernels, or as the integral of the real part of a characteristic-polynomial
logarithmic-derivative expression. McClelland's upper bound uses the
number of edges and vertices. The lower bound also uses the absolute
adjacency determinant and requires a nonempty vertex set.

Proofs are in `Coelestis/ChemicalGraph/GraphEnergy.lean`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace Coelestis.ChemicalGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sum of the absolute eigenvalues of the real adjacency matrix. -/
noncomputable def graphEnergy : ℝ :=
  ∑ i, |(G.isHermitian_adjMatrix ℝ).eigenvalues i|

/-- Coulson's integral in real spectral form. -/
theorem graphEnergy_coulson :
    graphEnergy G = Real.pi⁻¹ *
      (∫ x : ℝ, ∑ i,
        ((G.isHermitian_adjMatrix ℝ).eigenvalues i) ^ 2 /
          (((G.isHermitian_adjMatrix ℝ).eigenvalues i) ^ 2 + x ^ 2)) := by
  sorry

/-- Coulson's integral with the characteristic polynomial evaluated at `ix`.
Only its real part is integrated. The value at `x = 0` is immaterial. -/
theorem graphEnergy_coulson_charpoly :
    let p := (G.adjMatrix ℝ).charpoly.map Complex.ofRealHom
    graphEnergy G = Real.pi⁻¹ *
      (∫ x : ℝ, ((Fintype.card V : ℂ) -
        ((x : ℂ) * Complex.I) * p.derivative.eval ((x : ℂ) * Complex.I) /
          p.eval ((x : ℂ) * Complex.I)).re) := by
  sorry

/-- McClelland's upper bound in terms of the vertex and edge counts. -/
theorem graphEnergy_mcclelland_upper :
    graphEnergy G ≤ Real.sqrt (2 * (G.edgeFinset.card : ℝ) * Fintype.card V) := by
  sorry

/-- McClelland's determinant-dependent lower bound for a nonempty graph. -/
theorem graphEnergy_mcclelland_lower [Nonempty V] :
    Real.sqrt (2 * (G.edgeFinset.card : ℝ) +
      (Fintype.card V : ℝ) * (Fintype.card V - 1) *
        |(G.adjMatrix ℝ).det| ^ (2 / (Fintype.card V : ℝ))) ≤ graphEnergy G := by
  sorry

end Coelestis.ChemicalGraph
