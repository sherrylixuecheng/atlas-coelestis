import CoelestisStatements.Electromagnetism.Reciprocity
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.RealDeriv

/-!
# EL-69 (scoped result for EL-45) · Real phasor power and source work

For real scalar permittivity and permeability, the real divergence of
the complex Poynting vector equals minus the real electric source work.
The Cartesian divergence theorem identifies that work with the signed
outward power on every box. Compact source support then gives an exact
common power on all enclosing boxes. This derives the power balance
from Maxwell's equations for lossless scalar media.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Matrix Set
open scoped BigOperators

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Complex Poynting vector, with the conventional factor of one half omitted. -/
def phasorPoynting (E H : R3 → Fin 3 → ℂ) (x : R3) : Fin 3 → ℂ :=
  E x ⨯₃ (fun j => star (H x j))

private theorem phasor_conj_curl (H : R3 → Fin 3 → ℂ) {x : R3}
    (hH : DifferentiableAt ℝ H x) (j : Fin 3) :
    phasorCurl (fun y k => star (H y k)) x j = star (phasorCurl H x j) := by
  sorry

/-- Real phasor Poynting identity at a point of a lossless scalar medium. -/
theorem phasor_poynting_source_balance
    (ω ε μ : ℝ) (E H J : R3 → Fin 3 → ℂ) (x : R3)
    (hE : DifferentiableAt ℝ E x) (hH : DifferentiableAt ℝ H x)
    (hF : phasorCurl E x = (Complex.I * (ω * μ : ℝ)) • H x)
    (hA : phasorCurl H x = -(Complex.I * (ω * ε : ℝ)) • E x + J x) :
    (phasorDiv (phasorPoynting E H) x).re = -(E x ⬝ᵥ (fun j => star (J x j))).re := by
  sorry

/-- Real Poynting flux through the faces of a box equals the integrated
source work with outward orientation. -/
theorem phasor_poynting_box_balance
    (ω : ℝ) (ε μ : R3 → ℝ) (E H J : R3 → Fin 3 → ℂ) (a b : R3) (hab : a ≤ b)
    (hE : Differentiable ℝ E) (hH : Differentiable ℝ H)
    (hF : ∀ x, phasorCurl E x = (Complex.I * (ω * μ x : ℝ)) • H x)
    (hA : ∀ x, phasorCurl H x = -(Complex.I * (ω * ε x : ℝ)) • E x + J x)
    (hJ : IntegrableOn (fun x => -(E x ⬝ᵥ (fun j => star (J x j))).re) (Icc a b)) :
    (∫ x in Icc a b, -(E x ⬝ᵥ (fun j => star (J x j))).re) =
      ∑ i : Fin 3,
        ((∫ y in Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)),
          (phasorPoynting E H (WithLp.toLp 2 (i.insertNth (b i) y)) i).re) -
        (∫ y in Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)),
          (phasorPoynting E H (WithLp.toLp 2 (i.insertNth (a i) y)) i).re)) := by
  sorry

/-- On a box containing the source support the volume work equals its
whole-space value, independent of the enclosing box. -/
theorem phasor_poynting_source_integral_eq
    (E J : R3 → Fin 3 → ℂ) (a b : R3) (hJ : ∀ x ∉ Icc a b, J x = 0) :
    (∫ x in Icc a b, -(E x ⬝ᵥ (fun j => star (J x j))).re) =
      ∫ x, -(E x ⬝ᵥ (fun j => star (J x j))).re := by
  sorry

end Coelestis.Electromagnetism
