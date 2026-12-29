import CoelestisStatements.SolidElectronic.WannierStripDecay
import Mathlib.Analysis.Fourier.AddCircle

/-!
# BS-58 · Orthonormal Wannier translates on the integer lattice

The Bloch frame has finitely many orbital components and pointwise orthonormal columns on a
continuous one-dimensional Brillouin circle. Fourier coefficients with the positive-phase
convention specify lattice amplitudes. Parseval applied to the columns multiplied by momentum
characters gives the convergent inner product of two translates. No band Hamiltonian, analytic
frame construction, or spanning claim is assumed or established.
-/

set_option autoImplicit false

open AddCircle MeasureTheory
open scoped ComplexConjugate

namespace Coelestis.SolidElectronic

/-- The positive-phase lattice coefficient agrees with the strip-localization convention. -/
theorem wannier_stripCoeff_eq_circle (f : C(AddCircle (2 * Real.pi), ℂ))
    (u : ℂ → ℂ) (hReal : ∀ x : ℝ, u x = f (x : AddCircle (2 * Real.pi))) (n : ℤ) :
    wannierStripCoeff u n =
      letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
      AddCircle.fourierCoeff f (-n) := by
  sorry

/-- For pointwise orthonormal Bloch columns, the summed lattice inner product is the
Kronecker delta of the cell and column labels. -/
theorem wannier_lattice_hasSum_inner {ι r : Type*} [Fintype ι] [DecidableEq r]
    {T : ℝ} [Fact (0 < T)] (frame : r → ι → C(AddCircle T, ℂ))
    (hFrame : ∀ k a b, ∑ i, conj (frame a i k) * frame b i k =
      (if a = b then 1 else 0 : ℂ))
    (a b : r) (R S : ℤ) :
    HasSum (fun n : ℤ => ∑ i,
      conj (AddCircle.fourierCoeff (frame a i) (-(n - R))) *
        AddCircle.fourierCoeff (frame b i) (-(n - S)))
      (if a = b ∧ R = S then 1 else 0 : ℂ) := by
  sorry

end Coelestis.SolidElectronic
