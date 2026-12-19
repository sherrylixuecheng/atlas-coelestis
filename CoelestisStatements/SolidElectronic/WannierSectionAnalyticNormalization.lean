import CoelestisStatements.SolidElectronic.WannierStripOverlap
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib

/-!
# BS-16 · Normalization of a varying analytic Bloch section

For a periodic vector holomorphic near the real momentum circle and
nonzero there, complex conjugation at reflected momentum gives a
holomorphic extension of its real-axis squared norm. Compactness gives
a uniform strip in the right half-plane of that extension. Its principal
square root then normalizes the section on the real axis. This works
with a varying projected seed, including when no fixed orbital suffices.
The approximate analytic seed and the higher-dimensional Chern
classification are outside this line-section result.
-/

set_option autoImplicit false
open Complex
open scoped BigOperators ComplexConjugate Matrix

namespace Coelestis.SolidElectronic

noncomputable def wannierReflectedNormSq {ι : Type*} [Fintype ι]
    (v : ℂ → ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i, conj (v (conj z) i) * v z i

noncomputable def wannierSectionNormalized {ι : Type*} [Fintype ι]
    (v : ℂ → ι → ℂ) (z : ℂ) (i : ι) : ℂ :=
  v z i / Complex.sqrt (wannierReflectedNormSq v z)

theorem wannier_normalized_section_strip {ι : Type*} [Fintype ι]
    (v : ℂ → ι → ℂ) (T b : ℝ) (hT : 0 < T) (hb : 0 < b)
    (hCont : ∀ i, Continuous (fun z => v z i))
    (hPer : Function.Periodic v (T : ℂ))
    (hHol : ∀ i z, |z.im| < b → DifferentiableAt ℂ (fun w => v w i) z)
    (hNonzero : ∀ x : ℝ, ∃ i, v x i ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ a < b ∧
      Function.Periodic (wannierSectionNormalized v) (T : ℂ) ∧
      (∀ i, DifferentiableOn ℂ (fun z => wannierSectionNormalized v z i)
        {z : ℂ | |z.im| ≤ a}) ∧
      ∀ x : ℝ, ∑ i, ‖wannierSectionNormalized v x i‖ ^ 2 = 1 := by
  sorry

theorem wannier_normalized_section_in_range {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℂ) (v : ℂ → ι → ℂ) (z : ℂ) (hfix : P *ᵥ v z = v z) :
    P *ᵥ wannierSectionNormalized v z = wannierSectionNormalized v z := by
  sorry

end Coelestis.SolidElectronic
