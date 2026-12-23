import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib

/-!
# BS-15 · Holomorphic orthogonalization of two Bloch columns

Reflecting momentum before conjugation extends the real-axis Gram
entries holomorphically in any finite number of complex variables.
A division-free Gram–Schmidt step yields two orthogonal nonzero
columns on the real locus. Principal square roots then normalize
them on an open neighborhood of that locus. They stay in the input
span; the Chern classification and extension to arbitrary frame
rank remain separate.
-/

set_option autoImplicit false
open Complex
open scoped ComplexConjugate BigOperators

namespace Coelestis.SolidElectronic

noncomputable def wannierGramPair {d ι : Type*} [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ) (z : d → ℂ) : ℂ :=
  ∑ i, conj (v (fun j => conj (z j)) i) * w z i

noncomputable def wannierGramResidual {d ι : Type*} [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ) (z : d → ℂ) (i : ι) : ℂ :=
  wannierGramPair v v z * w z i - wannierGramPair v w z * v z i

noncomputable def wannierGramUnit {d ι : Type*} [Fintype ι]
    (v : (d → ℂ) → ι → ℂ) (z : d → ℂ) (i : ι) : ℂ :=
  v z i / Complex.sqrt (wannierGramPair v v z)

theorem wannier_gram_pair_real_self {d ι : Type*} [Fintype ι]
    (v : (d → ℂ) → ι → ℂ) (x : d → ℝ) :
    wannierGramPair v v (fun j => x j) = ((∑ i, ‖v (fun j => x j) i‖ ^ 2 : ℝ) : ℂ) := by sorry

theorem wannier_gram_residual_orthogonal {d ι : Type*} [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ) (z : d → ℂ) :
    wannierGramPair v (wannierGramResidual v w) z = 0 := by sorry

theorem wannier_gram_residual_nonzero {d ι : Type*} [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ) (z : d → ℂ)
    (h : wannierGramPair v v z ≠ 0) (hi : ∀ c : ℂ, w z ≠ c • v z) :
    wannierGramResidual v w z ≠ 0 := by sorry

theorem wannier_gram_unit_real {d ι : Type*} [Fintype ι]
    (v : (d → ℂ) → ι → ℂ) (x : d → ℝ) (h : v (fun j => x j) ≠ 0) :
    ∑ i, ‖wannierGramUnit v (fun j => x j) i‖ ^ 2 = 1 := by sorry

theorem wannier_gram_units_orthogonal {d ι : Type*} [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ) (z : d → ℂ)
    (h : wannierGramPair v w z = 0) :
    wannierGramPair (wannierGramUnit v) (wannierGramUnit w) z = 0 := by sorry

/-- A holomorphic Gram entry with positive real part permits local normalization. -/
theorem wannier_gram_unit_differentiableAt {d ι : Type*} [Fintype d] [Fintype ι]
    (v : (d → ℂ) → ι → ℂ) (z : d → ℂ) (i : ι)
    (hv : DifferentiableAt ℂ (fun w => v w i) z)
    (hG : DifferentiableAt ℂ (wannierGramPair v v) z)
    (hp : 0 < (wannierGramPair v v z).re) :
    DifferentiableAt ℂ (fun w => wannierGramUnit v w i) z := by sorry

theorem wannier_gram_two_column_real {d ι : Type*} [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ) (x : d → ℝ)
    (hv : v (fun j => x j) ≠ 0)
    (hi : ∀ c : ℂ, w (fun j => x j) ≠ c • v (fun j => x j)) :
    let z : d → ℂ := fun j => x j
    let u := wannierGramResidual v w
    (∑ i, ‖wannierGramUnit v z i‖ ^ 2 = 1) ∧
    (∑ i, ‖wannierGramUnit u z i‖ ^ 2 = 1) ∧
    wannierGramPair (wannierGramUnit v) (wannierGramUnit u) z = 0 := by sorry

theorem wannier_gram_pair_differentiable {d ι : Type*} [Fintype d] [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ)
    (hv : ∀ i, Differentiable ℂ (fun z => v z i))
    (hw : ∀ i, Differentiable ℂ (fun z => w z i)) :
    Differentiable ℂ (wannierGramPair v w) := by sorry

theorem wannier_gram_two_column_holomorphic {d ι : Type*} [Fintype d] [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ)
    (hv : ∀ i, Differentiable ℂ (fun z => v z i))
    (hw : ∀ i, Differentiable ℂ (fun z => w z i))
    (hReal : ∀ x : d → ℝ, v (fun j => x j) ≠ 0 ∧
      ∀ c : ℂ, w (fun j => x j) ≠ c • v (fun j => x j)) :
    ∃ U : Set (d → ℂ), IsOpen U ∧ (∀ x : d → ℝ, (fun j => (x j : ℂ)) ∈ U) ∧
      ∀ i, DifferentiableOn ℂ (fun z => wannierGramUnit v z i) U ∧
        DifferentiableOn ℂ (fun z => wannierGramUnit (wannierGramResidual v w) z i) U := by sorry

theorem wannier_gram_two_column_periodic {d ι : Type*} [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ) (t : d → ℝ)
    (hv : Function.Periodic v (fun j => (t j : ℂ)))
    (hw : Function.Periodic w (fun j => (t j : ℂ))) :
    Function.Periodic (wannierGramUnit v) (fun j => (t j : ℂ)) ∧
      Function.Periodic (wannierGramUnit (wannierGramResidual v w)) (fun j => (t j : ℂ)) := by sorry

end Coelestis.SolidElectronic
