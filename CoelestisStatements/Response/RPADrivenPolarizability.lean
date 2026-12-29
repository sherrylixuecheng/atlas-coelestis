import CoelestisStatements.Response.RPAStability

/-!
# RS-09 / RS-08 · Driven finite real Casida response

The supplied real RPA blocks determine driven equations for the sum and
difference of the excitation and de-excitation amplitudes. If the difference
block is positive definite and the shifted Casida matrix is invertible,
the equations have a unique solution and give the weighted Casida resolvent
for the directional response. With a positive-definite sum block the
zero-frequency response is the inverse sum-block quadratic form appearing
in the static RHF polarizability when the sum block is its CPHF Hessian.

The proof eliminates the difference amplitude and conjugates the reduced
sum equation by the positive square root of the difference block. The block
model and the real driving vector are inputs.
-/

set_option autoImplicit false

open Matrix
open scoped MatrixOrder

namespace Coelestis.Response

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The off-resonant driven RPA equations have a unique solution, with the
directional response given by the weighted Casida resolvent. -/
theorem rpaDriven_casida_response
    (A B : Matrix m m ℝ) (b : m → ℝ) (ω : ℝ) (hS : (A - B).PosDef)
    (hOff : IsUnit (QM.ManyBody.casidaMatrix A B - ω ^ 2 • (1 : Matrix m m ℝ))) :
    let J := CFC.sqrt (A - B)
    let K := QM.ManyBody.casidaMatrix A B - ω ^ 2 • (1 : Matrix m m ℝ)
    let z := K⁻¹ *ᵥ (J *ᵥ b)
    let s := J *ᵥ z
    let d := ω • ((A - B)⁻¹ *ᵥ s)
    ((A + B) *ᵥ s - ω • d = b) ∧
      ((A - B) *ᵥ d - ω • s = 0) ∧
      (∀ p q : m → ℝ, (A + B) *ᵥ p - ω • q = b →
        (A - B) *ᵥ q - ω • p = 0 → p = s ∧ q = d) ∧
      4 * (b ⬝ᵥ s) = 4 * ((J *ᵥ b) ⬝ᵥ z) := by
  sorry

/-- For two positive-definite real RPA blocks the zero-frequency weighted
Casida resolvent equals the static inverse sum-block quadratic form. -/
theorem rpaDriven_casida_zero_frequency
    (A B : Matrix m m ℝ) (b : m → ℝ)
    (hP : (A + B).PosDef) (hS : (A - B).PosDef) :
    let J := CFC.sqrt (A - B)
    4 * ((J *ᵥ b) ⬝ᵥ ((QM.ManyBody.casidaMatrix A B)⁻¹ *ᵥ (J *ᵥ b))) =
      4 * (b ⬝ᵥ ((A + B)⁻¹ *ᵥ b)) := by
  sorry

end Coelestis.Response
