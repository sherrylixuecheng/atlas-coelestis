import CoelestisStatements.Response.RPAStability

/-!
# RS-09 · Zero modes and length-two chains of the finite real RPA matrix

For the actual RPA matrix with symmetric sum block and positive-definite
difference block, ordinary zero modes are controlled by the kernel of the
sum block. The generalized zero kernel stabilizes at the second power,
and every nonzero zero mode has a length-two lift. This includes the case
of a positive semidefinite sum block.

The proof uses the exact sum and difference coordinate action. Positivity
of the difference block forces the square-kernel condition to stabilize.
The lift is obtained using its inverse. The statement concerns the real
zero-frequency sector.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix

namespace Coelestis.Response

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Sum of the excitation and de-excitation coordinates. -/
def rpaAmplitudeSum (u : m ⊕ m → ℝ) : m → ℝ := u ∘ Sum.inl + u ∘ Sum.inr

/-- Difference of the excitation and de-excitation coordinates. -/
def rpaAmplitudeDifference (u : m ⊕ m → ℝ) : m → ℝ := u ∘ Sum.inl - u ∘ Sum.inr

/-- The real generalized zero kernel of the actual RPA operator stabilizes
at the square. Its first two kernels are given by the sum block. -/
theorem rpa_zero_generalized_kernels
    (A B : Matrix m m ℝ) (hS : (A - B).PosDef) (hP : (A + B).IsSymm) :
    let R := QM.ManyBody.rpaMatrix A B
    (∀ u, R *ᵥ u = 0 ↔
      rpaAmplitudeDifference u = 0 ∧ (A + B) *ᵥ rpaAmplitudeSum u = 0) ∧
    (∀ u, (R ^ 2) *ᵥ u = 0 ↔
      (A + B) *ᵥ rpaAmplitudeSum u = 0 ∧
        (A + B) *ᵥ ((A - B) *ᵥ rpaAmplitudeDifference u) = 0) ∧
    ∀ n : ℕ, 2 ≤ n → ∀ u, (R ^ n) *ᵥ u = 0 ↔ (R ^ 2) *ᵥ u = 0 := by
  sorry

/-- Inverting the difference block gives an explicit generalized lift of
every nonzero real eigenvector at zero. -/
theorem rpa_zero_mode_length_two_lift
    (A B : Matrix m m ℝ) (hS : (A - B).PosDef) (u : m ⊕ m → ℝ)
    (hZero : QM.ManyBody.rpaMatrix A B *ᵥ u = 0) (hNonzero : u ≠ 0) :
    let w := (A - B)⁻¹ *ᵥ rpaAmplitudeSum u
    let v := Sum.elim (fun i => w i / 2) (fun i => -(w i / 2))
    QM.ManyBody.rpaMatrix A B *ᵥ v = u ∧
      (QM.ManyBody.rpaMatrix A B ^ 2) *ᵥ v = 0 ∧ v ≠ 0 := by
  sorry

end Coelestis.Response
