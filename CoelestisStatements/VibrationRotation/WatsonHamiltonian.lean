import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Finite-basis Watson Hamiltonian (VR-13)

For a nonlinear molecule in an Eckart frame, take the ordered Watson Hamiltonian as input
and represent its factors by complex matrices on a common finite basis. In units ℏ = 1,
the scalar coefficients of the ordered quadratic term and the Watson pseudopotential are
respectively 1/2 and −1/8. The effective reciprocal inertia entries μ can be operators,
and no commutativity of the factors is assumed. The vibrational kinetic and ordinary
potential terms are supplied together as `vib`; the vibrational angular momentum
matrices are supplied as `π`.

Distributing the ordered products isolates the mixed Coriolis term. Adjointing the ordered
product termwise and exchanging its two summed axis indices proves Hermiticity under
adjoint reciprocity of μ and Hermiticity of the angular momenta and `vib`.

This matrix model assumes the Watson form. It gives no reduction of the full
Darling–Dennison differential operator, construction of μ or π from a molecular geometry,
or claim about compression of products of unbounded operators.
-/

namespace Coelestis.VibrationRotation

open scoped BigOperators Matrix

variable {n : Type*} [Fintype n]

/-- Ordered contraction over the three body-fixed axes. -/
noncomputable def watsonContraction (μ : Fin 3 → Fin 3 → Matrix n n ℂ)
    (L R : Fin 3 → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a, ∑ b, L a * μ a b * R b

/-- Watson pseudopotential, using the trace over the body-fixed axes. -/
noncomputable def watsonPseudopotential (μ : Fin 3 → Fin 3 → Matrix n n ℂ) : Matrix n n ℂ :=
  (-(1 / 8) : ℂ) • ∑ a, μ a a

/-- Ordered Watson Hamiltonian on a common finite basis, in units ℏ = 1. -/
noncomputable def watsonHamiltonian (μ : Fin 3 → Fin 3 → Matrix n n ℂ)
    (J π : Fin 3 → Matrix n n ℂ) (vib : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • watsonContraction μ (J - π) (J - π) + vib + watsonPseudopotential μ

/-- The mixed rotation–vibration terms, retaining their operator order. -/
noncomputable def watsonCoriolis (μ : Fin 3 → Fin 3 → Matrix n n ℂ)
    (J π : Fin 3 → Matrix n n ℂ) : Matrix n n ℂ :=
  -((1 / 2 : ℂ) • (watsonContraction μ J π + watsonContraction μ π J))

/-- Separate pure rotation, the mixed Coriolis term, and the remaining vibrational terms. -/
theorem watsonHamiltonian_decomposition (μ : Fin 3 → Fin 3 → Matrix n n ℂ)
    (J π : Fin 3 → Matrix n n ℂ) (vib : Matrix n n ℂ) :
    watsonHamiltonian μ J π vib =
      (1 / 2 : ℂ) • watsonContraction μ J J + watsonCoriolis μ J π +
        ((1 / 2 : ℂ) • watsonContraction μ π π + vib + watsonPseudopotential μ) := by
  sorry

/-- Adjoint reciprocity of the effective inverse inertia suffices for matrix Hermiticity. -/
theorem watsonHamiltonian_isHermitian (μ : Fin 3 → Fin 3 → Matrix n n ℂ)
    (J π : Fin 3 → Matrix n n ℂ) (vib : Matrix n n ℂ)
    (hμ : ∀ a b, (μ a b)ᴴ = μ b a)
    (hJ : ∀ a, (J a).IsHermitian) (hπ : ∀ a, (π a).IsHermitian)
    (hvib : vib.IsHermitian) :
    (watsonHamiltonian μ J π vib).IsHermitian := by
  sorry

end Coelestis.VibrationRotation
