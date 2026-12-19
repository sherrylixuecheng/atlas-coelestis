import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Module

/-!
# QF-121: Parameter-symmetric part of the one-loop QED vertex numerator

The four-dimensional Clifford contraction of the loop-momentum-independent
numerator gives `-2 B G A + (4m (Aμ + Bμ)) • 1 - (2m²) • G`, where
`A = (1-x)P - yQ`, `B = (1-y)Q - xP`, and `G = γ^μ`. Here `P`
and `Q` are the outgoing and incoming slashed momenta. We start after
this contraction and prove the on-shell sandwich and Gordon reduction.
Averaging under interchange of the two fermion parameters cancels the
longitudinal term. With `a = x+y` the result gives the Pauli numerator
`4 m² a(1-a)` in the sign convention of Eichmann,
[*Quantum Field Theory*](https://static.uni-graz.at/fileadmin/_Persoenliche_Webseite/eichmann_gernot/lecture-notes/QFT/Quantum_Field_Theory.pdf#page=106), equations (11.67)–(11.72), where the vertex integral has an overall
minus sign.

The statement takes the relevant Clifford anticommutators and both
external Dirac equations as explicit hypotheses. The loop integral,
regularization and charge normalization are separate.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

variable {A : Type*} [Ring A] [Algebra ℝ A]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The loop-momentum-independent numerator after the four-dimensional
gamma contraction, before the overall vertex sign. -/
def schwingerContractedNumerator (P Q G : A) (u v m x y : ℝ) : A :=
  (-2 : ℝ) • (((1 - y) • Q - x • P) * G * ((1 - x) • P - y • Q)) +
    (4 * m * ((1 - 2 * x) * u + (1 - 2 * y) * v)) • (1 : A) -
    (2 * m ^ 2) • G

/-- The Pauli structure with the mass factor omitted, `i σ^{μν} q_ν / 2`, for
`qslash = P-Q` and `σ^{μν} = (i/2)[γ^μ,γ^ν]`. -/
noncomputable def schwingerPauliStructure (P Q G : A) : A :=
  (-(1 / 4) : ℝ) • (G * (P - Q) - (P - Q) * G)

/-- In an on-shell matrix element the symmetric contracted numerator has
Pauli coefficient `-4m²(x+y)(1-x-y)` relative to `iσq/(2m)`. The
explicit Dirac coefficient uses `d = p' ⋅ p`. -/
theorem schwinger_symmetric_vertex_numerator
    (f : A →ₗ[ℝ] V) (P Q G : A) (m u v d x y : ℝ)
    (hP : ∀ X : A, f (P * X) = m • f X)
    (hQ : ∀ X : A, f (X * Q) = m • f X)
    (hPG : G * P + P * G = (2 * u) • (1 : A))
    (hQG : G * Q + Q * G = (2 * v) • (1 : A))
    (hPQ : Q * P + P * Q = (2 * d) • (1 : A)) :
    let a := x + y
    (1 / 2 : ℝ) • (f (schwingerContractedNumerator P Q G u v m x y) +
      f (schwingerContractedNumerator P Q G u v m y x)) =
      (4 * d * (1 - x) * (1 - y) - 2 * m ^ 2 * (a ^ 2 + 2 * x * y)) • f G -
        (4 * m * a * (1 - a)) • f (schwingerPauliStructure P Q G) := by
  have hrP : f P = m • f (1 : A) := by simpa using hP 1
  have hrQ : f Q = m • f (1 : A) := by simpa using hQ 1
  have hgP : G * P = (2 * u) • (1 : A) - P * G := eq_sub_of_add_eq hPG
  have hQg : Q * G = (2 * v) • (1 : A) - G * Q := eq_sub_of_add_eq' hQG
  have hQP : Q * P = (2 * d) • (1 : A) - P * Q := eq_sub_of_add_eq hPQ
  have hfPP : f (P * G * P) = (2 * m * u) • f 1 - m ^ 2 • f G := by
    rw [mul_assoc, hP, hgP, map_sub, map_smul, hP]
    module
  have hfPQ : f (P * G * Q) = m ^ 2 • f G := by
    rw [hQ, hP, smul_smul, pow_two]
  have hfQQ : f (Q * G * Q) = (2 * m * v) • f 1 - m ^ 2 • f G := by
    rw [hQ, hQg, map_sub, map_smul, hQ]
    module
  have hfQP : f (Q * G * P) =
      (2 * m * (u + v)) • f 1 - (2 * d + m ^ 2) • f G := by
    rw [hQg, sub_mul, smul_mul_assoc, one_mul, mul_assoc, hQP, mul_sub,
      mul_smul_comm, mul_one, ← mul_assoc, map_sub, map_sub, map_smul, map_smul,
      hQ, hgP, map_sub, map_smul, hP, hrP]
    module
  have hPauli : f (schwingerPauliStructure P Q G) =
      m • f G - ((u + v) / 2) • f 1 := by
    simp only [schwingerPauliStructure, mul_sub, sub_mul, map_smul, map_sub]
    rw [hP, hQ, hgP, hQg, map_sub, map_smul, map_sub, map_smul, hP, hQ]
    module
  dsimp
  simp only [schwingerContractedNumerator, map_add, map_sub, map_smul, sub_mul,
    mul_sub, smul_mul_assoc, mul_smul_comm, hfPP, hfPQ, hfQQ, hfQP, hPauli]
  module

end Coelestis.QuantumFieldTheory
