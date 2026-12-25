import CoelestisStatements.QuantumFieldTheory.SchwingerGammaContraction
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# QF-03 · Loop-momentum terms of the one-loop vertex numerator under symmetric integration

After Feynman parameterization and the shift of the loop momentum `k`, the
one-loop QED vertex numerator is the gamma sandwich
`Σᵢ ηᵢ γᵢ (k̸ + A + m) G (k̸ + B + m) γᵢ`, with
`A = (1-x)P - yQ`, `B = (1-y)Q - xP`, `k̸ = Σᵢ ηᵢ kᵢ γᵢ` and `G = γ^μ`.
It is a polynomial of degree two in the loop components `kᵢ`.

The loop integration at fixed Feynman parameters is modelled as a real-linear
functional `E` on polynomials in the four loop components (the integral
against the symmetric loop weight). Its symmetric-integration moments are
explicit hypotheses: odd moments vanish and `E(kᵢ kⱼ) = δᵢⱼ ηᵢ s`. The
vertex-valued loop integral `J` is defined weakly: every linear functional
on the matrix-element space commutes with the integration.

We prove that the terms linear in `k` integrate to zero, and the quadratic
term integrates to `4 s G`. The quadratic moment `s` is regulator dependent
and is left free. The integrated numerator is
`E(1)` times the loop-independent contracted numerator plus a multiple of
`G`. With both external Dirac equations, the on-shell Gordon reduction of
QF-71 then shows that the loop-momentum terms do not enter the Pauli
coefficient: after symmetrizing the fermion parameters, the Pauli
coefficient is `-E(1) · 4m a(1-a)` with `a = x + y`.

Not covered: the radial value of `E(1)`, the Feynman-parameter integral,
Wick rotation and renormalization. The gamma contraction is
`schwinger_raw_gamma_contraction` (GPT-6.2 Sol); the Gordon reduction is
QF-71.
Catalogue id: QF-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

variable {R : Type*} [Ring R] [Algebra ℝ R]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Slashed loop momentum `k̸ = Σᵢ ηᵢ kᵢ γᵢ` in the gamma frame. -/
def schwingerLoopSlash (metric : Fin 4 → ℝ) (gamma : Fin 4 → R) (k : Fin 4 → ℝ) : R :=
  ∑ i, (metric i * k i) • gamma i

/-- Shifted one-loop vertex numerator at Feynman parameters `x`, `y` and loop
momentum `k`, before the overall vertex sign. -/
def schwingerLoopNumerator (metric : Fin 4 → ℝ) (gamma : Fin 4 → R) (P Q G : R)
    (m x y : ℝ) (k : Fin 4 → ℝ) : R :=
  qedGammaSandwich metric gamma
    ((schwingerLoopSlash metric gamma k + (((1 - x) • P - y • Q) + m • (1 : R))) * G *
      (schwingerLoopSlash metric gamma k + (((1 - y) • Q - x • P) + m • (1 : R))))

/-- `J` is the loop integral of the vector-valued polynomial integrand `F`
against the functional `E`: every linear functional `φ` satisfies
`φ J = E p` for each polynomial `p` that evaluates to `φ ∘ F`. -/
def IsSchwingerWeakLoopIntegral (E : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ)
    (F : (Fin 4 → ℝ) → V) (J : V) : Prop :=
  ∀ φ : Module.Dual ℝ V, ∀ p : MvPolynomial (Fin 4) ℝ,
    (∀ k, MvPolynomial.eval k p = φ (F k)) → φ J = E p

/-- Symmetric integration of the loop numerator: the linear terms vanish and
the quadratic term contributes only `4 s G`. -/
theorem schwinger_loop_numerator_integral (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (f : R →ₗ[ℝ] V) (P Q G : R) (p q g : Fin 4 → ℝ) (u v m x y s : ℝ)
    (E : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ) (J : V)
    (hMetricSq : ∀ i, metric i * metric i = 1)
    (hUnit : qedGammaSandwich metric gamma 1 = (4 : ℝ) • (1 : R))
    (hP : ∀ i, gamma i * P + P * gamma i = (2 * p i) • (1 : R))
    (hQ : ∀ i, gamma i * Q + Q * gamma i = (2 * q i) • (1 : R))
    (hG : ∀ i, gamma i * G + G * gamma i = (2 * g i) • (1 : R))
    (hPc : ∑ i, (metric i * p i) • gamma i = P)
    (hQc : ∑ i, (metric i * q i) • gamma i = Q)
    (hGc : ∑ i, (metric i * g i) • gamma i = G)
    (hGP : G * P + P * G = (2 * u) • (1 : R))
    (hGQ : G * Q + Q * G = (2 * v) • (1 : R))
    (hOdd : ∀ i, E (MvPolynomial.X i) = 0)
    (hEven : ∀ i j, E (MvPolynomial.X i * MvPolynomial.X j) =
      if i = j then metric i * s else 0)
    (hJ : IsSchwingerWeakLoopIntegral E
      (fun k => f (schwingerLoopNumerator metric gamma P Q G m x y k)) J) :
    J = E 1 • f (schwingerContractedNumerator P Q G u v m x y) + (4 * s) • f G :=
  sorry

/-- After symmetric loop integration and symmetrization of the fermion
parameters, the on-shell Pauli coefficient is `-E(1) · 4m a(1-a)` with
`a = x + y`. The loop-momentum terms change only the coefficient of `G`. -/
theorem schwinger_loop_pauli_coefficient (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (f : R →ₗ[ℝ] V) (P Q G : R) (p q g : Fin 4 → ℝ) (u v d m x y sxy syx : ℝ)
    (Exy Eyx : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ) (Jxy Jyx : V)
    (hMetricSq : ∀ i, metric i * metric i = 1)
    (hUnit : qedGammaSandwich metric gamma 1 = (4 : ℝ) • (1 : R))
    (hP : ∀ i, gamma i * P + P * gamma i = (2 * p i) • (1 : R))
    (hQ : ∀ i, gamma i * Q + Q * gamma i = (2 * q i) • (1 : R))
    (hG : ∀ i, gamma i * G + G * gamma i = (2 * g i) • (1 : R))
    (hPc : ∑ i, (metric i * p i) • gamma i = P)
    (hQc : ∑ i, (metric i * q i) • gamma i = Q)
    (hGc : ∑ i, (metric i * g i) • gamma i = G)
    (hGP : G * P + P * G = (2 * u) • (1 : R))
    (hGQ : G * Q + Q * G = (2 * v) • (1 : R))
    (hPQ : Q * P + P * Q = (2 * d) • (1 : R))
    (hOnP : ∀ X : R, f (P * X) = m • f X)
    (hOnQ : ∀ X : R, f (X * Q) = m • f X)
    (hOddXY : ∀ i, Exy (MvPolynomial.X i) = 0)
    (hEvenXY : ∀ i j, Exy (MvPolynomial.X i * MvPolynomial.X j) =
      if i = j then metric i * sxy else 0)
    (hOddYX : ∀ i, Eyx (MvPolynomial.X i) = 0)
    (hEvenYX : ∀ i j, Eyx (MvPolynomial.X i * MvPolynomial.X j) =
      if i = j then metric i * syx else 0)
    (hSameNorm : Eyx 1 = Exy 1)
    (hJxy : IsSchwingerWeakLoopIntegral Exy
      (fun k => f (schwingerLoopNumerator metric gamma P Q G m x y k)) Jxy)
    (hJyx : IsSchwingerWeakLoopIntegral Eyx
      (fun k => f (schwingerLoopNumerator metric gamma P Q G m y x k)) Jyx) :
    let a := x + y
    (1 / 2 : ℝ) • (Jxy + Jyx) =
      (Exy 1 * (4 * d * (1 - x) * (1 - y) - 2 * m ^ 2 * (a ^ 2 + 2 * x * y)) +
          2 * (sxy + syx)) • f G -
        (Exy 1 * (4 * m * a * (1 - a))) • f (schwingerPauliStructure P Q G) :=
  sorry

end Coelestis.QuantumFieldTheory
