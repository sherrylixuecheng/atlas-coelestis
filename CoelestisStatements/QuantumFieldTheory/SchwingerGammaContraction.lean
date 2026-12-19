import CoelestisStatements.QuantumFieldTheory.SchwingerVertexNumerator
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Four-dimensional Clifford contraction of the QED vertex (QF-03 supplement)

In an orthogonal Clifford frame, write the contraction as the metric-weighted
sum of left and right gamma multiplications. Anticommuting each left gamma
across one slashed factor yields a recursion. In four dimensions the
recursion reverses the three-factor word with coefficient −2 and contracts
the two-factor words to scalars. These identities give the loop-independent
contracted Schwinger numerator used by the on-shell Pauli reduction.
Loop integration and charge renormalization remain separate.
-/

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false


variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Metric-weighted gamma sandwich in a four-component frame. -/
def qedGammaSandwich (metric : Fin 4 → ℝ) (gamma : Fin 4 → R) (X : R) : R :=
  ∑ i, metric i • (gamma i * X * gamma i)

/-- The contraction of the unshifted loop-independent vertex numerator. The
anticommutators encode the Clifford coordinates of the two slashes and the
selected external gamma. The unit contraction is four in four dimensions. -/
theorem schwinger_raw_gamma_contraction (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (P Q G : R) (p q g : Fin 4 → ℝ) (u v m x y : ℝ)
    (hUnit : qedGammaSandwich metric gamma 1 = (4 : ℝ) • (1 : R))
    (hP : ∀ i, gamma i * P + P * gamma i = (2 * p i) • (1 : R))
    (hQ : ∀ i, gamma i * Q + Q * gamma i = (2 * q i) • (1 : R))
    (hG : ∀ i, gamma i * G + G * gamma i = (2 * g i) • (1 : R))
    (hPc : ∑ i, (metric i * p i) • gamma i = P)
    (hQc : ∑ i, (metric i * q i) • gamma i = Q)
    (hGc : ∑ i, (metric i * g i) • gamma i = G)
    (hGP : G * P + P * G = (2 * u) • (1 : R))
    (hGQ : G * Q + Q * G = (2 * v) • (1 : R)) :
    qedGammaSandwich metric gamma
      ((((1 - x) • P - y • Q) + m • (1 : R)) * G *
        (((1 - y) • Q - x • P) + m • (1 : R))) =
      schwingerContractedNumerator P Q G u v m x y := by
  sorry

end Coelestis.QuantumFieldTheory
