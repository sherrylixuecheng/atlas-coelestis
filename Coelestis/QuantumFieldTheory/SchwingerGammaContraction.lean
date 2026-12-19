import Coelestis.QuantumFieldTheory.SchwingerVertexNumerator
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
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

private theorem qedGammaSandwich_step (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (X Y : R) (coord : Fin 4 → ℝ)
    (hAnti : ∀ i, gamma i * X + X * gamma i = (2 * coord i) • (1 : R))
    (hCoord : ∑ i, (metric i * coord i) • gamma i = X) :
    qedGammaSandwich metric gamma (X * Y) =
      (2 : ℝ) • (Y * X) - X * qedGammaSandwich metric gamma Y := by
  unfold qedGammaSandwich
  calc
    (∑ i, metric i • (gamma i * (X * Y) * gamma i)) =
        ∑ i, ((2 : ℝ) • (Y * ((metric i * coord i) • gamma i)) -
          X * (metric i • (gamma i * Y * gamma i))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc (gamma i) X Y, eq_sub_of_add_eq (hAnti i)]
      simp only [sub_mul, smul_mul_assoc, one_mul, smul_sub, mul_smul_comm,
        smul_smul, mul_assoc]
      module
    _ = (2 : ℝ) • (Y * X) - X * ∑ i, metric i • (gamma i * Y * gamma i) := by
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, hCoord]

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
  let A := (1 - x) • P - y • Q
  let B := (1 - y) • Q - x • P
  let a := fun i => (1 - x) * p i - y * q i
  let b := fun i => (1 - y) * q i - x * p i
  have hAc : ∑ i, (metric i * a i) • gamma i = A := by
    change (∑ i, (metric i * a i) • gamma i) = (1 - x) • P - y • Q
    conv_lhs => simp only [a, mul_sub, sub_smul, Finset.sum_sub_distrib]
    rw [← hPc, ← hQc]
    simp only [Finset.smul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp only [smul_smul] <;> module
  have hBc : ∑ i, (metric i * b i) • gamma i = B := by
    change (∑ i, (metric i * b i) • gamma i) = (1 - y) • Q - x • P
    conv_lhs => simp only [b, mul_sub, sub_smul, Finset.sum_sub_distrib]
    rw [← hQc, ← hPc]
    simp only [Finset.smul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp only [smul_smul] <;> module
  have hA (i : Fin 4) : gamma i * A + A * gamma i = (2 * a i) • (1 : R) := by
    rw [show (2 * a i) • (1 : R) = (1 - x) • ((2 * p i) • (1 : R)) -
      y • ((2 * q i) • (1 : R)) by dsimp [a]; module, ← hP, ← hQ]
    simp only [A, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    module
  have hB (i : Fin 4) : gamma i * B + B * gamma i = (2 * b i) • (1 : R) := by
    rw [show (2 * b i) • (1 : R) = (1 - y) • ((2 * q i) • (1 : R)) -
      x • ((2 * p i) • (1 : R)) by dsimp [b]; module, ← hQ, ← hP]
    simp only [B, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    module
  have hOne (X : R) (c : Fin 4 → ℝ)
      (hc : ∀ i, gamma i * X + X * gamma i = (2 * c i) • (1 : R))
      (hcc : ∑ i, (metric i * c i) • gamma i = X) :
      qedGammaSandwich metric gamma X = (-2 : ℝ) • X := by
    have h := qedGammaSandwich_step metric gamma X 1 c hc hcc
    rw [mul_one, one_mul, hUnit, mul_smul_comm, mul_one] at h
    rw [h]
    module
  let U := (1 - x) * u - y * v
  let V := (1 - y) * v - x * u
  have hAG : G * A + A * G = (2 * U) • (1 : R) := by
    simp only [A, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    rw [show (2 * U) • (1 : R) = (1 - x) • ((2 * u) • (1 : R)) -
      y • ((2 * v) • (1 : R)) by dsimp [U]; module, ← hGP, ← hGQ]
    module
  have hGB : G * B + B * G = (2 * V) • (1 : R) := by
    simp only [B, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    rw [show (2 * V) • (1 : R) = (1 - y) • ((2 * v) • (1 : R)) -
      x • ((2 * u) • (1 : R)) by dsimp [V]; module, ← hGQ, ← hGP]
    module
  have hSandAG : qedGammaSandwich metric gamma (A * G) = (4 * U) • (1 : R) := by
    rw [qedGammaSandwich_step metric gamma A G a hA hAc, hOne G g hG hGc, mul_smul_comm]
    calc
      _ = (2 : ℝ) • (G * A + A * G) := by module
      _ = _ := by rw [hAG]; module
  have hSandGB : qedGammaSandwich metric gamma (G * B) = (4 * V) • (1 : R) := by
    rw [qedGammaSandwich_step metric gamma G B g hG hGc, hOne B b hB hBc, mul_smul_comm]
    calc
      _ = (2 : ℝ) • (G * B + B * G) := by module
      _ = _ := by rw [hGB]; module
  have hSandAGB : qedGammaSandwich metric gamma (A * G * B) = (-2 : ℝ) • (B * G * A) := by
    rw [mul_assoc, qedGammaSandwich_step metric gamma A (G * B) a hA hAc,
      hSandGB, mul_smul_comm, mul_one]
    have hMove : (G * B) * A + (B * G) * A = (2 * V) • A := by
      rw [← add_mul, hGB, smul_mul_assoc, one_mul]
    calc
      _ = (2 : ℝ) • ((G * B) * A + (B * G) * A) - (4 * V) • A -
          (2 : ℝ) • (B * G * A) := by module
      _ = _ := by rw [hMove]; module
  have hExpand : qedGammaSandwich metric gamma ((A + m • 1) * G * (B + m • 1)) =
      qedGammaSandwich metric gamma (A * G * B) +
        m • qedGammaSandwich metric gamma (A * G) +
        m • qedGammaSandwich metric gamma (G * B) +
        m ^ 2 • qedGammaSandwich metric gamma G := by
    let S : R →ₗ[ℝ] R :=
      { toFun := qedGammaSandwich metric gamma
        map_add' := fun X Y => by
          simp only [qedGammaSandwich, mul_add, add_mul, smul_add, Finset.sum_add_distrib]
        map_smul' := fun c X => by
          change qedGammaSandwich metric gamma (c • X) = c • qedGammaSandwich metric gamma X
          rw [qedGammaSandwich, qedGammaSandwich, Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
          module }
    have hWord : (A + m • (1 : R)) * G * (B + m • (1 : R)) =
        A * G * B + m • (A * G) + m • (G * B) + m ^ 2 • G := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      module
    change S ((A + m • 1) * G * (B + m • 1)) =
      S (A * G * B) + m • S (A * G) + m • S (G * B) + m ^ 2 • S G
    rw [hWord]
    simp only [map_add, map_smul]
  change qedGammaSandwich metric gamma ((A + m • 1) * G * (B + m • 1)) = _
  rw [hExpand, hSandAGB, hSandAG, hSandGB, hOne G g hG hGc]
  unfold schwingerContractedNumerator
  dsimp only [A, B, U, V]
  module
end Coelestis.QuantumFieldTheory
