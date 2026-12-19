import QIT.Nonlocality.Tsirelson

/-!
# QI-11.2–11.4 · Tsirelson bound, PR box and attainment

In the two-setting, binary-outcome CHSH experiment, assume the probability
table admits a finite-dimensional quantum realization with local POVMs.
Reversing Alice's outcome signs gives the opposite bound on the same CHSH
functional. The two-qubit singlet attains the positive endpoint.
The no-signaling PR box has S = 4, excluding any such realization.
Scientific review is pending.
-/

namespace Coelestis.QuantumInformation

/-- The absolute CHSH value of a finite-dimensional quantum behavior is at most 2√2. -/
theorem chsh_abs_le_two_mul_sqrt_two (p : QIT.Bell.CHSHBehavior)
    (hp : QIT.Bell.IsQuantum p) : |QIT.Bell.CHSH.value p| ≤ 2 * Real.sqrt 2 := by
  sorry

/-- The Popescu–Rohrlich box is no-signaling but has no finite quantum realization. -/
theorem pr_box_no_signaling_not_quantum :
    QIT.Bell.IsNoSignaling QIT.Bell.CHSH.prBox ∧ ¬ QIT.Bell.IsQuantum QIT.Bell.CHSH.prBox := by
  sorry

namespace Singlet

open QIT QIT.Bell QIT.TwoQubit
open scoped ComplexOrder Kronecker

-- Stable names for the measurement definitions used by the realization.
namespace Witness

theorem half_add_pos (A : CMatrix Bool) (hHerm : A.IsHermitian)
    (hSquare : A * A = 1) : ((1 / 2 : ℂ) • (1 + A)).PosSemidef := by
  let P : CMatrix Bool := (1 / 2 : ℂ) • (1 + A)
  have hProjection : Matrix.conjTranspose P * P = P := by
    dsimp only [P]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hHerm.eq]
    simp only [star_div₀, star_one, star_ofNat, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      add_mul, mul_add, one_mul, mul_one, hSquare]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  change P.PosSemidef
  rw [← hProjection]
  exact Matrix.posSemidef_conjTranspose_mul_self P

noncomputable def spectralPOVM (A : CMatrix Bool) (hHerm : A.IsHermitian)
    (hSquare : A * A = 1) : POVM Bool Bool where
  effects
    | false => (1 / 2 : ℂ) • (1 + A)
    | true => (1 / 2 : ℂ) • (1 - A)
  pos b := by
    cases b
    · exact half_add_pos A hHerm hSquare
    · simpa only [← sub_eq_add_neg] using
        half_add_pos (-A) hHerm.neg (by simpa only [neg_mul, mul_neg, neg_neg] using hSquare)
  sum_eq_one := by
    rw [Fintype.sum_bool]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring

def aliceAxis (x : Fin 2) : CMatrix Bool := if x = 0 then sigmaZ else sigmaX

noncomputable def bobAxis (y : Fin 2) : CMatrix Bool :=
  -(invSqrtTwo • (if y = 0 then sigmaZ + sigmaX else sigmaZ - sigmaX))

theorem aliceAxis_hermitian (x : Fin 2) : (aliceAxis x).IsHermitian := by
  by_cases hx : x = 0 <;> simp [aliceAxis, hx, sigmaZ_isHermitian, sigmaX_isHermitian]

theorem aliceAxis_square (x : Fin 2) : aliceAxis x * aliceAxis x = 1 := by
  by_cases hx : x = 0 <;> simp [aliceAxis, hx, sigmaZ_mul_self, sigmaX_mul_self]

noncomputable def aliceMeasurement (x : Fin 2) : POVM Bool Bool :=
  spectralPOVM (aliceAxis x) (aliceAxis_hermitian x) (aliceAxis_square x)

theorem pauli_anticommute : sigmaZ * sigmaX = -(sigmaX * sigmaZ) := by
  ext i j
  cases i <;> cases j <;> norm_num [sigmaZ, sigmaX, Matrix.mul_apply]

theorem bobAxis_hermitian (y : Fin 2) : (bobAxis y).IsHermitian := by
  have hScalar : IsSelfAdjoint invSqrtTwo := star_invSqrtTwo
  by_cases hy : y = 0
  · simpa only [bobAxis, hy, ite_true] using
      ((sigmaZ_isHermitian.add sigmaX_isHermitian).smul hScalar).neg
  · simpa only [bobAxis, hy, ite_false] using
      ((sigmaZ_isHermitian.sub sigmaX_isHermitian).smul hScalar).neg

theorem bobAxis_square (y : Fin 2) : bobAxis y * bobAxis y = 1 := by
  by_cases hy : y = 0 <;>
    simp only [bobAxis, hy, ite_true, ite_false, neg_mul, mul_neg,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      add_mul, mul_add, sub_mul, mul_sub, sigmaZ_mul_self, sigmaX_mul_self, pauli_anticommute]
  all_goals
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
    calc
      _ = (invSqrtTwo * invSqrtTwo) * ((1 : CMatrix Bool) i j * 2) := by ring
      _ = _ := by rw [invSqrtTwo_mul_self]; ring

noncomputable def bobMeasurement (y : Fin 2) : POVM Bool Bool :=
  spectralPOVM (bobAxis y) (bobAxis_hermitian y) (bobAxis_square y)

noncomputable def jointMeasurement (M N : POVM Bool Bool) :
    POVM (Bool × Bool) (Bool × Bool) where
  effects b := M.effects b.1 ⊗ₖ N.effects b.2
  pos b := (M.pos b.1).kronecker (N.pos b.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← Matrix.kronecker_add, ← Matrix.add_kronecker]
    rw [add_comm (M.effects true), add_comm (N.effects true), M.binary_sum_effects,
      N.binary_sum_effects, Matrix.one_kronecker_one]

end Witness

open Witness

@[reducible] noncomputable def realization : QuantumRealization (Fin 2) (Fin 2) Bool Bool where
  HA := Bool
  HB := Bool
  rho := singletState
  alice := aliceMeasurement
  bob := bobMeasurement
  joint x y := jointMeasurement (aliceMeasurement x) (bobMeasurement y)
  joint_effects _ _ _ := rfl

/-- Proof auxiliary · QI-11.9. -/
theorem alice_eq (x : Fin 2) : (realization.alice x).binaryObservable =
    (if x = 0 then sigmaZ else sigmaX) := by
  sorry

/-- Proof auxiliary · QI-11.10. -/
theorem bob_eq (y : Fin 2) : (realization.bob y).binaryObservable =
    -(invSqrtTwo • (if y = 0 then sigmaZ + sigmaX else sigmaZ - sigmaX)) := by
  sorry

/-- Scientific result · QI-11.11. -/
theorem correlator_eq (x y : Fin 2) :
    ((singletState.matrix * Matrix.kronecker (if x = 0 then sigmaZ else sigmaX)
      (-(invSqrtTwo • (if y = 0 then sigmaZ + sigmaX else sigmaZ - sigmaX)))).trace).re =
      (if x = 1 ∧ y = 1 then -(Real.sqrt 2 / 2) else Real.sqrt 2 / 2) := by
  sorry

end Singlet

/-- QI-11.4. A finite-dimensional quantum behavior attains the positive CHSH
bound. The intended witness is the singlet with two projective measurements
per party. This is an existence result, with no uniqueness assertion. -/
theorem tsirelson_attained :
    ∃ p : QIT.Bell.CHSHBehavior, QIT.Bell.IsQuantum p ∧
      QIT.Bell.CHSH.value p = 2 * Real.sqrt 2 := by
  sorry

end Coelestis.QuantumInformation
