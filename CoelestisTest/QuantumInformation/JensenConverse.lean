import Coelestis.QuantumInformation.JensenConverse

open Coelestis.QuantumInformation

open LownerHeinzTheorem JensenOperatorInequality

example {f : ℝ → ℝ} (h : CondV (ℋ := ℂ) f) :
    OperatorConvexOn (ℋ := ℂ) (Set.Ici (0 : ℝ)) f :=
  jensen_two_operator_implies_convexOn h

/-- Known answer: the real functional calculus of the identity function fixes the identity
operator on `ℂ`. -/
example : LownerHeinzTheorem.cfcR (ℋ := ℂ) id (1 : ℂ →L[ℂ] ℂ) = 1 :=
  cfc_id ℝ (1 : ℂ →L[ℂ] ℂ) (IsSelfAdjoint.one (ℂ →L[ℂ] ℂ))

/-- The identity function satisfies the two-operator Jensen hypothesis on `ℂ`: both sides
equal `X* A X + Y* B Y`. -/
private theorem condV_id : CondV (ℋ := ℂ) id := by
  intro A B X Y hA hB _ _ _
  have hM : IsSelfAdjoint (star X * A * X + star Y * B * Y) :=
    (hA.conjugate' X).add (hB.conjugate' Y)
  dsimp only [LownerHeinzTheorem.cfcR, LownerHeinzCore.cfcR]
  rw [cfc_id ℝ _ hM, cfc_id ℝ A hA, cfc_id ℝ B hB]

/-- QI-109 applied to `f = id` on `ℂ` with the hypothesis discharged. -/
example : OperatorConvexOn (ℋ := ℂ) (Set.Ici (0 : ℝ)) id :=
  jensen_two_operator_implies_convexOn condV_id

/-- The non-identity linear function `f x = 2x` satisfies the two-operator Jensen
hypothesis on the non-commutative space `ℂ²`: both sides equal `2 (X* A X + Y* B Y)`. -/
private theorem condV_double : CondV (ℋ := EuclideanSpace ℂ (Fin 2)) (fun x => 2 * x) := by
  intro A B X Y hA hB _ _ _
  have hM : IsSelfAdjoint (star X * A * X + star Y * B * Y) :=
    (hA.conjugate' X).add (hB.conjugate' Y)
  dsimp only [LownerHeinzTheorem.cfcR, LownerHeinzCore.cfcR]
  rw [cfc_const_mul_id (2 : ℝ) _ hM, cfc_const_mul_id (2 : ℝ) A hA,
    cfc_const_mul_id (2 : ℝ) B hB]
  simp only [mul_smul_comm, smul_mul_assoc, smul_add, le_refl]

/-- QI-109 on `ℂ²` for `f x = 2x`. -/
example : OperatorConvexOn (ℋ := EuclideanSpace ℂ (Fin 2)) (Set.Ici (0 : ℝ))
    (fun x => 2 * x) :=
  jensen_two_operator_implies_convexOn condV_double
