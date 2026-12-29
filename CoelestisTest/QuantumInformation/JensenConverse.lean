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

-- ==== appended: R-QI01-18-19-56 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- The constant function `1` is operator convex on all of `ℝ`, on every Hilbert space:
both sides of the defining inequality equal `1`. It has `f(0) = 1 > 0`, so it lies outside the
`f(0) ≤ 0` hypothesis of the two-operator Hansen–Pedersen form (QI-18.1/QI-18.2). -/
private theorem operatorConvexOnAll_const_one :
    LownerHeinzTheorem.OperatorConvexOnAll.{0} Set.univ (fun _ : ℝ => (1 : ℝ)) := by
  intro K _ _ _ _ A B t hA hB _ _ _ _
  have hM : IsSelfAdjoint ((1 - t) • A + t • B) :=
    ((IsSelfAdjoint.all (1 - t)).smul hA).add ((IsSelfAdjoint.all t).smul hB)
  dsimp only [LownerHeinzTheorem.cfcR, LownerHeinzCore.cfcR]
  rw [cfc_const (1 : ℝ) _ hM, cfc_const (1 : ℝ) A hA, cfc_const (1 : ℝ) B hB, map_one,
    ← add_smul, sub_add_cancel, one_smul]

/-- A real multiple of the identity on `ℂ` is self-adjoint. -/
private theorem isSelfAdjoint_ofReal_smul_one (r : ℝ) :
    IsSelfAdjoint ((r : ℂ) • (1 : ℂ →L[ℂ] ℂ)) :=
  (show IsSelfAdjoint (r : ℂ) by
    rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]).smul (IsSelfAdjoint.one _)

/-- Two unital weights on `ℂ`: `aᵢ = (√2)⁻¹ · 1`. -/
private noncomputable def halfWeights : Fin 2 → (ℂ →L[ℂ] ℂ) :=
  fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)

private theorem star_halfWeights (i : Fin 2) : star (halfWeights i) = halfWeights i :=
  (isSelfAdjoint_ofReal_smul_one _).star_eq

/-- The two inputs `x = (0, 2)`. -/
private noncomputable def zeroTwo : Fin 2 → (ℂ →L[ℂ] ℂ) :=
  ![0, ((2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)]

private theorem halfWeights_unital : ∑ i, star (halfWeights i) * halfWeights i = 1 := by
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp only [Fin.sum_univ_two, star_halfWeights]
  simp only [halfWeights, smul_mul_smul, mul_one]
  refine ContinuousLinearMap.ext_ring ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul, mul_one]
  exact_mod_cast hr

/-- Non-vacuity witness: QI-109.2 applies on `ℂ` with two terms, unital weights, two different
self-adjoint operators `0` and `2`, and the constant function `1` (where `f(0) > 0`). -/
example :
    cfc (fun _ : ℝ => (1 : ℝ)) (∑ i, star (halfWeights i) * zeroTwo i * halfWeights i) ≤
      ∑ i, star (halfWeights i) * cfc (fun _ : ℝ => (1 : ℝ)) (zeroTwo i) * halfWeights i :=
  jensen_operator_inequality_finite_sum Set.ordConnected_univ @operatorConvexOnAll_const_one
    continuousOn_const zeroTwo halfWeights
    (fun i => by
      fin_cases i
      · exact IsSelfAdjoint.zero _
      · exact isSelfAdjoint_ofReal_smul_one 2)
    (fun _ => Set.subset_univ _) halfWeights_unital

/-- Known answer: with these weights, the compressed operator `Σ aᵢ* xᵢ aᵢ` for `x = (0, 2)` is
the midpoint `1`. -/
example : ∑ i, star (halfWeights i) * zeroTwo i * halfWeights i = 1 := by
  have hr : (Real.sqrt 2)⁻¹ * 2 * (Real.sqrt 2)⁻¹ = 1 := by
    rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [Fin.sum_univ_two, star_halfWeights, zeroTwo, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, zero_mul, zero_add]
  simp only [halfWeights, smul_mul_smul, mul_one]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hr, Complex.ofReal_one, one_smul]
