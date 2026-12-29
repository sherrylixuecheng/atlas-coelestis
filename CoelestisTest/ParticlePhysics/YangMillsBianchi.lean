import Coelestis.ParticlePhysics.YangMillsBianchi
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Coelestis.ParticlePhysics

example : ymJetCurvature (R := ℤ) (fun _ => 0) (fun i _ => if i = 0 then 2 else 0) 0 1 = 2 := by
  norm_num [ymJetCurvature]

example : ymJetCovariantCurvature (R := ℤ) (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 3)
      0 1 2 +
    ymJetCovariantCurvature (R := ℤ) (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 3)
      1 2 0 +
    ymJetCovariantCurvature (R := ℤ) (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 3)
      2 0 1 = 0 :=
  ym_jet_bianchi (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 3) (fun _ _ _ => rfl)

/-! Non-Abelian instance over 2×2 integer matrices: A₀ = E, A₁ = F, A₂ = H, the
sl(2) generators, with [E, F] = H, [H, E] = 2E, [H, F] = −2F. Derivatives vanish,
so every term comes from commutators. -/

/-- The sl(2) triple (E, F, H) as constant connection values. -/
private def sl2Connection : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![0, 1; 0, 0], !![0, 0; 1, 0], !![1, 0; 0, -1]]

/-- The connection values do not commute: F₀₁ = [E, F] = H ≠ 0. -/
example : ymJetCurvature sl2Connection (fun _ _ => 0) 0 1 = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ymJetCurvature, sl2Connection, Matrix.mul_apply, Fin.sum_univ_two]

/-- An individual covariant term is nonzero: ∇₀F₁₂ = [E, [F, H]] = [E, 2F] = 2H. -/
example : ymJetCovariantCurvature sl2Connection (fun _ _ => 0) (fun _ _ _ => 0) 0 1 2 =
    !![2, 0; 0, -2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ymJetCovariantCurvature, ymJetCurvature, sl2Connection, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- The cyclic sum nevertheless vanishes by the Bianchi identity. -/
example :
    ymJetCovariantCurvature sl2Connection (fun _ _ => 0) (fun _ _ _ => 0) 0 1 2 +
      ymJetCovariantCurvature sl2Connection (fun _ _ => 0) (fun _ _ _ => 0) 1 2 0 +
      ymJetCovariantCurvature sl2Connection (fun _ _ => 0) (fun _ _ _ => 0) 2 0 1 = 0 :=
  ym_jet_bianchi sl2Connection (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => rfl)

-- ==== appended: R-POOL-1 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! PP-32.5 tests: non-vacuity with `g = exp`, `g⁻¹ = exp ∘ neg` on `ℝ`; known answers
`g ∂ g⁻¹ = −1` for `g = exp` and invariance under a constant `g = 2`. -/

namespace Coelestis.ParticlePhysics.Test

open Coelestis.ParticlePhysics

private lemma exp_neg_contDiff : ContDiff ℝ 2 (fun x : ℝ => Real.exp (-x)) :=
  Real.contDiff_exp.comp contDiff_neg

private lemma exp_inv (x : ℝ) : Real.exp x * Real.exp (-x) = 1 ∧ Real.exp (-x) * Real.exp x = 1 := by
  constructor <;> rw [← Real.exp_add] <;> simp

/-- Non-vacuity: the theorem applies to `g = exp` on `ℝ` and the field `A = id`. -/
example (x : ℝ) :
    ymFieldStrength (fun _ : Unit => (1 : ℝ))
        (ymGaugeTransform (fun _ : Unit => (1 : ℝ)) Real.exp (fun y => Real.exp (-y))
          (fun _ => id)) () () x =
      Real.exp x * ymFieldStrength (fun _ : Unit => (1 : ℝ)) (fun _ => id) () () x *
        Real.exp (-x) :=
  ym_fieldStrength_gauge_covariant _ _ _ _ Real.differentiable_exp exp_neg_contDiff exp_inv
    (fun _ => differentiable_id) () () x

/-- Known answer: for `g = exp` the inhomogeneous term `g ∂ g⁻¹` equals `−1`. -/
example (A : ℝ → ℝ) (x : ℝ) :
    ymGaugeTransform (fun _ : Unit => (1 : ℝ)) Real.exp (fun y => Real.exp (-y))
        (fun _ => A) () x = A x - 1 := by
  have hd : fderiv ℝ (fun y : ℝ => Real.exp (-y)) x 1 = -Real.exp (-x) := by
    have h : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * -1) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    rw [fderiv_apply_one_eq_deriv, h.deriv]
    ring
  simp only [ymGaugeTransform, hd]
  have h1 := (exp_inv x).1
  rw [mul_comm (Real.exp x) (A x), mul_assoc, h1, mul_neg, h1]
  ring

/-- Known answer: a constant transformation `g = 2`, `g⁻¹ = 1/2` leaves the field unchanged. -/
example (A : ℝ → ℝ) (x : ℝ) :
    ymGaugeTransform (fun _ : Unit => (1 : ℝ)) (fun _ => (2 : ℝ)) (fun _ => (1 / 2 : ℝ))
        (fun _ => A) () x = A x := by
  simp only [ymGaugeTransform, fderiv_const_apply, zero_apply, mul_zero, add_zero]
  ring

end Coelestis.ParticlePhysics.Test
