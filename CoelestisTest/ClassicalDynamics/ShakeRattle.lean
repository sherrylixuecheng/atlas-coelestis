import Coelestis.ClassicalDynamics.ShakeRattle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# MD-16 tests

A full-rank scalar constraint fixes the position at zero, with the supplied force cancelled by
the normal impulses. A planar constraint also admits nonzero tangent motion; two adjacent steps
check the SHAKE position recursion and endpoint constraints. A separate free-particle example
checks the two-form identity with canonical pairing of value one.
-/

namespace Coelestis.ClassicalDynamics

private theorem pinnedStep :
    RattleStep (fun q : ℝ => fun _ : Unit => q) (fun _ _ => (1 : ℝ))
      LinearMap.id (fun _ => 2) 1 0 0 0 0 0 (fun _ => -1) (fun _ => -1) := by
  constructor <;>
    norm_num [rattleConsistent, rattleImpulse, Pi.zero_def, Real.inner_apply] <;> rfl

private noncomputable def planeNormalVector : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

private noncomputable def planeTangent : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 1 1

private def planeConstraint (q : EuclideanSpace ℝ (Fin 2)) : Unit → ℝ := fun _ => q 0

private noncomputable def planeNormal (_q : EuclideanSpace ℝ (Fin 2)) (_ : Unit) :
    EuclideanSpace ℝ (Fin 2) := planeNormalVector

private noncomputable def planeForce (_q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := 2 • planeTangent

private theorem planeStep₀ :
    RattleStep planeConstraint planeNormal LinearMap.id planeForce 1
      0 planeTangent 0 0 (-planeTangent) (fun _ => 0) (fun _ => 0) := by
  constructor
  · constructor
    · rfl
    · intro i
      fin_cases i
      simp [planeNormal, planeNormalVector, planeTangent, PiLp.inner_apply]
  · ext i
    fin_cases i <;> simp [planeForce, planeTangent, rattleImpulse]
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp [planeForce, planeTangent, rattleImpulse]
  · constructor
    · rfl
    · intro i
      fin_cases i
      simp [planeNormal, planeNormalVector, planeTangent, PiLp.inner_apply]

private theorem planeStep₁ :
    RattleStep planeConstraint planeNormal LinearMap.id planeForce 1
      0 (-planeTangent) (-planeTangent - planeTangent) (-planeTangent - planeTangent)
      (-3 • planeTangent)
      (fun _ => 0) (fun _ => 0) := by
  constructor
  · constructor
    · rfl
    · intro i
      fin_cases i
      simp [planeNormal, planeNormalVector, planeTangent, PiLp.inner_apply]
  · ext i
    fin_cases i <;> simp [planeForce, planeTangent, rattleImpulse]
  · ext i
    fin_cases i <;> simp [planeTangent]
  · ext i
    fin_cases i
    · simp [planeForce, planeTangent, rattleImpulse]
    · norm_num [planeForce, planeTangent, rattleImpulse]
  · constructor
    · funext j
      cases j
      simp [planeConstraint, planeTangent]
    · intro i
      fin_cases i
      simp [planeNormal, planeNormalVector, planeTangent, PiLp.inner_apply]

example :
    (-planeTangent - planeTangent) - (0 : EuclideanSpace ℝ (Fin 2)) -
      ((0 : EuclideanSpace ℝ (Fin 2)) - 0) = -(2 • planeTangent) ∧
      planeConstraint (-planeTangent - planeTangent) = 0 := by
  simpa [rattleImpulse, planeConstraint, planeForce, planeNormal] using
    (rattle_positions_shake planeStep₀ planeStep₁)

example :
    RattleStep (fun q : ℝ => fun _ : Unit => q) (fun _ _ => (1 : ℝ))
      LinearMap.id (fun _ => 2) 1 0 0 0 0 0 (fun _ => -1) (fun _ => -1) := by
  simpa using rattle_reverse pinnedStep

example : rattleImpulse (fun _ : Unit => (3 : ℝ)) (fun _ => -2) = -6 := by
  norm_num [rattleImpulse]

private theorem freeVariation (q p : ℝ) :
    RattleVariation (fun _ : Unit => (0 : ℝ)) (fun _ => 0) 0 0 LinearMap.id
      1 q p p (q + p) p (fun _ => 0) (fun _ => 0) := by
  constructor <;> simp [rattleImpulse]

example : rattleCanonical ((1 : ℝ), 0) (1, 1) = 1 := by
  calc
    rattleCanonical ((1 : ℝ), 0) (1, 1) = rattleCanonical ((1 : ℝ), 0) (0, 1) := by
      simpa using rattle_linearized_symplectic
        (fun x y : ℝ => by simp [mul_comm])
        (fun x y : ℝ => by simp) (fun x y : ℝ => by simp)
        (freeVariation 1 0) (freeVariation 0 1)
    _ = 1 := by norm_num [rattleCanonical, Real.inner_apply]

end Coelestis.ClassicalDynamics
