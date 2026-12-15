module

public import AsteroidPairs.NewtonianRegularity

public section

/-!
# M001: Euclidean-to-Cartesian transfer for Newtonian gravity

The project uses Cartesian `Fin 3 → ℝ` coordinates (with a sup norm) for
its relative phase ODE, but physical separation is Euclidean. This module
proves that the stored `euclideanRadius` equals the true Euclidean norm,
that transporting the C¹ Newtonian physical field back to Cartesian
coordinates reproduces the actual model acceleration, and that the
resulting Cartesian field is locally Lipschitz away from collision.

The transfer needs no unproved norm equivalence or force envelope;
continuous linear equivalences of finite-dimensional Banach spaces
preserve C¹ regularity. This discharges the *spatial central-gravity*
part of R018's regularity task, not the time-dependent tidal/NG terms,
the complete Picard–Lindelöf assumptions, or data calibration.
-/

open scoped NNReal Topology

namespace AsteroidPairs

/-- The radius stored in the Cartesian model is exactly the Euclidean
norm of the corresponding physical three-vector, not the Cartesian
supremum norm. -/
theorem euclideanRadius_eq_physical_norm (q : Vec3) :
    euclideanRadius q = ‖toPhysicalVec3 q‖ := by
  rw [euclideanRadius_eq_coordinates, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, toPhysicalVec3_apply, Real.norm_eq_abs, sq_abs]

/-- The total Cartesian representation of the transported Newtonian
physical field. Its arbitrary value at q = 0 is not physically used. -/
noncomputable def RelativeModel.cartesianNewtonianField
    (p : RelativeModel) (q : Vec3) : Vec3 :=
  WithLp.ofLp <|
    physicalNewtonianAcceleration
      (p.gravitationalConstant * (p.firstMass + p.secondMass))
      (toPhysicalVec3 q)

/-- Cartesian central Newtonian force as the actual inverse-cube
formula, including Lean's totalized value at zero. The only physical
applications below use a certified strictly positive clearance. -/
theorem RelativeModel.cartesianNewtonianField_eq_formula
    (p : RelativeModel) (q : Vec3) :
    p.cartesianNewtonianField q =
      (-(p.gravitationalConstant * (p.firstMass + p.secondMass)) /
        euclideanRadius q ^ 3) • q := by
  rw [RelativeModel.cartesianNewtonianField,
    physicalNewtonianAcceleration_eq_smul,
    ← euclideanRadius_eq_physical_norm]
  rw [WithLp.ofLp_smul, ofLp_toPhysicalVec3]

/-- Passing the central Cartesian force into the physical L² space
recovers the exact physical inverse-cube field, not a surrogate. -/
theorem RelativeModel.toPhysicalVec3_cartesianNewtonianField
    (p : RelativeModel) (q : Vec3) :
    toPhysicalVec3 (p.cartesianNewtonianField q) =
      physicalNewtonianAcceleration
        (p.gravitationalConstant * (p.firstMass + p.secondMass))
        (toPhysicalVec3 q) := by
  rw [p.cartesianNewtonianField_eq_formula, toPhysicalVec3_smul,
    euclideanRadius_eq_physical_norm, physicalNewtonianAcceleration_eq_smul]

/-- The transported physical Newtonian field agrees exactly with the
central-acceleration term already used in the project's relative ODE,
for all admissible, noncolliding relative states. -/
theorem RelativeModel.centralAcceleration_eq_cartesianNewtonianField
    (p : RelativeModel) (s : RelativeState) :
    p.centralAcceleration s = p.cartesianNewtonianField s.separation := by
  rw [p.centralAcceleration_eq_formula s]
  rw [RelativeModel.cartesianNewtonianField, physicalNewtonianAcceleration_eq_smul]
  rw [← euclideanRadius_eq_physical_norm]
  rw [WithLp.ofLp_smul, ofLp_toPhysicalVec3]

/-- The project's actual Cartesian Newtonian field inherits local C¹
regularity from its Euclidean physical representation at every
noncolliding position. The product of physical parameters is fixed. -/
theorem RelativeModel.cartesianNewtonianField_contDiffAt
    (p : RelativeModel) (q : Vec3) (hq : q ≠ 0) :
    ContDiffAt ℝ 1 p.cartesianNewtonianField q := by
  let e : Vec3 ≃L[ℝ] PhysicalVec3 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hn : e q ≠ 0 := by
    intro hzero
    apply hq
    apply e.injective
    simpa only [map_zero] using hzero
  have hphys : ContDiffAt ℝ 1
      (physicalNewtonianAcceleration
        (p.gravitationalConstant * (p.firstMass + p.secondMass))) (e q) :=
    physicalNewtonianAcceleration_contDiffAt
      (p.gravitationalConstant * (p.firstMass + p.secondMass)) (e q) hn
  have hcomp : ContDiffAt ℝ 1
      (fun x : Vec3 =>
        e.symm (physicalNewtonianAcceleration
          (p.gravitationalConstant * (p.firstMass + p.secondMass)) (e x))) q :=
    (e.symm.contDiff.contDiffAt).comp q
      (hphys.comp q e.contDiff.contDiffAt)
  have hfield : p.cartesianNewtonianField =
      (fun x : Vec3 =>
        e.symm (physicalNewtonianAcceleration
          (p.gravitationalConstant * (p.firstMass + p.secondMass)) (e x))) := by
    funext x
    rw [RelativeModel.cartesianNewtonianField,
      toPhysicalVec3_eq_continuousLinearEquiv]
    rfl
  rw [hfield]
  exact hcomp

/-- R020: local Lipschitz regularity of the *Cartesian* central
acceleration field used in R018. In contrast to R019, this proves
regularity in the actual phase-space coordinate norm and proves
extensional equality with R006's `centralAcceleration` through the
preceding theorem. No tidal/NG or full PL conditions are inferred. -/
theorem RelativeModel.cartesianNewtonianField_exists_lipschitzOnWith
    (p : RelativeModel) (q : Vec3) (hq : q ≠ 0) :
    ∃ (K : ℝ≥0) (s : Set Vec3), s ∈ 𝓝 q ∧
      LipschitzOnWith K p.cartesianNewtonianField s := by
  exact (p.cartesianNewtonianField_contDiffAt q hq).exists_lipschitzOnWith

end AsteroidPairs
