module

public import AsteroidPairs.EuclideanGeometry
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Calculus

public section

/-!
# M001: Newtonian gravity is locally Lipschitz away from collision

The radial Newtonian acceleration in physical (Euclidean-normed) three-space
is smooth of class C¹ at every nonzero separation. In particular, for any
noncolliding position there is a neighborhood and a finite spatial
Lipschitz constant for the force.

The acceleration is defined at zero by Lean's total division convention,
but no regularity at zero is claimed or used. This module isolates the
central-gravity part from the still-open regularity obligations on tidal
and non-gravitational perturbations.

R020 now identifies this Euclidean vector field with the model's
Cartesian `RelativeModel.centralAcceleration` and transfers the C¹/local
Lipschitz conclusion. Verifying the complete time-dependent phase-space
field of R018 still requires regularity conditions on tidal and
non-gravitational force families.
-/

open scoped NNReal Topology

namespace AsteroidPairs

/-- Newtonian acceleration at physical relative displacement `q`, with
effective gravitational parameter `μ = G(m₁+m₂)`. Meaningful only on
the nonsingular domain `q ≠ 0`. -/
noncomputable def physicalNewtonianAcceleration
    (μ : ℝ) (q : PhysicalVec3) : PhysicalVec3 :=
  (-(μ) / ‖q‖ ^ 3) • q

/-- Public scalar-multiple form of physical Newtonian acceleration for
linking Euclidean regularity to the original Cartesian dynamics. -/
theorem physicalNewtonianAcceleration_eq_smul (μ : ℝ) (q : PhysicalVec3) :
    physicalNewtonianAcceleration μ q = (-(μ) / ‖q‖ ^ 3) • q := by
  rfl

/-- The physical Newtonian central field is continuously differentiable
at every nonzero separation. In contrast, no smoothness at the
collision point is asserted. -/
theorem physicalNewtonianAcceleration_contDiffAt
    (μ : ℝ) (q : PhysicalVec3) (hq : q ≠ 0) :
    ContDiffAt ℝ 1 (physicalNewtonianAcceleration μ) q := by
  have hnorm : ContDiffAt ℝ 1 (fun x : PhysicalVec3 => ‖x‖) q :=
    contDiffAt_norm ℝ hq
  have hpow : ContDiffAt ℝ 1
      (fun x : PhysicalVec3 => ‖x‖ ^ 3) q := hnorm.pow 3
  have hnonzero : ‖q‖ ^ 3 ≠ 0 := by
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hq)
  have hscalar : ContDiffAt ℝ 1
      (fun x : PhysicalVec3 => (-(μ)) / (‖x‖ ^ 3)) q :=
    contDiffAt_const.div hpow hnonzero
  have hid : ContDiffAt ℝ 1 (fun x : PhysicalVec3 => x) q :=
    contDiffAt_id
  change ContDiffAt ℝ 1
    (fun x : PhysicalVec3 => (-(μ) / ‖x‖ ^ 3) • x) q
  exact hscalar.fun_smul hid

/-- R019: an actual *local spatial Lipschitz bound* exists for
Newtonian central acceleration around every noncolliding position,
with no global Lipschitz claim across the singular collision point.
The local constant is existential, not yet a numerical astronomical
bound and not an all-forces Picard–Lindelöf certificate. -/
theorem physicalNewtonianAcceleration_exists_lipschitzOnWith
    (μ : ℝ) (q : PhysicalVec3) (hq : q ≠ 0) :
    ∃ (K : ℝ≥0) (s : Set PhysicalVec3), s ∈ 𝓝 q ∧
      LipschitzOnWith K (physicalNewtonianAcceleration μ) s := by
  exact (physicalNewtonianAcceleration_contDiffAt μ q hq).exists_lipschitzOnWith

end AsteroidPairs
