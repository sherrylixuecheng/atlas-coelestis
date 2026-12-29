import Coelestis.Electromagnetism.GroundedImageDirichletAssembly

/-! Nonzero point-charge check of the grounded plane Dirichlet solution (EL-18). -/

open Set Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)
local notation "source" => (EuclideanSpace.single 0 (1 : ℝ) : 𝔼)
local notation "target" => (EuclideanSpace.single 0 (2 : ℝ) : 𝔼)

/-- Every regular solution for charge 3 at height 1 has correction −1 at height 2. -/
example {w : 𝔼 → ℝ}
    (hw : GroundedCoulombCorrection {x : 𝔼 | 0 < x 0} (fun x ↦ 3 / dist x source) w) :
    w target = -1 := by
  have hy : 0 < source 0 := by norm_num
  have hx : target ∈ closure {x : 𝔼 | 0 < x 0} := subset_closure (by norm_num)
  rw [(grounded_plane_image_dirichlet 0 3 hy).2 w hw hx]
  simp only [Pi.sub_apply, groundedPlanePotential, PDE.Common.coordinateReflection_single_same]
  norm_num [dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single]

-- The correction class for a nonzero charge actually contains the image formula.
example :
    GroundedCoulombCorrection {x : 𝔼 | 0 < x 0} (fun x ↦ 3 / dist x source)
      (groundedPlanePotential 0 3 source - fun x ↦ 3 / dist x source) :=
  (grounded_plane_image_dirichlet 0 3 (y := source) (by norm_num)).1
