import CoelestisStatements.GeneralRelativity.OppenheimerSnyderNullExpansionAssembly

/-!
# GR-26 · The dust boundary is initially untrapped

For maximum scale factor one and comoving radius one, the collapse time is positive.
The actual outgoing null expansion is positive at release and the actual inward
expansion is negative.
-/

set_option autoImplicit false

open Real Set Lightlike.Cosmology

namespace Coelestis.GeneralRelativity

example :
    0 < osBoundaryNullExpansion 1 1 0 1 ∧ osBoundaryNullExpansion 1 1 0 (-1) < 0 := by
  obtain ⟨τH, hH, _, hIn, hOut, _, _⟩ :=
    os_boundary_null_expansion_horizon_crossing (am := 1) (rc := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have hT : 0 < osCollapseTime 1 := hH.1.trans hH.2
  exact ⟨hOut 0 ⟨le_rfl, hH.1⟩, hIn 0 ⟨le_rfl, hT⟩⟩

/-- At a rotated Cartesian point with a tangential jet, the future outward covector
is null and annihilates the angular tangent. -/
example :
    let x : Fin 4 → ℝ := ![0, 0, 1, 0]
    let v : Fin 4 → ℝ := ![0, 1, 0, 0]
    let spatialScale := osScale 1 0 / (1 + (1 : ℝ) ^ 2 / 4)
    let normal (μ : Fin 4) := if μ = 0 then -1 else 1 * spatialScale * x μ / 1
    covectorNormSq (flrwMetric (osScale 1) 1) x normal = 0 ∧ covectorPairing normal v = 0 := by
  intro x v spatialScale normal
  let b : Fin 4 → ℝ := ![0, 0, -1, 0]
  have ht : x 0 ∈ osInterval 1 := by
    change -(π * 1 / 2) < (0 : ℝ) ∧ (0 : ℝ) < π * 1 / 2
    exact ⟨by linarith [pi_pos], by positivity⟩
  have hSphere : spatialNormSq x = (1 : ℝ) ^ 2 := by
    norm_num [x, spatialNormSq, Fin.sum_univ_three]
  have hNormal := os_round_sphere_null_second_form (am := 1) (rc := 1) (σ := 1)
    (by norm_num) (by norm_num) (by norm_num) x v b ht hSphere rfl rfl
    (by norm_num [x, v]) (by norm_num [x, v, b])
  exact ⟨hNormal.1, hNormal.2.1⟩

end Coelestis.GeneralRelativity
