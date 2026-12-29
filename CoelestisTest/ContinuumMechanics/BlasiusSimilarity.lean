import Coelestis.ContinuumMechanics.BlasiusSimilarity

/-!
# FL-23 tests

The profile `f(η)=η` produces uniform streamwise velocity and zero transverse
velocity. At a point with `x=U=ν=1`, the local scale assumptions are realized
by the tangent line to the square-root thickness profile.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics.Test

private noncomputable def testScale (x : ℝ) : ℝ := (x + 1) / 2

example (y : ℝ) :
    blasiusSimilarityU 1 testScale (fun _ => 1) 1 y = 1 ∧
      blasiusSimilarityV 1 testScale id (fun _ => 1) 1 y = 0 := by
  simp [blasiusSimilarityU, blasiusSimilarityV]

example :
    deriv (fun a => blasiusSimilarityU 1 testScale (fun _ => 1) a 1) 1 +
      deriv (blasiusSimilarityV 1 testScale id (fun _ => 1) 1) 1 = 0 := by
  have hscale : HasDerivAt testScale (testScale 1 / (2 * 1)) 1 := by
    unfold testScale
    have hcoeff : ((1 : ℝ) + 1) / 2 / (2 * 1) = 1 / 2 := by norm_num
    rw [hcoeff]
    exact ((hasDerivAt_id (1 : ℝ)).add_const 1).div_const 2
  have h := blasius_similarity_reduction 1 1 1 1 testScale id
    (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [testScale])
    (by norm_num [testScale]) hscale
    hasDerivAt_id (fun η => hasDerivAt_const η 1) (fun η => hasDerivAt_const η 0)
  exact h.1

end Coelestis.ContinuumMechanics.Test

namespace BlTest
open Coelestis.ContinuumMechanics

/-- Tangent line of δ(x) = √(νx/U) at x = 6 for U = 2, ν = 3: δ(6) = 3, δ'(6) = 1/4. -/
private noncomputable def scale₆ (a : ℝ) : ℝ := 3 + (a - 6) / 4

private theorem scale₆_deriv : HasDerivAt scale₆ (scale₆ 6 / (2 * 6)) 6 := by
  have h : scale₆ 6 / (2 * 6) = 1 / 4 := by norm_num [scale₆]
  rw [h]
  show HasDerivAt (fun a : ℝ => 3 + (a - 6) / 4) (1 / 4) 6
  simpa using (((hasDerivAt_id (6 : ℝ)).sub_const 6).div_const 4).const_add 3

-- The quadratic profile f = η² satisfies continuity but not the momentum equation: the
-- theorem gives continuity, and it turns the momentum equation at x = 6, y = 3 (η = 1) into
-- the Blasius ODE there, which f = η² violates.
example : deriv (fun a => blasiusSimilarityU 2 scale₆ (fun η => 2 * η) a 3) 6 +
      deriv (blasiusSimilarityV 2 scale₆ (fun η => η ^ 2) (fun η => 2 * η) 6) 3 = 0 ∧
    ¬ (blasiusSimilarityU 2 scale₆ (fun η => 2 * η) 6 3 *
      deriv (fun a => blasiusSimilarityU 2 scale₆ (fun η => 2 * η) a 3) 6 +
    blasiusSimilarityV 2 scale₆ (fun η => η ^ 2) (fun η => 2 * η) 6 3 *
      deriv (blasiusSimilarityU 2 scale₆ (fun η => 2 * η) 6) 3 =
    3 * deriv (deriv (blasiusSimilarityU 2 scale₆ (fun η => 2 * η) 6)) 3) := by
  have h := blasius_similarity_reduction 2 3 6 3 scale₆ (fun η => η ^ 2) (fun η => 2 * η)
    (fun _ => 2) (fun _ => 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num [scale₆])
    (by norm_num [scale₆]) scale₆_deriv
    (fun η => by simpa using hasDerivAt_pow 2 η)
    (fun η => by simpa using (hasDerivAt_id η).const_mul 2)
    (fun η => hasDerivAt_const η 2)
  refine ⟨h.1, fun hm => ?_⟩
  have hOde := h.2.mp hm
  norm_num [scale₆] at hOde


-- ==== appended: R-AM06-FL23-EA18 (Claude Opus 5.5 medium, 2026-12-25) ====


-- ==== appended: R-AM06-FL23-EA18 (Claude Opus 5.5 medium, 2026-12-25) ====

namespace BlTest2
open Coelestis.ContinuumMechanics Filter Topology

/-- Known answer: `δ(x) = √(ν x / U)` at `U = 2`, `ν = 8`, `x = 1` is `2`. -/
example : blasiusThickness 2 8 1 = 2 := by
  rw [blasiusThickness, show (8 : ℝ) * 1 / 2 = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The uniform-flow profile `f = η` violates the no-slip condition `f'(0) = 0`. -/
example : ¬ IsHalfBlasiusProfile id (fun _ => 1) (fun _ => 0) := fun h => by
  simpa using h.z1

/-- The no-flow profile `f = 0` violates the far-field condition `f' → 1`. -/
example : ¬ IsHalfBlasiusProfile (fun _ => 0) (fun _ => 0) (fun _ => 0) := fun h => by
  have := tendsto_nhds_unique h.lim tendsto_const_nhds
  norm_num at this

/-- Non-vacuity: the flow theorem at `U = ν = 1` supplies a profile of the half-line problem. -/
example : ∃ f f₁ f₂ : ℝ → ℝ, IsHalfBlasiusProfile f f₁ f₂ ∧ f₁ 0 = 0 := by
  obtain ⟨f, f₁, f₂, hP, -⟩ := blasius_flat_plate_flow 1 1 one_pos one_pos
  exact ⟨f, f₁, f₂, hP, hP.z1⟩

/-- Uniqueness fixes the wall shear `f''(0)`. -/
example {f f₁ f₂ p p₁ p₂ : ℝ → ℝ} (hf : IsHalfBlasiusProfile f f₁ f₂)
    (hp : IsHalfBlasiusProfile p p₁ p₂) : f₂ 0 = p₂ 0 :=
  (hf.unique hp 0 le_rfl).2.2

end BlTest2

end BlTest
