import CoelestisStatements.Microstructure.AllenCahn
import Mathlib

/-!
# MK-14 · Allen–Cahn residual of an interface-profile composition

Use the diffusive time scaling u_t = Δu - ε⁻²(u³-u). Given the time
derivative and spatial Hessian trace of the signed-distance coordinate in
chain-rule form, the exact residual of the Allen–Cahn standing wave composed
with this coordinate reduces to a single factor times d_t - Δd when
|∇d|² = 1. The jets in the statement are chain-rule inputs.
Regularity of the distance function, the comparison principle and
sharp-interface convergence of actual solutions remain unproved.
Local proof author: GPT-6.2 Sol medium.
-/
set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Exact residual identity in signed-distance coordinates before imposing the eikonal equation. -/
theorem allenCahn_distance_residual {ε s dt lap gradSq : ℝ} (hε : 0 < ε) :
    deriv (allenCahnWave ε) s * dt -
      (deriv (deriv (allenCahnWave ε)) s * gradSq + deriv (allenCahnWave ε) s * lap) +
      (allenCahnWave ε s ^ 3 - allenCahnWave ε s) / ε ^ 2 =
    deriv (allenCahnWave ε) s * (dt - lap) +
      deriv (deriv (allenCahnWave ε)) s * (1 - gradSq) := by
  rw [← allenCahnWave_ode hε s]
  field_simp [hε.ne']
  ring

/-- The standing-wave slope is positive for every finite distance and positive thickness. -/
theorem allenCahnWave_deriv_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 < deriv (allenCahnWave ε) s := by
  let width := Real.sqrt 2 * ε
  have hw : 0 < width := by dsimp [width]; positivity
  have h := (Stoodfast.Fields.Mechanics.hasDerivAt_tanh' (s / width)).comp s
    ((hasDerivAt_id s).div_const width)
  change HasDerivAt (fun x : ℝ => Real.tanh (x / width))
    (1 / Real.cosh (s / width) ^ 2 * (1 / width)) s at h
  change 0 < deriv (fun x : ℝ => Real.tanh (x / width)) s
  rw [h.deriv]
  exact mul_pos (div_pos one_pos (sq_pos_of_pos (Real.cosh_pos _))) (div_pos one_pos hw)

/-- At a smooth signed-distance point, the positive profile slope reduces zero residual to d_t = Δd. -/
theorem allenCahn_distance_zero_residual_iff {ε s dt lap : ℝ} (hε : 0 < ε) :
    deriv (allenCahnWave ε) s * dt -
      (deriv (deriv (allenCahnWave ε)) s * 1 + deriv (allenCahnWave ε) s * lap) +
      (allenCahnWave ε s ^ 3 - allenCahnWave ε s) / ε ^ 2 = 0 ↔ dt = lap := by
  rw [allenCahn_distance_residual hε, sub_self, mul_zero, add_zero, mul_eq_zero]
  simp [(allenCahnWave_deriv_pos hε s).ne', sub_eq_zero]

/-- Under the eikonal constraint, vanishing of the chain-rule residual is
equivalent to equality of the distance time derivative and Laplacian. -/
theorem allenCahn_distance_residual_eikonal_iff
    {ε s dt lap gradSq : ℝ} (hε : 0 < ε) (hGrad : gradSq = 1) :
    deriv (allenCahnWave ε) s * dt -
      (deriv (deriv (allenCahnWave ε)) s * gradSq +
        deriv (allenCahnWave ε) s * lap) +
      (allenCahnWave ε s ^ 3 - allenCahnWave ε s) / ε ^ 2 = 0 ↔ dt = lap := by
  rw [allenCahn_distance_residual hε, hGrad]
  simp [(allenCahnWave_deriv_pos hε s).ne', sub_eq_zero]

end Coelestis.Microstructure
