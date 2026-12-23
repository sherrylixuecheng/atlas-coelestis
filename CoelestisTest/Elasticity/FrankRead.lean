import Coelestis.Elasticity.FrankRead

/-!
# Tests for EA-12 · Frank–Read source

1. **The hypotheses can hold together**: `T = 1`, `b = 1`, `L = 2` give `τ_c = 1`; at `τ = 1/2`
   the arc of radius `2` about `arcCentre 2 2` is an equilibrium, and at `τ = 2` none exists.
2. **Known answer**: chord geometry for `L = 6`, `R = 5` (the 3–4–5 triangle): centre `(0, 4)` and
   bow height `h = 1`.
3. **Known answer**: with `T = μ b²/2`, `μ = 40 GPa`, `b = 0.25 nm`, `L = 1 μm`
   (in GPa and nm, `L = 1000`), `τ_c = μ b / L = 0.01 GPa = 10 MPa`.
4. **Known answer**: at the critical stress the radius is `L/2` and the bow height is `L/2`.
-/

namespace Coelestis.Elasticity.Test

open Coelestis.Elasticity

private theorem criticalStress_unit : criticalStress 1 1 2 = 1 := by norm_num [criticalStress]

/-- Below `τ_c`: the arc of radius `T/(τ b) = 2` through pins `2` apart is in equilibrium. -/
private theorem equilibrium_witness : IsEquilibriumArc 1 (1 / 2) 1 2 2 (arcCentre 2 2) :=
  ⟨by norm_num, dist_arcCentre_leftPin (by norm_num) (by norm_num),
    dist_arcCentre_rightPin (by norm_num) (by norm_num), by norm_num⟩

/-- Above `τ_c`: no bowed equilibrium, the source operates. -/
private theorem operates_witness :
    ¬ ∃ (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)), IsEquilibriumArc 1 2 1 2 R c :=
  (frankRead_operates_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by rw [criticalStress_unit]; norm_num)

private theorem arcCentre_345 : arcCentre 5 6 = !₂[0, 4] := by
  have h : Real.sqrt ((5 : ℝ) ^ 2 - (6 / 2) ^ 2) = 4 := by
    rw [show (5 : ℝ) ^ 2 - (6 / 2) ^ 2 = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [arcCentre, h]

private theorem sagitta_345 : sagitta 5 6 = 1 := by
  have h : Real.sqrt ((5 : ℝ) ^ 2 - (6 / 2) ^ 2) = 4 := by
    rw [show (5 : ℝ) ^ 2 - (6 / 2) ^ 2 = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [sagitta, h]; norm_num

/-- `μ = 40 GPa`, `b = 0.25 nm`, `L = 1000 nm` gives `τ_c = 0.01 GPa`. -/
private theorem criticalStress_typical :
    criticalStress (lineTensionEstimate 40 (1 / 4)) (1 / 4) 1000 = 1 / 100 := by
  rw [criticalStress_lineTensionEstimate 40 (by norm_num) (by norm_num)]; norm_num

private theorem semicircle_at_critical :
    sagitta (bowRadius 1 (criticalStress 1 1 2) 1) 2 = 1 := by
  rw [bowRadius_criticalStress (by norm_num) (by norm_num) (by norm_num)]
  simpa using sagitta_semicircle (2 : ℝ)

end Coelestis.Elasticity.Test
