import Coelestis.Elasticity.OrowanTaylor

/-!
# Tests for the Orowan equation and Taylor hardening

1. **Known answer (Orowan)**: a block of height `2`, width `4`, two dislocations with `b = 1` that
   glided `1` and `3`: `γ = (1/4 + 3/4)/2 = 1/2 = ρ b x̄` with `ρ = 1/4`, `x̄ = 2`.
2. **Hypotheses hold together (rate form)**: dislocation `0` moves at unit speed, dislocation `1`
   is immobile; `γ̇ = ρ_m b v̄_m = (1/8) · 1 · 1`.
3. **Known answer (forest geometry)**: `ρ = 4` gives spacing `1/2`, and conversely.
4. **Known answer (Taylor)**: `μ = 40 GPa`, `b = 0.25 nm`, `ρ = 10¹⁴ m⁻² = 10⁻⁴ nm⁻²`, `α = 1`:
   `τ = 0.1 GPa = 100 MPa`; quadrupling `ρ` doubles `τ`.
5. **Hypotheses hold together (Taylor criterion)**: `β = 1/2`, `μ = b = ρ = 1`: the threshold is
   `1`; at `τ = 2` the forest is passed, at `τ = 1/2` a bowed equilibrium exists.
6. **Known answer (bypass)**: `μ = 40 GPa`, `b = 0.25 nm`, `L = 100 nm`: `τ = 0.1 GPa`.
-/

namespace Coelestis.Elasticity.Test

open Coelestis.Elasticity

private theorem plasticShear_example : plasticShear 1 2 4 ![(1 : ℝ), 3] = 1 / 2 := by
  norm_num [plasticShear, surfaceOffset, Fin.sum_univ_two]

private theorem orowan_example :
    lineDensity 2 2 4 * 1 * meanGlide ![(1 : ℝ), 3] = 1 / 2 := by
  norm_num [lineDensity, meanGlide, Fin.sum_univ_two]

example : plasticShear 1 2 4 ![(1 : ℝ), 3] = lineDensity 2 2 4 * 1 * meanGlide ![(1 : ℝ), 3] :=
  orowan_shear _ (by norm_num) (by norm_num) (by norm_num)

private theorem full_traverse_example : plasticShear 1 2 4 (fun _ : Fin 3 => (4 : ℝ)) = 3 / 2 := by
  rw [plasticShear_full_traverse (by norm_num)]; norm_num

/-- Dislocation `0` glides at unit speed, dislocation `1` is held at `x = 3`. -/
private theorem mobile_rate_example (t : ℝ) :
    HasDerivAt (fun s => plasticShear 1 2 4 (fun i => (![fun s => s, fun _ => 3] : Fin 2 → ℝ → ℝ) i s))
      (1 / 8) t := by
  have h := hasDerivAt_plasticShear_mobile (b := 1) (h := 2) (W := 4)
    (![fun s => s, fun _ => 3] : Fin 2 → ℝ → ℝ) ![fun _ => 1, fun _ => 0] t {0}
    ⟨0, by simp⟩ (by norm_num) (by norm_num)
    (fun i => by
      fin_cases i
      · exact hasDerivAt_id t
      · exact hasDerivAt_const t 3)
    (fun i hi => by
      fin_cases i
      · simp at hi
      · rfl)
  convert h using 1
  norm_num [lineDensity]

private theorem forestSpacing_four : forestSpacing 4 = 1 / 2 := by
  have : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [forestSpacing, this]

private theorem squareArrayDensity_half : squareArrayDensity (1 / 2) = 4 := by
  norm_num [squareArrayDensity]

example : (1 / 2 : ℝ) = forestSpacing 4 :=
  (squareArrayDensity_eq_iff (by norm_num) (by norm_num)).1 squareArrayDensity_half

private theorem sqrt_ten_thousandth : Real.sqrt (1 / 10000) = 1 / 100 := by
  rw [show (1 / 10000 : ℝ) = (1 / 100) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

/-- `α = 1`, `μ = 40 GPa`, `b = 0.25 nm`, `ρ = 10⁻⁴ nm⁻²`: `τ = 0.1 GPa`. -/
private theorem taylorStress_copper_like : taylorStress 1 40 (1 / 4) (1 / 10000) = 1 / 10 := by
  rw [taylorStress, sqrt_ten_thousandth]; norm_num

private theorem taylorStress_unit : taylorStress (2 * (1 / 2)) 1 1 1 = 1 := by
  norm_num [taylorStress]

example : taylorStress (2 * (1 / 2)) 1 1 4 = 2 := by
  rw [show (4 : ℝ) = 4 * 1 by norm_num, taylorStress_four_mul, taylorStress_unit]
  norm_num

/-- Above the Taylor stress the forest is passed. -/
example : ¬ ∃ (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)),
    IsEquilibriumArc (1 / 2 * 1 * 1 ^ 2) 2 1 (forestSpacing 1) R c :=
  (taylor_hardening_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by rw [taylorStress_unit]; norm_num)

/-- Below the Taylor stress a bowed equilibrium exists. -/
example : ∃ (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)),
    IsEquilibriumArc (1 / 2 * 1 * 1 ^ 2) (1 / 2) 1 (forestSpacing 1) R c := by
  have h := (taylor_hardening_iff (β := 1 / 2) (μ := 1) (b := 1) (ρ := 1) (τ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  rw [taylorStress_unit] at h
  by_contra hne
  have := h.1 hne
  norm_num at this

private theorem orowanBypassStress_example : orowanBypassStress 40 (1 / 4) 100 = 1 / 10 := by
  norm_num [orowanBypassStress]

example : ¬ ∃ (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)),
    IsEquilibriumArc (lineTensionEstimate 40 (1 / 4)) (1 / 5) (1 / 4) 100 R c :=
  (orowan_bypass_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by rw [orowanBypassStress_example]; norm_num)

end Coelestis.Elasticity.Test
