import EYMStress
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# GR-32 · Reduced magnetic Yang–Mills balance and profiles

Differentiate the reduced pressures at nonzero radius and coupling, then factor the
residual. Check the cap and neck profiles by substitution. Field strength and stress
are treated in SphericalYangMillsEnergyBounds. No action variation is derived.

Draft author: Claude Opus 5.6. Unbuilt. Extracted from the Zhilong handoff.
-/

set_option autoImplicit false

open Matrix

namespace Coelestis.GeneralRelativity

/-- Yang–Mills residual of the static magnetic ansatz. -/
noncomputable def yangMillsResidual (N N₁ r W W₁ W₂ : ℝ) : ℝ :=
  W₂ + N₁ / N * W₁ - W * (W ^ 2 - 1) / r ^ 2

/-- Radial balance of the reduced stress equals `2 W₁/(g² r²)` times the Yang–Mills residual. -/
theorem reduced_stress_balance {g N₀ N₁ r₁ W₂ x : ℝ} {W W₁ r : ℝ → ℝ}
    (hg : g ≠ 0) (hr : r x ≠ 0)
    (hW : HasDerivAt W (W₁ x) x) (hW₁ : HasDerivAt W₁ W₂ x) (hRadius : HasDerivAt r r₁ x) :
    ∃ p' : ℝ, HasDerivAt (fun s => CFT.EYM.pr g (W s) (W₁ s) (r s)) p' x ∧
      p' + N₁ / N₀ * (CFT.EYM.rho g (W x) (W₁ x) (r x) + CFT.EYM.pr g (W x) (W₁ x) (r x)) +
          2 * r₁ / r x * (CFT.EYM.pr g (W x) (W₁ x) (r x) - CFT.EYM.pT g (W x) (W₁ x) (r x)) =
        2 * W₁ x / (g ^ 2 * r x ^ 2) * yangMillsResidual N₀ N₁ (r x) (W x) (W₁ x) W₂ := by
  have hWSq : HasDerivAt (fun s => W s ^ 2) (2 * W x * W₁ x) x :=
    (hW.fun_pow 2).congr_deriv (by norm_num)
  have hRadiusSq : HasDerivAt (fun s => r s ^ 2) (2 * r x * r₁) x :=
    (hRadius.fun_pow 2).congr_deriv (by norm_num)
  have hCurvature : HasDerivAt (fun s => (1 - W s ^ 2) / r s ^ 2)
      ((-(2 * W x * W₁ x) * r x ^ 2 - (1 - W x ^ 2) * (2 * r x * r₁)) / (r x ^ 2) ^ 2) x :=
    (hWSq.const_sub 1).fun_div hRadiusSq (pow_ne_zero 2 hr)
  have hCurvatureSq : HasDerivAt (fun s => ((1 - W s ^ 2) / r s ^ 2) ^ 2)
      (2 * ((1 - W x ^ 2) / r x ^ 2) *
        ((-(2 * W x * W₁ x) * r x ^ 2 - (1 - W x ^ 2) * (2 * r x * r₁)) / (r x ^ 2) ^ 2)) x :=
    (hCurvature.fun_pow 2).congr_deriv (by norm_num)
  have hGradientSq : HasDerivAt (fun s => (W₁ s / r s) ^ 2)
      (2 * (W₁ x / r x) * ((W₂ * r x - W₁ x * r₁) / r x ^ 2)) x :=
    ((hW₁.fun_div hRadius hr).fun_pow 2).congr_deriv (by norm_num)
  have hPressure := ((((hCurvatureSq.fun_add (hGradientSq.const_mul 2)).const_mul (1 / 2)).fun_sub
    hCurvatureSq).const_mul (1 / g ^ 2))
  refine ⟨_, hPressure, ?_⟩
  unfold CFT.EYM.rho CFT.EYM.pr CFT.EYM.pT yangMillsResidual
  generalize N₁ / N₀ = ν
  field_simp
  ring

/-- The cap profile solves the Yang–Mills equation on the static round three-sphere. -/
theorem cap_solves_yangMills {L x : ℝ} (hL : L ≠ 0) (hx : Real.sin (x / L) ≠ 0) :
    HasDerivAt (fun s => Real.cos (s / L)) (-(Real.sin (x / L)) / L) x ∧
    HasDerivAt (fun s => -(Real.sin (s / L)) / L) (-(Real.cos (x / L)) / L ^ 2) x ∧
    yangMillsResidual 1 0 (L * Real.sin (x / L)) (Real.cos (x / L)) (-(Real.sin (x / L)) / L)
      (-(Real.cos (x / L)) / L ^ 2) = 0 := by
  have hInner : HasDerivAt (fun s : ℝ => s / L) (1 / L) x := (hasDerivAt_id' x).div_const L
  refine ⟨?_, ?_, ?_⟩
  · refine hInner.cos.congr_deriv ?_
    ring
  · refine (hInner.sin.fun_neg.div_const L).congr_deriv ?_
    ring
  · have hTrig : Real.cos (x / L) ^ 2 - 1 = -(Real.sin (x / L) ^ 2) := by
      linarith [Real.sin_sq_add_cos_sq (x / L)]
    unfold yangMillsResidual
    rw [hTrig]
    field_simp
    ring

/-- The neck profile `W = 0` solves the Yang–Mills equation for every lapse and radius. -/
theorem neck_solves_yangMills (N N₁ r : ℝ) : yangMillsResidual N N₁ r 0 0 0 = 0 := by
  simp [yangMillsResidual]

end Coelestis.GeneralRelativity
