import Coelestis.GeneralRelativity.SphericalYangMillsEnergyBounds

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

example : CFT.EYM.pr 1 0 0 1 = -1 / 2 := by norm_num [CFT.EYM.pr]

example : |CFT.EYM.pr 1 0 0 1| ≤ CFT.EYM.rho 1 0 0 1 :=
  (spherical_yang_mills_principal_pressure_bounds 1 0 0 1 one_ne_zero one_ne_zero).2.1


/-- Known answers at `g = 1`, `W = 3`, `W₁ = 2`, `r = 2`: magnetic term `(1 − 9)/4 = −2`,
electric-type term `W₁/r = 1`, so `ρ = 3`, `p_r = −1`, `p_T = 2` (trace `−ρ + p_r + 2p_T = 0`). -/
example : CFT.EYM.rho 1 3 2 2 = 3 ∧ CFT.EYM.pr 1 3 2 2 = -1 ∧ CFT.EYM.pT 1 3 2 2 = 2 := by
  norm_num [CFT.EYM.rho, CFT.EYM.pr, CFT.EYM.pT]

/-- The bounds at the same non-trivial point: `|p_r| = 1 ≤ 3`, `|p_T| = 2 ≤ 3`, and since
`W₁ ≠ 0` the radial pressure is not `−ρ`. -/
example : |CFT.EYM.pr 1 3 2 2| ≤ CFT.EYM.rho 1 3 2 2 ∧ |CFT.EYM.pT 1 3 2 2| ≤ CFT.EYM.rho 1 3 2 2 ∧
    CFT.EYM.pr 1 3 2 2 ≠ -CFT.EYM.rho 1 3 2 2 := by
  have h := spherical_yang_mills_principal_pressure_bounds 1 3 2 2 one_ne_zero two_ne_zero
  refine ⟨h.2.1, h.2.2.1, fun hEq => ?_⟩
  have := h.2.2.2.1 hEq
  norm_num at this

-- ==== appended: R-GR03-GR32 (Claude Opus 5.5 medium, 2026-12-25) ====

section ReducedStress

open Real

/-! Test point: profile `W(r) = r` (so `W′ = 1`), `r = 2`, `θ = π/2`, flat frame `α = β = 1`,
coupling `g = 1`. Then `W₁ = 1`, the magnetic term is `(1 − 4)/4 = −3/4`, and
`ρ = 17/32`, `p_r = −1/32`, `p_T = 9/32`. -/

/-- Known answer for the derived field strength: `F_θφ = −(1 − W²) sin θ τ₃ = 3 τ₃`. -/
example : yangMillsFieldStrength (sphericalMagneticPotential id) ![0, 2, π / 2, 0] 2 3 =
    ![0, 0, 3] := by
  rw [sphericalMagnetic_fieldStrength id 1 _ (hasDerivAt_id _)]
  funext i
  fin_cases i <;> norm_num

/-- Non-vacuity and known answers for the derived stress at the test point (all hypotheses hold;
`ρ = 17/32`, `p_r = −1/32`, `p_T = 9/32`, Lagrangian `−17/32`). -/
example :
    let F := orthonormalComponents ![√1, √1, (![0, 2, π / 2, 0] : Fin 4 → ℝ) 1,
      (![0, 2, π / 2, 0] : Fin 4 → ℝ) 1 * Real.sin ((![0, 2, π / 2, 0] : Fin 4 → ℝ) 2)]
      (yangMillsFieldStrength (sphericalMagneticPotential id) ![0, 2, π / 2, 0])
    yangMillsStress 1 F 0 0 = 17 / 32 ∧ yangMillsStress 1 F 1 1 = -1 / 32 ∧
    yangMillsStress 1 F 2 2 = 9 / 32 ∧ yangMillsStress 1 F 3 3 = 9 / 32 ∧
    yangMillsStress 1 F 1 2 = 0 ∧ yangMillsLagrangian 1 F = -17 / 32 := by
  have h := sphericalMagnetic_yangMills_stress 1 1 1 id 1 ![0, 2, π / 2, 0]
    (hasDerivAt_id _) one_pos (by simp) (by simp)
  obtain ⟨h0, h1, h2, h3, hoff, hL⟩ := h
  refine ⟨?_, ?_, ?_, ?_, hoff 1 2 (by decide), ?_⟩
  · rw [h0]; norm_num [CFT.EYM.rho]
  · rw [h1]; norm_num [CFT.EYM.pr]
  · rw [h2]; norm_num [CFT.EYM.pT]
  · rw [h3]; norm_num [CFT.EYM.pT]
  · rw [hL]; norm_num [CFT.EYM.rho]

end ReducedStress

end Coelestis.GeneralRelativity
