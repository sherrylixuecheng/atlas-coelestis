import CoelestisStatements.Elasticity.FrankReadArcEnergy

/-!
# EA-12 · Pinned Frank–Read arc fixtures

A nonsemicircular unit-chord arc at half the critical resolved stress is
stationary with positive second variation, while the major arc at the same
stress has negative second variation. The swept area of the unit-chord
semicircle is π/8.
-/

namespace Coelestis.Elasticity

open Real Set

example :
    frankReadArcX 1 (π / 6) (-(π / 6)) = -(1 / 2) ∧
    frankReadArcX 1 (π / 6) (π / 6) = 1 / 2 ∧
    deriv (frankReadArcEnergy 1 1 1 1) (π / 6) = 0 ∧
    0 < deriv (deriv (frankReadArcEnergy 1 1 1 1)) (π / 6) ∧
    deriv (deriv (frankReadArcEnergy 1 1 1 1)) (π - π / 6) < 0 := by
  have hθ : π / 6 ∈ Ioo 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have hg := frankRead_arc_geometry 1 (π / 6) (by norm_num) hθ
  have hCrit : criticalStress 1 1 1 = 2 := by norm_num [criticalStress]
  have hSub : (1 : ℝ) < criticalStress 1 1 1 := by rw [hCrit]; norm_num
  have h := frankRead_arc_subcritical_second_variations 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hSub
  have harc : arcsin (1 / criticalStress 1 1 1) = π / 6 := by
    rw [hCrit, ← sin_pi_div_six]
    exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  dsimp only at h
  rw [harc] at h
  exact ⟨hg.1, hg.2.2.1, (h.2.2.2.2.1 _ hθ).2 (Or.inl rfl),
    h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

example : frankReadSweptArea 1 (π / 2) = π / 8 := by
  have hθ : π / 2 ∈ Ioo 0 π := ⟨pi_div_two_pos, by linarith [pi_pos]⟩
  rw [(frankRead_arc_geometry 1 (π / 2) (by norm_num) hθ).2.2.2.2.2,
    frankReadArcRadius, sin_pi_div_two, cos_pi_div_two]
  ring

end Coelestis.Elasticity
