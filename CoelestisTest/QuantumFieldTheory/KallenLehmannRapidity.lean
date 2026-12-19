import Coelestis.QuantumFieldTheory.KallenLehmannRapidity

/-! # QF-20 · Unit mass and the nonzero invariant rapidity measure -/

set_option autoImplicit false
open MeasureTheory Set Coelestis.QuantumFieldTheory

private noncomputable def unitShell : Measure (ℝ × ℝ) :=
  ((Measure.dirac (0 : ℝ)).prod volume).map klLogLightCone

private theorem klLogLightCone_measurable : Measurable klLogLightCone := by
  unfold klLogLightCone
  fun_prop

private theorem unitShell_chart :
    unitShell.map klLogMassRapidity = (Measure.dirac (0 : ℝ)).prod volume := by
  have hm : Measurable klLogMassRapidity := by unfold klLogMassRapidity; fun_prop
  unfold unitShell
  rw [Measure.map_map hm klLogLightCone_measurable]
  have hid : klLogMassRapidity ∘ klLogLightCone = id := by
    funext z
    apply Prod.ext <;> dsimp [klLogMassRapidity, klLogLightCone] <;> ring
  rw [hid, Measure.map_id]

private theorem unitShell_boost (t : ℝ) : unitShell.map (klLogBoost t) = unitShell := by
  have ht : Measurable (klLogBoost t) := by unfold klLogBoost; fun_prop
  unfold unitShell
  rw [Measure.map_map ht klLogLightCone_measurable]
  have hc : klLogBoost t ∘ klLogLightCone = klLogLightCone ∘ Prod.map id (t + ·) := by
    funext z
    apply Prod.ext <;> dsimp [klLogBoost, klLogLightCone, Prod.map] <;> ring
  rw [hc, ← Measure.map_map klLogLightCone_measurable (by fun_prop),
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
    (measurePreserving_add_left volume t).map_eq]

example : ∃! ρ : Measure ℝ, unitShell.map klLogMassRapidity = ρ.prod volume ∧
    unitShell.map klTimelikeMomentum = (ρ.prod volume).map (klTimelikeMomentum ∘ klLogLightCone) := by
  apply kl_massive_momentum_factorization unitShell unitShell_boost
  intro K hK
  rw [unitShell_chart, Measure.prod_prod]
  simpa using (hK.measure_lt_top (μ := (volume : Measure ℝ)))

example : unitShell.map klLogMassRapidity (univ ×ˢ Icc (0 : ℝ) 1) = 1 := by
  rw [unitShell_chart, Measure.prod_prod, Real.volume_Icc]
  simp

example : klTimelikeMomentum (0, 0) = (1, 0) := by
  norm_num [klTimelikeMomentum]
