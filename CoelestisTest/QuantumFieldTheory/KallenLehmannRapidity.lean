import Coelestis.QuantumFieldTheory.KallenLehmannRapidity

/-! # QF-20 · Sharp-mass shells and the nonzero invariant rapidity measure

`shell a` is the boost-invariant measure on the hyperbola of log mass squared `a`
(Lebesgue in rapidity). The factorization theorem is applied at `a = 1`, a
non-unit mass; the rapidity window of the unit shell has measure 1; and the
boost and mass-square identities are checked on concrete points. -/

set_option autoImplicit false
open MeasureTheory Set Coelestis.QuantumFieldTheory

private noncomputable def shell (a : ℝ) : Measure (ℝ × ℝ) :=
  ((Measure.dirac a).prod volume).map klLogLightCone

private theorem klLogLightCone_measurable : Measurable klLogLightCone := by
  unfold klLogLightCone
  fun_prop

private theorem shell_chart (a : ℝ) :
    (shell a).map klLogMassRapidity = (Measure.dirac a).prod volume := by
  have hm : Measurable klLogMassRapidity := by unfold klLogMassRapidity; fun_prop
  unfold shell
  rw [Measure.map_map hm klLogLightCone_measurable]
  have hid : klLogMassRapidity ∘ klLogLightCone = id := by
    funext z
    apply Prod.ext <;> dsimp [klLogMassRapidity, klLogLightCone] <;> ring
  rw [hid, Measure.map_id]

private theorem shell_boost (a t : ℝ) : (shell a).map (klLogBoost t) = shell a := by
  have ht : Measurable (klLogBoost t) := by unfold klLogBoost; fun_prop
  unfold shell
  rw [Measure.map_map ht klLogLightCone_measurable]
  have hc : klLogBoost t ∘ klLogLightCone = klLogLightCone ∘ Prod.map id (t + ·) := by
    funext z
    apply Prod.ext <;> dsimp [klLogBoost, klLogLightCone, Prod.map] <;> ring
  rw [hc, ← Measure.map_map klLogLightCone_measurable (by fun_prop),
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
    (measurePreserving_add_left volume t).map_eq]

/-- Witness: the shell of log mass squared 1 satisfies boost invariance and
local finiteness, so the momentum factorization holds. -/
example : ∃! ρ : Measure ℝ, (shell 1).map klLogMassRapidity = ρ.prod volume ∧
    (shell 1).map klTimelikeMomentum =
      (ρ.prod volume).map (klTimelikeMomentum ∘ klLogLightCone) := by
  apply kl_massive_momentum_factorization (shell 1) (shell_boost 1)
  intro K hK
  rw [shell_chart, Measure.prod_prod]
  simpa using (hK.measure_lt_top (μ := (volume : Measure ℝ)))

example : (shell 0).map klLogMassRapidity (univ ×ˢ Icc (0 : ℝ) 1) = 1 := by
  rw [shell_chart, Measure.prod_prod, Real.volume_Icc]
  simp

example : klTimelikeMomentum (0, 0) = (1, 0) := by
  norm_num [klTimelikeMomentum]

/-- Known answer: a boost of rapidity 1 sends log mass/rapidity `(2, 1)` to `(2, 2)`. -/
example : klLogMassRapidity (klLogBoost 1 (2, 0)) = (2, 2) := by
  rw [kl_log_boost_coordinates]
  norm_num [klLogMassRapidity]

/-- Known answer: the point `(1, 0)` has invariant mass squared `e¹`. -/
example : (klTimelikeMomentum (1, 0)).1 ^ 2 - (klTimelikeMomentum (1, 0)).2 ^ 2 = Real.exp 1 := by
  rw [kl_timelike_mass_square]
  norm_num [klLogMassRapidity]
