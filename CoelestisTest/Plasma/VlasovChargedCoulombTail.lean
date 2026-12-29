import Coelestis.Plasma.VlasovChargedCoulombTail

open Coelestis.Plasma MeasureTheory

/-- The squared field of a unit monopole integrated outside radius two
is finite and equals `2π` in the chosen normalization. -/
example :
    IntegrableOn (fun x => ‖vlasovMonopoleField 1 x‖ ^ 2) {x | 2 < ‖x‖} ∧
      (∫ x in {x | 2 < ‖x‖}, ‖vlasovMonopoleField 1 x‖ ^ 2) = 2 * Real.pi := by
  have h := vlasov_monopole_exterior_field_energy 1 2 (by norm_num)
  refine ⟨h.1, h.2.trans ?_⟩
  ring

/-- Integrability still fails for a negative monopole coefficient. -/
example : ∃ i : Fin 3, ¬ IntegrableOn
    (fun x : VlasovVelocity3 => vlasovMonopolePotential (-1) x * vlasovMonopoleField (-1) x i)
    {x | 2 < ‖x‖} :=
  vlasov_charged_tail_component_not_integrable (-1) 2 (by norm_num) (by norm_num)

/-- A dyadic annulus with radius two and cutoff factor one half gives the
bound `2π log 2` on a unit cubic-decay flux. -/
example :
    (∫ x : VlasovVelocity3 in {x | 2 < ‖x‖ ∧ ‖x‖ < 4}, |(1 / 2 : ℝ) * (‖x‖ ^ 3)⁻¹|) ≤
      2 * Real.pi * Real.log 2 := by
  have hm : Measurable (fun x : VlasovVelocity3 => (‖x‖ ^ 3)⁻¹) := by fun_prop
  have h := (vlasov_coulomb_annulus_cutoff_error (fun x => (‖x‖ ^ 3)⁻¹)
    (fun _ => 1 / 2) 1 1 2 (by norm_num) (by norm_num) hm.aestronglyMeasurable
    aestronglyMeasurable_const
    (fun x hx _ => by rw [abs_of_nonneg (by positivity), one_mul])
    (fun _ _ _ => by norm_num)).2
  calc
    _ ≤ 4 * Real.pi * Real.log 2 * (1 * 1) / 2 := by norm_num at h ⊢; exact h
    _ = _ := by ring
