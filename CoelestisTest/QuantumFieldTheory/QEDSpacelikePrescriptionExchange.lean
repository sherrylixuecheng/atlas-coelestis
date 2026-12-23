import Coelestis.QuantumFieldTheory.QEDSpacelikePrescriptionExchange

/-! # QF-13 draft · Spacelike momentum and Pauli–Villars cancellation -/

set_option autoImplicit false

open MeasureTheory
open scoped Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

private def unitSpatialMomentum : Lorentz.Vector :=
  ⟨fun a => match a with
  | Sum.inl _ => 0
  | Sum.inr n => if n = 0 then 1 else 0⟩

example : Integrable (qedPVSpacelikeRegulatedEnergyFirst 0 1 unitSpatialMomentum 1 1) := by
  have hq : 0 < qedPVQSq unitSpatialMomentum := by
    norm_num [qedPVQSq, unitSpatialMomentum, Fintype.sum_sum_type, Fin.sum_univ_three]
  exact (qed_spacelike_pv_prescription_exchange (i := 0) (j := 1) (by decide)
    unitSpatialMomentum rfl hq (M := 1) (by norm_num)).1 1 (by norm_num)

example (i j : Fin 3) (q : Lorentz.Vector) (ε : ℝ) (k : Fin 3 → ℝ) :
    qedPVSpacelikeRegulatedEnergyFirst i j q 0 ε k = 0 := by
  unfold qedPVSpacelikeRegulatedEnergyFirst
  simp only [mul_zero]
  calc
    _ = ∫ _ : ℝ, (0 : ℂ) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by ring)
    _ = 0 := integral_zero ℝ ℂ

end Coelestis.QuantumFieldTheory
