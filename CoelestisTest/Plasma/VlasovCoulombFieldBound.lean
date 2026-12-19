import Coelestis.Plasma.VlasovCoulombFieldBound

/-! # PL-15 · Vacuum and origin checks for the Coulomb field -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma MeasureTheory

example : vlasovCoulombKernel 0 = 0 := by
  simp [vlasovCoulombKernel]

example :
    Integrable (fun x : VlasovVelocity3 => (0 : ℝ) • vlasovCoulombKernel x) ∧
      ‖∫ x : VlasovVelocity3, (0 : ℝ) • vlasovCoulombKernel x‖ ≤
        0 * (4 * Real.pi) * 1 + (∫ _ : VlasovVelocity3, (0 : ℝ)) / (1 : ℝ) ^ 2 := by
  exact vlasov_coulomb_field_bound (fun _ => 0) 0 1 (by norm_num) (by norm_num)
    (fun _ => le_rfl) (fun _ => le_rfl) (by simp)

example :
    ‖vlasovCoulombKernel (EuclideanSpace.single (0 : Fin 3) (2 : ℝ))‖ = 1 / 4 := by
  rw [vlasov_coulomb_kernel_norm]
  change (‖PiLp.single (β := fun _ : Fin 3 => ℝ) 2 0 (2 : ℝ)‖ ^ 2)⁻¹ = 1 / 4
  rw [PiLp.norm_single]
  norm_num

end CoelestisTest.Plasma
