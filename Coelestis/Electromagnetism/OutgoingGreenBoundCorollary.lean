import Coelestis.Electromagnetism.OutgoingGreenDecay

set_option autoImplicit false
namespace Coelestis.Electromagnetism

/-- A zero outgoing residual gives the sharp zero magnetic bound. -/
theorem magnetic_bound_of_zero_residual
    (n E H : Fin 3 → ℂ) (Z : ℂ) (CE : ℝ) (hZ : Z ≠ 0)
    (hn : ∀ j, ‖n j‖ ≤ 1) (hE : ∀ j, ‖E j‖ ≤ CE)
    (hResidual : ∀ j, (n ⨯₃ E - Z • H) j = 0) (j : Fin 3) :
    ‖H j‖ ≤ (2 * CE) / ‖Z‖ := by
  have h := magnetic_bound_of_outgoing_residual n E H Z CE 0 hZ hn hE
    (fun i => by simpa [hResidual i] using (norm_zero : ‖(0 : ℂ)‖ ≤ (0 : ℝ))) j
  simpa using h

end Coelestis.Electromagnetism
