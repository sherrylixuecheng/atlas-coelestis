import Coelestis.GeneralRelativity.PositiveMassScopeClosed

/-! Known-answer checks for the scope-closed conformal cube-flux assembly. -/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

example : ∀ x : (Fin 3 → ℝ), conformalLaplacian (fun _ : Fin 3 → ℝ => (1 : ℝ)) x = 0 := by
  intro x
  simp [conformalLaplacian, conformalPartial]

example : conformalCubeAdmMass (fun _ : Fin 3 → ℝ => (1 : ℝ)) 0 = 0 := by
  simp [conformalCubeAdmMass, conformalBoxFlux, conformalPartial]

example :
    (0 = 0 ↔ ∀ x : (Fin 3 → ℝ),
      conformalLaplacian (fun _ : Fin 3 → ℝ => (1 : ℝ)) x = 0) := by
  have hLap : ∀ x : (Fin 3 → ℝ),
      conformalLaplacian (fun _ : Fin 3 → ℝ => (1 : ℝ)) x = 0 := by
    intro x
    simp [conformalLaplacian, conformalPartial]
  exact ⟨fun _ => hLap, fun _ => rfl⟩

end Coelestis.GeneralRelativity
