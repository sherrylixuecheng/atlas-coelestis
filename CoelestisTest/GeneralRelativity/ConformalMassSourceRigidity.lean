import Coelestis.GeneralRelativity.ConformalMassSourceRigidity

/-! The constant factor has zero Laplacian and source mass in GR-16. -/

set_option autoImplicit false

open MeasureTheory

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

private theorem flatLaplacian : conformalLaplacian (fun _ => (1 : ℝ)) = 0 := by
  have hPartial (i : Fin 3) : conformalPartial (fun _ => (1 : ℝ)) i = fun _ => 0 := by
    funext x
    simp [conformalPartial]
  funext x
  simp only [conformalLaplacian, hPartial]
  simp [conformalPartial]

example (x : Fin 3 → ℝ) : conformalLaplacian (fun _ => (1 : ℝ)) x = 0 :=
  congrFun flatLaplacian x

example :
    -(∫ x, conformalLaplacian (fun _ => (1 : ℝ)) x) / (2 * Real.pi) = 0 :=
  (conformal_mass_source_eq_zero_iff (fun _ => 1)
    (by rw [flatLaplacian]; exact continuous_const)
    (by rw [flatLaplacian]; exact integrable_zero _ _ _)
    (by simp [flatLaplacian])).mpr (congrFun flatLaplacian)

end CoelestisTest.GeneralRelativity
