import Coelestis.DFT.HarrimanSeparableOrbitals

/-! # Normalized one-orbital tensor product on two unit-mass spaces. -/
namespace CoelestisTest.DFT

open Coelestis.DFT MeasureTheory

local instance : MeasurableSpace Unit := ⊤

example : (∫ _ : Unit × Unit, (1 : ℂ) ∂((Measure.dirac ()).prod (Measure.dirac ()))) = 1 := by
  have h := harriman_separable_lift (μ := Measure.dirac ()) (ν := Measure.dirac ())
    (fun _ _ : Unit ↦ (1 : ℂ)) (fun _ ↦ 1) (by intro i j; cases i; cases j; simp) (by simp)
  simpa using h.1 () ()

end CoelestisTest.DFT
