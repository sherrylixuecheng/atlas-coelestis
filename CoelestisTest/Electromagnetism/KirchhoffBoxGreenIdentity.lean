import Coelestis.Electromagnetism.KirchhoffBoxGreenIdentity

/-! EL-10 checks for an axis vector and the zero Green current of constant fields. -/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Set MeasureTheory

example (i : Fin 3) : kirchhoffBoxAxis (n := 2) i i = 1 := by
  simp [kirchhoffBoxAxis]

example :
    (∫ _ in Icc (0 : Fin 3 → ℝ) 1, (0 : ℂ)) =
      ∑ i : Fin 3, ((∫ _ in Icc ((0 : Fin 3 → ℝ) ∘ i.succAbove)
        ((1 : Fin 3 → ℝ) ∘ i.succAbove), (0 : ℂ)) -
        ∫ _ in Icc ((0 : Fin 3 → ℝ) ∘ i.succAbove)
          ((1 : Fin 3 → ℝ) ∘ i.succAbove), (0 : ℂ)) := by
  have h := kirchhoff_box_green_identity (n := 2) 0 1
    (fun i => by simp) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun x => hasFDerivAt_const (1 : ℂ) x)
    (fun x => hasFDerivAt_const (0 : ℂ) x)
    (fun _ x => by simpa using hasFDerivAt_const (0 : ℂ) x)
    (fun _ x => by simpa using hasFDerivAt_const (0 : ℂ) x)
    (by simp)
  simpa using h

end Coelestis.Electromagnetism
