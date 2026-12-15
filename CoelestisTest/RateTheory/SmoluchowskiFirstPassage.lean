import Coelestis.RateTheory.SmoluchowskiFirstPassage
import Mathlib.Tactic.NormNum

/-!
# RT-14 · Flat potential on the unit interval

With diffusivity one and reflection at zero, the passage time to the absorbing
endpoint one is `(1 - x²) / 2`. Its derivatives and boundary values witness
the hypotheses. The double integral at the reflecting endpoint is `1/2`.
-/

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory MeasureTheory Set

example :
    ((1 : ℝ)⁻¹ * ∫ y in (0 : ℝ)..1, Real.exp (1 * (0 : ℝ)) *
      (∫ _ in (0 : ℝ)..y, Real.exp (-(1 * (0 : ℝ))))) = 1 / 2 := by
  have hId (y : ℝ) : HasDerivAt (fun z : ℝ => z) 1 y := hasDerivAt_id y
  have hTime (y : ℝ) : HasDerivAt (fun z : ℝ => (1 - z ^ 2) / 2) (-y) y := by
    have hDerivative := ((hasDerivAt_const y (1 : ℝ)).sub ((hId y).mul (hId y))).div_const 2
    change HasDerivAt (fun z : ℝ => (1 - z * z) / 2) ((0 - (1 * y + y * 1)) / 2) y at hDerivative
    simpa only [pow_two, show (0 - (1 * y + y * 1)) / 2 = -y by ring] using hDerivative
  have hBackward (y : ℝ) : HasDerivAt (fun z : ℝ => -z) (1 * 0 * (-y) - (1 : ℝ)⁻¹) y := by
    convert (hId y).neg using 1
    norm_num
  have hFormula := smoluchowskiFirstPassage_eq_integral
    (a := 0) (b := 1) (β := 1) (D := 1) (U := fun _ => 0) (U' := fun _ => 0)
    (τ := fun z => (1 - z ^ 2) / 2) (slope := fun z => -z)
    (by norm_num) (by norm_num) (by norm_num)
    (fun y _ => hasDerivAt_const y (0 : ℝ)) (fun y _ => hTime y)
    (fun y _ => hBackward y) (by norm_num) (by norm_num)
    (x := 0) (by constructor <;> norm_num)
  exact hFormula.symm.trans (by norm_num)

end CoelestisTest.RateTheory
