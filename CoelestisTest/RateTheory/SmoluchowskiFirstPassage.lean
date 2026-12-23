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

/-- Linear potential `U(y) = y` (`β = D = 1`) on `[0, 1]`, so the drift term `β U' τ'` is active.
The backward equation `τ'' − τ' = −1` with `τ'(0) = 0`, `τ(1) = 0` is solved by
`τ(y) = y − eʸ + e − 1`, with `τ'(y) = 1 − eʸ`. Known answer: the double quadrature from the
reflecting end equals `τ(0) = e − 2` (directly, `∫₀¹ eʸ (1 − e⁻ʸ) dy = e − 2`). -/
example :
    ((1 : ℝ)⁻¹ * ∫ y in (0 : ℝ)..1, Real.exp (1 * y) *
      (∫ z in (0 : ℝ)..y, Real.exp (-(1 * z)))) = Real.exp 1 - 2 := by
  have hTime (y : ℝ) :
      HasDerivAt (fun z : ℝ => z - Real.exp z + Real.exp 1 - 1) (1 - Real.exp y) y := by
    have := (((hasDerivAt_id y).sub (Real.hasDerivAt_exp y)).add_const (Real.exp 1)).sub_const 1
    simpa using this
  have hBackward (y : ℝ) :
      HasDerivAt (fun z : ℝ => 1 - Real.exp z) (1 * 1 * (1 - Real.exp y) - (1 : ℝ)⁻¹) y := by
    convert (Real.hasDerivAt_exp y).const_sub 1 using 1
    ring
  have hFormula := smoluchowskiFirstPassage_eq_integral
    (a := 0) (b := 1) (β := 1) (D := 1) (U := fun z => z) (U' := fun _ => 1)
    (τ := fun z => z - Real.exp z + Real.exp 1 - 1) (slope := fun z => 1 - Real.exp z)
    (by norm_num) (by norm_num) (by norm_num)
    (fun y _ => hasDerivAt_id y) (fun y _ => hTime y)
    (fun y _ => hBackward y) (by simp) (by show (1 : ℝ) - Real.exp 1 + Real.exp 1 - 1 = 0; ring)
    (x := 0) (by constructor <;> norm_num)
  refine hFormula.symm.trans ?_
  show (0 : ℝ) - Real.exp 0 + Real.exp 1 - 1 = Real.exp 1 - 2
  rw [Real.exp_zero]
  ring

end CoelestisTest.RateTheory
