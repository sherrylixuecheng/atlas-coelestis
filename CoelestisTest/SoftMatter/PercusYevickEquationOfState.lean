import Coelestis.SoftMatter.PercusYevickEquationOfState

/-! PS-21 · Tests: the Percus–Yevick pressure satisfies the hypotheses of the
compressibility-route integration, and the integrated equation of state gives
`Z = 14` at packing fraction one half. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- The rational Percus–Yevick compressibility function obeys the route hypothesis. -/
private theorem pyRoute (x : ℝ) (hx : x < 1) :
    HasDerivAt (fun y : ℝ => y * ((1 + y + y ^ 2) / (1 - y) ^ 3))
      (1 - 24 * x * (∫ r in (0 : ℝ)..1, r ^ 2 * percusYevickCore x r)) x := by
  rw [percusYevick_inverse_compressibility x hx]
  convert percusYevick_reduced_pressure x hx using 1
  funext y
  ring

private theorem pyContinuous :
    ContinuousOn (fun x : ℝ => x * ((1 + x + x ^ 2) / (1 - x) ^ 3)) (Set.Icc 0 (1 / 2)) := by
  apply ContinuousOn.mul (by fun_prop)
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x hx
  exact pow_ne_zero 3 (sub_pos.mpr (by linarith [hx.2])).ne'

/-- Non-vacuity: the hypotheses hold together for the Percus–Yevick pressure itself. -/
example : (fun x : ℝ => (1 + x + x ^ 2) / (1 - x) ^ 3) (1 / 2) = (1 + 1 / 2 + (1 / 2) ^ 2) / (1 - 1 / 2) ^ 3 :=
  percusYevick_compressibility_equation_of_state (1 / 2) (by norm_num) (by norm_num)
    (fun x : ℝ => (1 + x + x ^ 2) / (1 - x) ^ 3) pyContinuous
    (fun x hx => pyRoute x (by linarith [hx.2]))

/-- Known answer: any reduced pressure obeying the compressibility route up to
`η = 1/2` equals `14` there. -/
example (Z : ℝ → ℝ)
    (hContinuous : ContinuousOn (fun x : ℝ => x * Z x) (Set.Icc 0 (1 / 2)))
    (hRoute : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun y : ℝ => y * Z y)
      (1 - 24 * x * (∫ r in (0 : ℝ)..1, r ^ 2 * percusYevickCore x r)) x) :
    Z (1 / 2) = 14 := by
  rw [percusYevick_compressibility_equation_of_state (1 / 2) (by norm_num) (by norm_num)
    Z hContinuous hRoute]
  norm_num

/-- Non-vacuity of the Baxter link at zero density: `a = 1`, `b = 0`, `c = -1`,
and the inverse compressibility is one. -/
example : 1 - 24 * (0 : ℝ) * (∫ r in (0 : ℝ)..1, r ^ 2 * (fun _ : ℝ => (-1 : ℝ)) r) =
    (1 + 2 * 0) ^ 2 / (1 - 0) ^ 4 :=
  (percusYevick_pressure_derivative_of_baxter 0 1 0 (fun _ => -1) (by norm_num)
    (by simp) (by simp) (fun r _ => by simp)).1

end Coelestis.SoftMatter
