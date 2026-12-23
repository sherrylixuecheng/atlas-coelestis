import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# KN-31 · First integral of the Lotka–Volterra system

**Theory.** The Lotka–Volterra equations
`dx/dt = α x - β x y`, `dy/dt = δ x y - γ y`
describe Lotka's autocatalytic reaction scheme (and, equivalently, predator–prey dynamics):
`x` and `y` are the concentrations of the two autocatalytic intermediates. The function
`V(x, y) = δ x - γ ln x + β y - α ln y`
is a first integral: it is constant along every solution that stays in the open positive
quadrant. This is the reason the positive orbits are closed curves around the coexistence point
`(γ/δ, α/β)`.

**Setting and assumptions.** Real parameters `α β γ δ` (no sign assumption is needed for the
conservation law itself). A solution is a pair of real functions with the stated derivatives at
every `t ≥ 0` (hypotheses `hX`, `hY`) and positive values there (hypotheses `hPosX`, `hPosY`),
which is needed for the logarithms.

**Version.** Forward in time on `[0, ∞)`; conservation only. Existence and positivity of
solutions are hypotheses, not proved here.

**Proof sketch.** Along a solution, `dV/dt = (δ - γ/x) x' + (β - α/y) y'`, which vanishes
identically after substituting the equations; a function with zero derivative on `[0, ∞)` is
constant.

**Not covered.** Periodicity and closedness of orbits, the period, the averaging theorem
(time averages equal the coexistence point), competitive or generalized Lotka–Volterra systems,
and stochastic versions.

Direction 16 (chemical kinetics). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Kinetics

open Set

/-- The Lotka–Volterra first integral `V(x, y) = δ x - γ ln x + β y - α ln y`. -/
noncomputable def lotkaVolterraV (α β γ δ x y : ℝ) : ℝ :=
  δ * x - γ * Real.log x + β * y - α * Real.log y

/-- Along a positive solution the time derivative of `V` is zero. -/
theorem lotkaVolterraV_hasDerivAt_zero {α β γ δ : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hPosX : 0 < x t) (hPosY : 0 < y t)
    (hX : HasDerivAt x (α * x t - β * x t * y t) t)
    (hY : HasDerivAt y (δ * x t * y t - γ * y t) t) :
    HasDerivAt (fun s => lotkaVolterraV α β γ δ (x s) (y s)) 0 t := by
  have h := (((hX.const_mul δ).sub ((hX.log hPosX.ne').const_mul γ)).add
    (hY.const_mul β)).sub ((hY.log hPosY.ne').const_mul α)
  unfold lotkaVolterraV
  convert h using 1
  field_simp
  ring

/-- **Conservation of the Lotka–Volterra first integral**: along every solution that stays
positive on `[0, ∞)`, `V(x(t), y(t)) = V(x(0), y(0))` for all `t ≥ 0`. -/
theorem lotkaVolterraV_conserved {α β γ δ : ℝ} {x y : ℝ → ℝ}
    (hPosX : ∀ t, 0 ≤ t → 0 < x t) (hPosY : ∀ t, 0 ≤ t → 0 < y t)
    (hX : ∀ t, 0 ≤ t → HasDerivAt x (α * x t - β * x t * y t) t)
    (hY : ∀ t, 0 ≤ t → HasDerivAt y (δ * x t * y t - γ * y t) t) :
    ∀ t, 0 ≤ t → lotkaVolterraV α β γ δ (x t) (y t) = lotkaVolterraV α β γ δ (x 0) (y 0) := by
  intro t ht
  have hd : ∀ s, 0 ≤ s → HasDerivAt (fun r => lotkaVolterraV α β γ δ (x r) (y r)) 0 s :=
    fun s hs => lotkaVolterraV_hasDerivAt_zero (hPosX s hs) (hPosY s hs) (hX s hs) (hY s hs)
  exact constant_of_has_deriv_right_zero (a := 0) (b := t)
    (f := fun r => lotkaVolterraV α β γ δ (x r) (y r))
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

end Coelestis.Kinetics
