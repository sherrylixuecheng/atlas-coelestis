import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# PL-04 · Bennett pinch relation

**Theory.** A column of plasma carrying an axial current is squeezed by its own azimuthal
magnetic field (the "pinch effect"). In steady state the magnetic force balances the plasma
pressure, and integrating that balance over the cross-section gives the **Bennett relation**
(Bennett 1934)

  `μ₀ I² = 8π N k_B (T_e + T_i)`,

where `I` is the total current, `N` the number of particles per unit length and `T_e`, `T_i`
the (uniform) electron and ion temperatures. It fixes the current needed to confine a given
line density at a given temperature, independently of the radial profile.

**Setting (cylindrical, one-dimensional, steady state, SI units).** A straight infinite
column of radius `a ≥ 0`; every quantity depends only on the radius `r ∈ [0, a]`.
* `J r` is the axial current density, continuous on `[0, a]`.
* The enclosed current is `I(r) = 2π ∫₀^r J(s) s ds` (`enclosedCurrent`) and Ampère's law
  gives the azimuthal field `B(r) = μ₀ I(r) / (2π r)` (`azimuthalField`).
* Radial force balance `p'(r) = −J(r) B(r)` holds at every `r ∈ (0, a)` (stated with
  `HasDerivAt`, so `p` is assumed differentiable there).
* Regularity at the axis is a hypothesis: `p` is continuous on the closed interval `[0, a]`
  (in particular bounded at `r = 0`).
* The column has a sharp edge with no confining pressure outside: `p(a) = 0`.
* Equation of state of a quasineutral two-temperature ideal plasma with uniform temperatures:
  `p(r) = n(r) k_B (T_e + T_i)` on `[0, a]`, with `n` the electron (= ion) number density.
* The line density is `N = ∫₀^a n(r) 2π r dr` (`lineDensity`).
No sign or positivity assumptions on `μ₀`, `k_B`, `T_e`, `T_i` or the profiles are needed.

**Results.**
* `pinch_pressure_integral` (PL-04.1): from force balance, edge condition and regularity alone,
  `∫₀^a p(r) 2π r dr = μ₀ I(a)² / (8π)` (integration by parts of the radial balance).
* `bennett_relation` (PL-04.2): with the equation of state, `μ₀ I(a)² = 8π N k_B (T_e + T_i)`.

**Not covered.** Deriving the radial force balance from ideal MHD (PL-06) or from the
two-fluid / kinetic equations; non-uniform temperatures (then `T` is replaced by a
density-weighted average, not stated here); plasmas with a surrounding pressure or an axial
field (diffuse / screw pinches); time dependence, stability (sausage and kink modes) and
radiative collapse (Pease–Braginskii current); relativistic beams (Bennett's original
self-focusing stream setting with a beam velocity). The integral relation takes `J` and
`p` as given profiles. For constant `J₀`, `pUniform_balance` constructs a pressure
profile satisfying the radial balance equation for every `r > 0`.

Catalogue id: PL-04 (propositions PL-04.1, PL-04.2).
-/

namespace Coelestis.Plasma

open Set Real

/-- The **enclosed current** `I(r) = 2π ∫₀^r J(s) s ds` of an axial current density `J`. -/
noncomputable def enclosedCurrent (J : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * π * ∫ s in (0 : ℝ)..r, J s * s

/-- The **azimuthal magnetic field** from Ampère's law, `B(r) = μ₀ I(r) / (2π r)`. -/
noncomputable def azimuthalField (μ₀ : ℝ) (J : ℝ → ℝ) (r : ℝ) : ℝ :=
  μ₀ * enclosedCurrent J r / (2 * π * r)

/-- The **line density** `N = ∫₀^a n(r) 2π r dr`: particles per unit length of the column. -/
noncomputable def lineDensity (n : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..a, n r * (2 * π * r)

/-- **Pressure integral of a pinch (PL-04.1).** If the pressure `p` is continuous on `[0, a]`,
balances the magnetic force, `p' = −J B` on `(0, a)`, and vanishes at the edge, then the
cross-section integral of the pressure is `∫₀^a p 2π r dr = μ₀ I(a)² / (8π)`. -/
theorem pinch_pressure_integral {μ₀ a : ℝ} (ha : 0 ≤ a) (J p : ℝ → ℝ)
    (hJ : ContinuousOn J (Icc 0 a)) (hp : ContinuousOn p (Icc 0 a))
    (hBal : ∀ r ∈ Ioo 0 a, HasDerivAt p (-(J r * azimuthalField μ₀ J r)) r)
    (hEdge : p a = 0) :
    ∫ r in (0 : ℝ)..a, p r * (2 * π * r) = μ₀ * enclosedCurrent J a ^ 2 / (8 * π) := by
  sorry

/-- **Bennett relation (PL-04.2).** For a pinch in radial force balance `p' = −J B`, regular on
`[0, a]`, with `p(a) = 0` and ideal-gas pressure `p = n k_B (T_e + T_i)` at uniform
temperatures, the total current `I(a)` and the line density `N` satisfy
`μ₀ I(a)² = 8π N k_B (T_e + T_i)`. -/
theorem bennett_relation {μ₀ kB Te Ti a : ℝ} (ha : 0 ≤ a) (J n p : ℝ → ℝ)
    (hJ : ContinuousOn J (Icc 0 a)) (hp : ContinuousOn p (Icc 0 a))
    (hBal : ∀ r ∈ Ioo 0 a, HasDerivAt p (-(J r * azimuthalField μ₀ J r)) r)
    (hEdge : p a = 0)
    (hEOS : ∀ r ∈ Icc 0 a, p r = n r * kB * (Te + Ti)) :
    μ₀ * enclosedCurrent J a ^ 2 = 8 * π * lineDensity n a * kB * (Te + Ti) := by
  sorry

/-- The parabolic pressure profile of a uniform-current pinch. -/
noncomputable def pUniform (μ₀ J₀ a : ℝ) (r : ℝ) : ℝ := μ₀ * J₀ ^ 2 * (a ^ 2 - r ^ 2) / 4

theorem enclosedCurrent_const (J₀ r : ℝ) : enclosedCurrent (fun _ => J₀) r = π * J₀ * r ^ 2 := by
  sorry

theorem azimuthalField_const (μ₀ J₀ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    azimuthalField μ₀ (fun _ => J₀) r = μ₀ * J₀ * r / 2 := by
  sorry

theorem pUniform_balance (μ₀ J₀ a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (pUniform μ₀ J₀ a) (-((fun _ => J₀) r * azimuthalField μ₀ (fun _ => J₀) r)) r := by
  sorry

end Coelestis.Plasma
