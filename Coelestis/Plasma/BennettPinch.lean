import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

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

**Proof sketch.** With `K(r) = ∫₀^r J s ds` (so `I = 2πK`, `K' = J r`, `K(0) = 0`), the function
`G(r) = π r² p(r) + μ₀ I(r)² / (8π)` has `G'(r) = 2π r p(r)` on `(0, a)`: the force-balance term
`π r² p' = −π r J μ₀ K` cancels `(μ₀ I² / (8π))' = π μ₀ K J r`. The fundamental theorem of
calculus on `[0, a]` gives `∫₀^a 2π r p = G(a) − G(0) = μ₀ I(a)² / (8π)`, using `p(a) = 0` and
continuity of `p` at the axis. The equation of state turns the left side into `N k_B (T_e + T_i)`.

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
  set K : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, J s * s with hKdef
  have hI : ∀ r, enclosedCurrent J r = 2 * π * K r := fun r => rfl
  have hJs : ContinuousOn (fun s => J s * s) (Icc 0 a) := hJ.mul continuousOn_id
  have hKcont : ContinuousOn K (Icc 0 a) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
      (a := 0) (b := a) (f := fun s => J s * s) (by rw [uIcc_of_le ha]; exact hJs.integrableOn_Icc)
    rwa [uIcc_of_le ha] at this
  have hKderiv : ∀ r ∈ Ioo 0 a, HasDerivAt K (J r * r) r := by
    intro r hr
    have hJo : ContinuousOn (fun s => J s * s) (Ioo 0 a) := hJs.mono Ioo_subset_Icc_self
    refine intervalIntegral.integral_hasDerivAt_right ?_
      (hJo.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hJo.continuousAt (isOpen_Ioo.mem_nhds hr))
    refine (hJs.mono ?_).intervalIntegrable_of_Icc hr.1.le
    exact Icc_subset_Icc le_rfl hr.2.le
  set G : ℝ → ℝ := fun r => π * r ^ 2 * p r + μ₀ * enclosedCurrent J r ^ 2 / (8 * π) with hGdef
  have hGcont : ContinuousOn G (Icc 0 a) := by
    simp only [hGdef, hI]
    fun_prop (disch := assumption)
  have hGderiv : ∀ r ∈ Ioo 0 a, HasDerivAt G (p r * (2 * π * r)) r := by
    intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have h1 := ((((hasDerivAt_id r).pow 2).const_mul π).mul (hBal r hr))
    have h2 := ((((hKderiv r hr).const_mul (2 * π)).pow 2).const_mul μ₀).div_const (8 * π)
    convert h1.add h2 using 1
    · funext x; simp [hGdef, hI]
    · simp only [azimuthalField, hI, Pi.pow_apply, id]
      field_simp
      ring
  have hint : IntervalIntegrable (fun r => p r * (2 * π * r)) MeasureTheory.volume 0 a :=
    (hp.mul (continuousOn_const.mul continuousOn_id)).intervalIntegrable_of_Icc ha
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha hGcont hGderiv hint]
  simp [hGdef, hEdge, enclosedCurrent]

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
  have hP := pinch_pressure_integral ha J p hJ hp hBal hEdge
  have hcongr : ∫ r in (0 : ℝ)..a, p r * (2 * π * r)
      = ∫ r in (0 : ℝ)..a, n r * (2 * π * r) * (kB * (Te + Ti)) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ha] at hr
    simp only [hEOS r hr]
    ring
  rw [hcongr, intervalIntegral.integral_mul_const] at hP
  unfold lineDensity
  set L := ∫ r in (0 : ℝ)..a, n r * (2 * π * r)
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have key : μ₀ * enclosedCurrent J a ^ 2 = 8 * π * (μ₀ * enclosedCurrent J a ^ 2 / (8 * π)) := by
    field_simp
  rw [key, ← hP]
  ring

/-- The current enclosed by a uniform current density is `π J₀ r²`. -/
theorem enclosedCurrent_const (J₀ r : ℝ) : enclosedCurrent (fun _ => J₀) r = π * J₀ * r ^ 2 := by
  show 2 * π * ∫ s in (0 : ℝ)..r, J₀ * s = _
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Its azimuthal field is `μ₀ J₀ r / 2` (for `r ≠ 0`). -/
theorem azimuthalField_const (μ₀ J₀ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    azimuthalField μ₀ (fun _ => J₀) r = μ₀ * J₀ * r / 2 := by
  rw [azimuthalField, enclosedCurrent_const]
  field_simp [Real.pi_ne_zero]

/-- The parabolic pressure profile of a uniform-current pinch. -/
noncomputable def pUniform (μ₀ J₀ a : ℝ) (r : ℝ) : ℝ := μ₀ * J₀ ^ 2 * (a ^ 2 - r ^ 2) / 4

theorem pUniform_balance (μ₀ J₀ a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (pUniform μ₀ J₀ a) (-((fun _ => J₀) r * azimuthalField μ₀ (fun _ => J₀) r)) r := by
  have h := (((hasDerivAt_id r).pow 2).const_sub (a ^ 2)).const_mul (μ₀ * J₀ ^ 2) |>.div_const 4
  convert h using 1
  · funext x; simp [pUniform, mul_assoc]
  · rw [azimuthalField_const μ₀ J₀ hr.ne']
    simp
    ring

end Coelestis.Plasma
