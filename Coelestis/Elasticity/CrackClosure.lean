import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# EA-15 · Irwin: `G = K² / E'` by crack closure (proof)

Proofs of the statements in `CoelestisStatements/Elasticity/CrackClosure.lean`, under the same
names. Catalogue id EA-15.

**Theory.** Irwin (1957): the energy release rate `G` of a crack equals the work needed to close
a small extension `Δa` of it again. In Mode I the crack-tip (K-)field gives the opening stress
`σ_yy(r) = K / √(2 π r)` at distance `r` ahead of the tip and the crack-face opening
`Δu_y(r) = (8 K / E') √(r / (2 π))` at distance `r` behind it. Closing the extension `[0, Δa]`
against the stress that acted there before it opened gives the crack-closure integral
`G = (1 / (2 Δa)) ∫₀^{Δa} σ_yy(x) Δu_y(Δa − x) dx`, and this equals `K² / E'` exactly for every
`Δa > 0`, through `∫₀^{Δa} √((Δa − x) / x) dx = π Δa / 2`. The effective modulus is `E' = E` in
plane stress and `E' = E / (1 − ν²)` in plane strain, so plane strain gives `G = (1 − ν²) K² / E`.

**Setting and assumptions (continuum, model inputs).** Linear elastic, isotropic, Mode I, unit
thickness. The two near-tip fields are **definitions taken as model inputs** (the leading terms of
the Westergaard/Williams solution); they are used as the fields for the whole closure interval,
so higher-order terms of the expansion are ignored. `K` is the Mode I stress intensity factor and
`E'` the effective modulus (any real; the identity holds as stated even for `E' = 0` by Lean's
convention `x / 0 = 0`). The only hypothesis is `Δa > 0`. The integral is Mathlib's interval
(Lebesgue) integral; the integrand is unbounded like `x^{-1/2}` at the tip but integrable, and at
`x = 0` Lean's convention gives `σ_yy(0) = K / 0 = 0`, which does not affect the integral.

**Not covered.** The derivation of the K-field (Westergaard stress function, Williams expansion)
from plane elasticity; the identification of the closure work with the global energy release
rate (Irwin's argument that the energy released equals the closure work, and the link to the
Griffith energy of EA-06); Mode II/III and mixed mode (`G = (K_I² + K_II²)/E' + K_III²/(2μ)`);
finite geometries and geometry factors; plasticity, the J-integral, dynamic cracks; the finite
element virtual crack-closure technique.

The crack-tip modulus is called `irwinModulus` rather than reusing `planeStrainModulus` of
`Elasticity.GriffithCriterion`, so that the two files do not depend on each other.

**Proof sketch.** `F(y) = √(y (a − y)) + (a / 2) arcsin ((2 y − a) / a)` is continuous on `[0, a]`
and has derivative `√((a − x) / x) ≥ 0` on `(0, a)` (chain rule for `√` and `arcsin`, then
`√(1 − ((2x − a)/a)²) = 2 √(x (a − x)) / a`). A nonnegative derivative is integrable, so the
fundamental theorem of calculus gives `∫₀^a √((a − x)/x) dx = F(a) − F(0) = (a/2)(π/2 + π/2)`.
On `[0, Δa]` the integrand `σ_yy(x) Δu_y(Δa − x)` equals `(4 K² / (π E')) √((Δa − x) / x)` pointwise
(both sides vanish at `x = 0`), so `G = (1 / (2 Δa)) (4 K² / (π E')) (π Δa / 2) = K² / E'`.
-/

namespace Coelestis.Elasticity

open Real

/-- **Mode I near-tip opening stress** `σ_yy(r) = K / √(2 π r)` at distance `r` ahead of the crack
tip on the crack line (model input: the leading term of the K-field). -/
noncomputable def modeIStress (K r : ℝ) : ℝ := K / √(2 * π * r)

/-- **Mode I near-tip crack opening** `Δu_y(r) = (8 K / E') √(r / (2 π))`: the separation of the
two crack faces at distance `r` behind the tip (model input: twice the face displacement
`(4 K / E') √(r / (2 π))` of the leading K-field term). -/
noncomputable def modeIOpening (K E' r : ℝ) : ℝ := 8 * K / E' * √(r / (2 * π))

/-- **Irwin crack-closure energy release rate** for an extension `Δa`:
`G = (1 / (2 Δa)) ∫₀^{Δa} σ_yy(x) Δu_y(Δa − x) dx`, the work (per unit new crack area, unit
thickness) needed to close the extension against the stress that acted ahead of the old tip;
the factor `1/2` is the linear-elastic work `½ · force · displacement`. -/
noncomputable def crackClosureRate (K E' Δa : ℝ) : ℝ :=
  1 / (2 * Δa) * ∫ x in (0 : ℝ)..Δa, modeIStress K x * modeIOpening K E' (Δa - x)

/-- Plane condition of a cracked plate: plane stress (thin plate) or plane strain (thick plate). -/
inductive PlaneCondition
  | planeStress
  | planeStrain

/-- **Effective modulus** `E'` of the crack-tip field: `E' = E` in plane stress and
`E' = E / (1 − ν²)` in plane strain (`E` Young's modulus, `ν` Poisson's ratio). -/
noncomputable def irwinModulus (E ν : ℝ) : PlaneCondition → ℝ
  | .planeStress => E
  | .planeStrain => E / (1 - ν ^ 2)

/-- **Antiderivative of the closure kernel.** On `0 < x < a`,
`F(y) = √(y (a − y)) + (a / 2) arcsin ((2 y − a) / a)` has derivative `√((a − x) / x)`. -/
theorem hasDerivAt_closureKernel_antideriv {a x : ℝ} (hx : 0 < x) (hxa : x < a) :
    HasDerivAt (fun y => √(y * (a - y)) + a / 2 * arcsin ((2 * y - a) / a))
      (√((a - x) / x)) x := by
  have ha : 0 < a := hx.trans hxa
  have hq : 0 < x * (a - x) := mul_pos hx (by linarith)
  have h1 : HasDerivAt (fun y => y * (a - y)) (1 * (a - x) + x * (0 - 1)) x :=
    (hasDerivAt_id' x).mul ((hasDerivAt_const x a).sub (hasDerivAt_id' x))
  have h2 : HasDerivAt (fun y => (2 * y - a) / a) (2 * 1 / a) x :=
    (((hasDerivAt_id' x).const_mul 2).sub_const a).div_const a
  have hne1 : (2 * x - a) / a ≠ -1 := by
    rw [Ne, div_eq_iff ha.ne']; intro h; linarith
  have hne2 : (2 * x - a) / a ≠ 1 := by
    rw [Ne, div_eq_iff ha.ne']; intro h; linarith
  have h3 := ((Real.hasDerivAt_arcsin hne1 hne2).comp x h2).const_mul (a / 2)
  convert (h1.sqrt hq.ne').add h3 using 1
  · funext y; rfl
  set s := √(x * (a - x)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hq
  have hss : s ^ 2 = x * (a - x) := Real.sq_sqrt hq.le
  have hA : √(1 - ((2 * x - a) / a) ^ 2) = 2 * s / a := by
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 2 * s / a)]
    congr 1
    field_simp
    rw [hss]; ring
  have hB : √((a - x) / x) = s / x := by
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ s / x)]
    congr 1
    rw [div_pow, hss]; field_simp
  rw [hA, hB]
  field_simp
  nlinarith [hss]

/-- **The crack-closure integral.** `∫₀^a √((a − x) / x) dx = π a / 2` for `a > 0`. -/
theorem integral_sqrt_sub_div_self {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, √((a - x) / x) = π * a / 2 := by
  have hcont : ContinuousOn (fun y => √(y * (a - y)) + a / 2 * arcsin ((2 * y - a) / a))
      (Set.Icc 0 a) := by
    apply Continuous.continuousOn
    exact (by fun_prop : Continuous fun y : ℝ => y * (a - y)).sqrt.add
      (continuous_const.mul (Real.continuous_arcsin.comp (by fun_prop)))
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) a, HasDerivAt
      (fun y => √(y * (a - y)) + a / 2 * arcsin ((2 * y - a) / a)) (√((a - x) / x)) x :=
    fun x hx => hasDerivAt_closureKernel_antideriv hx.1 hx.2
  have hint : IntervalIntegrable (fun x => √((a - x) / x)) MeasureTheory.volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv fun x _ => Real.sqrt_nonneg _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hcont hderiv hint]
  simp only [sub_self, mul_zero, zero_mul, Real.sqrt_zero, zero_add, zero_sub]
  rw [show (2 * a - a) / a = 1 by field_simp; ring, show -a / a = -1 by field_simp,
    Real.arcsin_one, Real.arcsin_neg_one]
  ring

/-- **Irwin: `G = K² / E'` by crack closure.** For every extension `Δa > 0` the crack-closure
integral of the Mode I near-tip fields equals `K² / E'`, independently of `Δa`. -/
theorem crackClosureRate_eq {Δa : ℝ} (hΔa : 0 < Δa) (K E' : ℝ) :
    crackClosureRate K E' Δa = K ^ 2 / E' := by
  have hcongr : Set.EqOn (fun x => modeIStress K x * modeIOpening K E' (Δa - x))
      (fun x => 4 * K ^ 2 / (π * E') * √((Δa - x) / x)) (Set.uIcc 0 Δa) := by
    intro x hx
    rw [Set.uIcc_of_le hΔa.le] at hx
    simp only [modeIStress, modeIOpening]
    rcases hx.1.eq_or_lt with hx0 | hx0
    · subst hx0; simp
    have h2π : 0 < 2 * π := by positivity
    rw [Real.sqrt_mul h2π.le, Real.sqrt_div' _ h2π.le, Real.sqrt_div' _ hx0.le]
    have hs : 0 < √(2 * π) := Real.sqrt_pos.mpr h2π
    have hss : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt h2π.le
    have hx' : 0 < √x := Real.sqrt_pos.mpr hx0
    rcases eq_or_ne E' 0 with hE | hE
    · subst hE; simp
    field_simp
    rw [hss]; ring
  rw [crackClosureRate, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_sqrt_sub_div_self hΔa]
  rcases eq_or_ne E' 0 with hE | hE
  · subst hE; simp
  field_simp
  ring

/-- **Plane stress:** `G = K² / E`. -/
theorem crackClosureRate_planeStress {Δa : ℝ} (hΔa : 0 < Δa) (K E ν : ℝ) :
    crackClosureRate K (irwinModulus E ν .planeStress) Δa = K ^ 2 / E := by
  exact crackClosureRate_eq hΔa K E

/-- **Plane strain:** `G = (1 − ν²) K² / E`. -/
theorem crackClosureRate_planeStrain {Δa : ℝ} (hΔa : 0 < Δa) (K E ν : ℝ) :
    crackClosureRate K (irwinModulus E ν .planeStrain) Δa = (1 - ν ^ 2) * K ^ 2 / E := by
  rw [irwinModulus, crackClosureRate_eq hΔa, div_div_eq_mul_div]
  ring

end Coelestis.Elasticity
