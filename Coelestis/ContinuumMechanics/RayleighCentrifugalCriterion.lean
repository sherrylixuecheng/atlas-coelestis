import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Rayleigh's circulation criterion for swirling flows (axisymmetric normal modes)

An inviscid, incompressible swirling flow with angular velocity `Ω(r)` fills the annular gap
`R₁ ≤ r ≤ R₂` (`0 < R₁`) between two coaxial cylinders. Axisymmetric normal-mode perturbations
`∝ e^{σt + ikz}` with axial wavenumber `k ≠ 0` have a radial-velocity amplitude `v(r)` obeying
the linearized Euler equations, which reduce to the radial eigenvalue problem
`D D_* v − k² v = (k²/σ²) Φ(r) v`, `D = d/dr`, `D_* = d/dr + 1/r`, written out as
`v'' + v'/r − v/r² − k² v = (k²/σ²) Φ v`,
with Rayleigh's discriminant `Φ(r) = r⁻³ d(r²Ω)²/dr` (`rayleighDiscriminant`) and the
impermeability conditions `v(R₁) = v(R₂) = 0`. Here `σ²` is a real parameter `σ2`.

Setting and assumptions, each an explicit hypothesis:
* `hR₁ : 0 < R₁`, `hR : R₁ ≤ R₂`: the annular gap.
* `hv`, `hv'`, `hv''c`: `v` is twice differentiable on `[R₁, R₂]` with continuous `v''`.
* `hInner`, `hOuter`: no radial flow through the cylinder walls.
* `hk : k ≠ 0`: a genuinely axially varying mode.
* `hMode`: the radial eigenvalue equation above, on `[R₁, R₂]`.
* `hRayleigh`: **Rayleigh's condition**, the squared circulation `(r²Ω)²` does not decrease
  outward, `d(r²Ω)²/dr ≥ 0` on `[R₁, R₂]`.
* `hNontrivial`: the mode is not zero, `∫_{R₁}^{R₂} r v² dr ≠ 0`.

Result: `rayleigh_centrifugal_stable`: under these hypotheses `σ² ≤ 0`, so no real axisymmetric
mode grows exponentially. Its contrapositive `rayleigh_growing_mode_trivial` says that a mode with
`σ² > 0` has `∫ r v² = 0`.

Version: sufficient condition for stability, inviscid flow, axisymmetric modes with real
eigenfunction `v` and real `σ²`, between two cylinders. In the first two theorems the radial
equation is a hypothesis; the appended section below derives it from the linearized axisymmetric
Euler equations (`rayleigh_mode_equation_of_linearized_euler`) and states the criterion for
normal modes of those equations (`rayleigh_linearized_euler_stable`).

Proof sketch. Multiply the equation by `r v` and integrate. Since `d(r v)/dr = r D_* v`,
integration by parts with `v(R₁) = v(R₂) = 0` gives `∫ r v D(D_* v) = −∫ r (D_* v)² ≤ 0`. If
`σ² > 0`, the right side of the mode equation makes `r v D(D_* v) ≥ k² r v²` pointwise, so
`k² ∫ r v² ≤ 0`, forcing `∫ r v² = 0`.

Not covered: the full converse (instability when `(r²Ω)²` decreases somewhere; the appended
section proves its first and last steps, not the existence of the eigenfunction), non-axisymmetric
modes, viscosity (Taylor–Couette instability thresholds). The derivation of the radial equation
and the complex-`σ` case (`Re σ = 0`) are in the appended sections.

Sources (pending verification): Rayleigh, *Proc. R. Soc. Lond. A* 93, 148 (1917); Drazin & Reid,
*Hydrodynamic Stability*, §15; Chandrasekhar, *Hydrodynamic and Hydromagnetic Stability*, ch. VII.

Catalogue id: FL-61 (derived entry depending on FL-17). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set intervalIntegral

/-- Rayleigh's discriminant `Φ(r) = r⁻³ d(r²Ω)²/dr` for the angular velocity profile `Ω`. -/
noncomputable def rayleighDiscriminant (Ω : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (fun s => (s ^ 2 * Ω s) ^ 2) r / r ^ 3

/-- **A growing mode is trivial.** Under Rayleigh's condition, an axisymmetric mode with
`σ² > 0` satisfies `∫_{R₁}^{R₂} r v² dr = 0`. -/
theorem rayleigh_growing_mode_trivial (R₁ R₂ k σ2 : ℝ) (v v' v'' Ω : ℝ → ℝ)
    (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (hv : ∀ r ∈ Icc R₁ R₂, HasDerivAt v (v' r) r)
    (hv' : ∀ r ∈ Icc R₁ R₂, HasDerivAt v' (v'' r) r)
    (hv''c : ContinuousOn v'' (Icc R₁ R₂))
    (hInner : v R₁ = 0) (hOuter : v R₂ = 0) (hk : k ≠ 0)
    (hMode : ∀ r ∈ Icc R₁ R₂, v'' r + v' r / r - v r / r ^ 2 - k ^ 2 * v r =
      k ^ 2 / σ2 * rayleighDiscriminant Ω r * v r)
    (hRayleigh : ∀ r ∈ Icc R₁ R₂, 0 ≤ deriv (fun s => (s ^ 2 * Ω s) ^ 2) r)
    (hGrowing : 0 < σ2) :
    ∫ r in R₁..R₂, r * v r ^ 2 = 0 := by
  have hpos : ∀ x ∈ Icc R₁ R₂, 0 < x := fun x hx => lt_of_lt_of_le hR₁ hx.1
  have hIcc : uIcc R₁ R₂ = Icc R₁ R₂ := uIcc_of_le hR
  have hvc : ContinuousOn v (Icc R₁ R₂) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hv'c : ContinuousOn v' (Icc R₁ R₂) := fun x hx =>
    (hv' x hx).continuousAt.continuousWithinAt
  -- `f = r v`, `g = D_* v = v' + v/r`
  have hf : ∀ x ∈ uIcc R₁ R₂, HasDerivAt (fun r => r * v r) (1 * v x + x * v' x) x := by
    intro x hx
    rw [hIcc] at hx
    exact (hasDerivAt_id' (x := x)).fun_mul (hv x hx)
  have hg : ∀ x ∈ uIcc R₁ R₂, HasDerivAt (fun r => v' r + v r / r)
      (v'' x + (v' x * x - v x * 1) / x ^ 2) x := by
    intro x hx
    rw [hIcc] at hx
    exact (hv' x hx).fun_add ((hv x hx).fun_div (hasDerivAt_id' (x := x)) (hpos x hx).ne')
  have hf'c : ContinuousOn (fun x => 1 * v x + x * v' x) (Icc R₁ R₂) :=
    (continuousOn_const.mul hvc).add (continuousOn_id.mul hv'c)
  have hg'c : ContinuousOn (fun x => v'' x + (v' x * x - v x * 1) / x ^ 2) (Icc R₁ R₂) :=
    hv''c.add (((hv'c.mul continuousOn_id).sub (hvc.mul continuousOn_const)).div
      (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (hpos x hx).ne'))
  have hibp := integral_mul_deriv_eq_deriv_mul (a := R₁) (b := R₂)
    (u := fun r => r * v r) (v := fun r => v' r + v r / r)
    (u' := fun x => 1 * v x + x * v' x) (v' := fun x => v'' x + (v' x * x - v x * 1) / x ^ 2)
    hf hg (hf'c.intervalIntegrable_of_Icc hR) (hg'c.intervalIntegrable_of_Icc hR)
  simp only [hInner, hOuter, mul_zero, zero_mul, sub_zero, zero_sub] at hibp
  -- the integrated equation is nonpositive
  have hXle : ∫ x in R₁..R₂, x * v x * (v'' x + (v' x * x - v x * 1) / x ^ 2) ≤ 0 := by
    rw [hibp, neg_nonpos]
    refine integral_nonneg hR fun x hx => ?_
    have hx0 : x ≠ 0 := (hpos x hx).ne'
    have e : 1 * v x + x * v' x = x * (v' x + v x / x) := by
      field_simp <;> ring
    rw [e, mul_assoc]
    exact mul_nonneg (hpos x hx).le (mul_self_nonneg _)
  -- and bounded below by `k² ∫ r v²` when `σ² > 0`
  have hXge : ∫ x in R₁..R₂, k ^ 2 * (x * v x ^ 2) ≤
      ∫ x in R₁..R₂, x * v x * (v'' x + (v' x * x - v x * 1) / x ^ 2) := by
    refine integral_mono_on hR ?_ ?_ fun x hx => ?_
    · exact (continuousOn_const.mul (continuousOn_id.mul (hvc.pow 2))).intervalIntegrable_of_Icc hR
    · exact ((continuousOn_id.mul hvc).mul hg'c).intervalIntegrable_of_Icc hR
    · have hx0 : x ≠ 0 := (hpos x hx).ne'
      have e : v'' x + (v' x * x - v x * 1) / x ^ 2 = v'' x + v' x / x - v x / x ^ 2 := by
        field_simp <;> ring
      have hm := hMode x hx
      have hD : v'' x + v' x / x - v x / x ^ 2 =
          k ^ 2 * v x + k ^ 2 / σ2 * rayleighDiscriminant Ω x * v x := by linarith
      rw [e, hD]
      have hΦ : 0 ≤ rayleighDiscriminant Ω x :=
        div_nonneg (hRayleigh x hx) (pow_nonneg (hpos x hx).le 3)
      have hc : 0 ≤ k ^ 2 / σ2 := div_nonneg (sq_nonneg k) hGrowing.le
      have hrest : 0 ≤ k ^ 2 / σ2 * rayleighDiscriminant Ω x * (x * v x ^ 2) :=
        mul_nonneg (mul_nonneg hc hΦ) (mul_nonneg (hpos x hx).le (sq_nonneg _))
      nlinarith [hrest]
  rw [integral_const_mul] at hXge
  have hA : 0 ≤ ∫ x in R₁..R₂, x * v x ^ 2 :=
    integral_nonneg hR fun x hx => mul_nonneg (hpos x hx).le (sq_nonneg _)
  have hk2 : 0 < k ^ 2 := lt_of_le_of_ne (sq_nonneg k) (Ne.symm (pow_ne_zero 2 hk))
  have hkA : k ^ 2 * ∫ x in R₁..R₂, x * v x ^ 2 ≤ 0 := hXge.trans hXle
  exact le_antisymm (by nlinarith) hA

/-- **Rayleigh's criterion (sufficient condition for stability).** If the squared circulation
`(r²Ω)²` does not decrease outward on `[R₁, R₂]`, every nontrivial real axisymmetric normal mode
has `σ² ≤ 0`: no mode grows exponentially. -/
theorem rayleigh_centrifugal_stable (R₁ R₂ k σ2 : ℝ) (v v' v'' Ω : ℝ → ℝ)
    (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (hv : ∀ r ∈ Icc R₁ R₂, HasDerivAt v (v' r) r)
    (hv' : ∀ r ∈ Icc R₁ R₂, HasDerivAt v' (v'' r) r)
    (hv''c : ContinuousOn v'' (Icc R₁ R₂))
    (hInner : v R₁ = 0) (hOuter : v R₂ = 0) (hk : k ≠ 0)
    (hMode : ∀ r ∈ Icc R₁ R₂, v'' r + v' r / r - v r / r ^ 2 - k ^ 2 * v r =
      k ^ 2 / σ2 * rayleighDiscriminant Ω r * v r)
    (hRayleigh : ∀ r ∈ Icc R₁ R₂, 0 ≤ deriv (fun s => (s ^ 2 * Ω s) ^ 2) r)
    (hNontrivial : ∫ r in R₁..R₂, r * v r ^ 2 ≠ 0) :
    σ2 ≤ 0 := by
  by_contra hσ
  exact hNontrivial (rayleigh_growing_mode_trivial R₁ R₂ k σ2 v v' v'' Ω hR₁ hR hv hv' hv''c
    hInner hOuter hk hMode hRayleigh (not_le.mp hσ))

-- ==== appended: R-FL61-PP03 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## The radial mode equation from the linearized Euler equations

The basic state is the swirling flow with azimuthal velocity `V(r) = r Ω(r)` in the gap; its
pressure balances the centrifugal force and drops out of the linearized equations. An
axisymmetric perturbation `(u_r, u_θ, u_z, p)(t, r, z)` (unit density) obeys the linearized
inviscid Euler equations

* radial momentum `∂ₜu_r − 2Ω u_θ = −∂ᵣp`,
* azimuthal momentum `∂ₜu_θ + r⁻¹ (d(r²Ω)/dr) u_r = 0` (the factor is `V' + V/r`),
* axial momentum `∂ₜu_z = −∂_z p`,
* incompressibility `r⁻¹ ∂ᵣ(r u_r) + ∂_z u_z = 0`,

for `R₁ < r < R₂` and all `t`, `z`. A normal mode with real `σ²` (parameter `σ2`) is written in
real form: `u_r = T(t) cos(kz) u(r)`, `u_θ = S(t) cos(kz) v_θ(r)`, `u_z = T(t) sin(kz) w(r)`,
`p = S(t) cos(kz) P(r)` with `T' = σ² S`, `S' = T`. For `σ² > 0` this is `T = e^{σt}`,
`S = e^{σt}/σ`; for `σ² = −ω² < 0` it is `T = cos ωt`, `S = sin ωt / ω`. `T(t₀) ≠ 0` and
`S(t₀) ≠ 0` at one time `t₀` say that the mode is not identically zero in time.

`rayleigh_mode_equation_of_linearized_euler` derives from these equations the radial equation
`D D_* u − k² u = (k²/σ²) Φ u` that `rayleigh_growing_mode_trivial` assumes as `hMode`, and
`rayleigh_linearized_euler_stable` combines the two: under Rayleigh's condition every nontrivial
axisymmetric normal mode of the linearized Euler equations with real `σ²` and impermeable walls
has `σ² ≤ 0`. -/

/-- Rayleigh's discriminant is `2 Ω Z` with the basic vorticity `Z = r⁻¹ d(r²Ω)/dr`. -/
private theorem rayleighDiscriminant_eq_two_mul (Ω : ℝ → ℝ) (r : ℝ) (hr : r ≠ 0)
    (hΩ : DifferentiableAt ℝ Ω r) :
    rayleighDiscriminant Ω r = 2 * Ω r * (deriv (fun s => s ^ 2 * Ω s) r / r) := by
  have hq : DifferentiableAt ℝ (fun s => s ^ 2 * Ω s) r :=
    (differentiableAt_pow 2).mul hΩ
  have hd : deriv (fun s => (s ^ 2 * Ω s) ^ 2) r =
      2 * (r ^ 2 * Ω r) * deriv (fun s => s ^ 2 * Ω s) r := by
    have h := (hq.hasDerivAt.fun_pow 2).deriv
    simpa [pow_one] using h
  unfold rayleighDiscriminant
  rw [hd]
  field_simp

/-- `rayleigh_growing_mode_trivial` with the mode equation required only on the open gap. -/
private theorem rayleigh_growing_mode_trivial_Ioo (R₁ R₂ k σ2 : ℝ) (v v' v'' Ω : ℝ → ℝ)
    (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (hv : ∀ r ∈ Icc R₁ R₂, HasDerivAt v (v' r) r)
    (hv' : ∀ r ∈ Icc R₁ R₂, HasDerivAt v' (v'' r) r)
    (hv''c : ContinuousOn v'' (Icc R₁ R₂))
    (hInner : v R₁ = 0) (hOuter : v R₂ = 0) (hk : k ≠ 0)
    (hMode : ∀ r ∈ Ioo R₁ R₂, v'' r + v' r / r - v r / r ^ 2 - k ^ 2 * v r =
      k ^ 2 / σ2 * rayleighDiscriminant Ω r * v r)
    (hRayleigh : ∀ r ∈ Icc R₁ R₂, 0 ≤ deriv (fun s => (s ^ 2 * Ω s) ^ 2) r)
    (hGrowing : 0 < σ2) :
    ∫ r in R₁..R₂, r * v r ^ 2 = 0 := by
  have hpos : ∀ x ∈ Icc R₁ R₂, 0 < x := fun x hx => lt_of_lt_of_le hR₁ hx.1
  have hIcc : uIcc R₁ R₂ = Icc R₁ R₂ := uIcc_of_le hR
  have hvc : ContinuousOn v (Icc R₁ R₂) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hv'c : ContinuousOn v' (Icc R₁ R₂) := fun x hx =>
    (hv' x hx).continuousAt.continuousWithinAt
  have hf : ∀ x ∈ uIcc R₁ R₂, HasDerivAt (fun r => r * v r) (1 * v x + x * v' x) x := by
    intro x hx
    rw [hIcc] at hx
    exact (hasDerivAt_id' (x := x)).fun_mul (hv x hx)
  have hg : ∀ x ∈ uIcc R₁ R₂, HasDerivAt (fun r => v' r + v r / r)
      (v'' x + (v' x * x - v x * 1) / x ^ 2) x := by
    intro x hx
    rw [hIcc] at hx
    exact (hv' x hx).fun_add ((hv x hx).fun_div (hasDerivAt_id' (x := x)) (hpos x hx).ne')
  have hf'c : ContinuousOn (fun x => 1 * v x + x * v' x) (Icc R₁ R₂) :=
    (continuousOn_const.mul hvc).add (continuousOn_id.mul hv'c)
  have hg'c : ContinuousOn (fun x => v'' x + (v' x * x - v x * 1) / x ^ 2) (Icc R₁ R₂) :=
    hv''c.add (((hv'c.mul continuousOn_id).sub (hvc.mul continuousOn_const)).div
      (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (hpos x hx).ne'))
  have hibp := integral_mul_deriv_eq_deriv_mul (a := R₁) (b := R₂)
    (u := fun r => r * v r) (v := fun r => v' r + v r / r)
    (u' := fun x => 1 * v x + x * v' x) (v' := fun x => v'' x + (v' x * x - v x * 1) / x ^ 2)
    hf hg (hf'c.intervalIntegrable_of_Icc hR) (hg'c.intervalIntegrable_of_Icc hR)
  simp only [hInner, hOuter, mul_zero, zero_mul, sub_zero, zero_sub] at hibp
  have hXle : ∫ x in R₁..R₂, x * v x * (v'' x + (v' x * x - v x * 1) / x ^ 2) ≤ 0 := by
    rw [hibp, neg_nonpos]
    refine integral_nonneg hR fun x hx => ?_
    have hx0 : x ≠ 0 := (hpos x hx).ne'
    have e : 1 * v x + x * v' x = x * (v' x + v x / x) := by
      field_simp; ring
    rw [e, mul_assoc]
    exact mul_nonneg (hpos x hx).le (mul_self_nonneg _)
  have hXge : ∫ x in R₁..R₂, k ^ 2 * (x * v x ^ 2) ≤
      ∫ x in R₁..R₂, x * v x * (v'' x + (v' x * x - v x * 1) / x ^ 2) := by
    refine integral_mono_on_of_le_Ioo hR ?_ ?_ fun x hx => ?_
    · exact (continuousOn_const.mul (continuousOn_id.mul (hvc.pow 2))).intervalIntegrable_of_Icc hR
    · exact ((continuousOn_id.mul hvc).mul hg'c).intervalIntegrable_of_Icc hR
    · have hxI : x ∈ Icc R₁ R₂ := Ioo_subset_Icc_self hx
      have hx0 : x ≠ 0 := (hpos x hxI).ne'
      have e : v'' x + (v' x * x - v x * 1) / x ^ 2 = v'' x + v' x / x - v x / x ^ 2 := by
        field_simp; ring
      have hm := hMode x hx
      have hD : v'' x + v' x / x - v x / x ^ 2 =
          k ^ 2 * v x + k ^ 2 / σ2 * rayleighDiscriminant Ω x * v x := by linarith
      rw [e, hD]
      have hΦ : 0 ≤ rayleighDiscriminant Ω x :=
        div_nonneg (hRayleigh x hxI) (pow_nonneg (hpos x hxI).le 3)
      have hc : 0 ≤ k ^ 2 / σ2 := div_nonneg (sq_nonneg k) hGrowing.le
      have hrest : 0 ≤ k ^ 2 / σ2 * rayleighDiscriminant Ω x * (x * v x ^ 2) :=
        mul_nonneg (mul_nonneg hc hΦ) (mul_nonneg (hpos x hxI).le (sq_nonneg _))
      nlinarith [hrest]
  rw [integral_const_mul] at hXge
  have hA : 0 ≤ ∫ x in R₁..R₂, x * v x ^ 2 :=
    integral_nonneg hR fun x hx => mul_nonneg (hpos x hx).le (sq_nonneg _)
  have hk2 : 0 < k ^ 2 := lt_of_le_of_ne (sq_nonneg k) (Ne.symm (pow_ne_zero 2 hk))
  have hkA : k ^ 2 * ∫ x in R₁..R₂, x * v x ^ 2 ≤ 0 := hXge.trans hXle
  exact le_antisymm (by nlinarith) hA

/-- **The radial mode equation from the linearized Euler equations.** For an axisymmetric normal
mode of the linearized inviscid Euler equations about the swirling flow `Ω(r)`, with real `σ² ≠ 0`
and `k ≠ 0`, the radial-velocity amplitude `u` satisfies
`u'' + u'/r − u/r² − k² u = (k²/σ²) Φ u` on the open gap, `Φ = r⁻³ d(r²Ω)²/dr`. -/
theorem rayleigh_mode_equation_of_linearized_euler (R₁ R₂ k σ2 t₀ : ℝ)
    (Ω T S u u' u'' vθ w P : ℝ → ℝ) (ur uθ uz p : ℝ → ℝ → ℝ → ℝ)
    (hR₁ : 0 < R₁) (hk : k ≠ 0) (hσ : σ2 ≠ 0)
    (hΩ : ∀ r ∈ Ioo R₁ R₂, DifferentiableAt ℝ Ω r)
    (hu : ∀ r ∈ Ioo R₁ R₂, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Ioo R₁ R₂, HasDerivAt u' (u'' r) r)
    (hT : ∀ t, HasDerivAt T (σ2 * S t) t) (hS : ∀ t, HasDerivAt S (T t) t)
    (hT₀ : T t₀ ≠ 0) (hS₀ : S t₀ ≠ 0)
    (hur : ∀ t r z, ur t r z = T t * Real.cos (k * z) * u r)
    (huθ : ∀ t r z, uθ t r z = S t * Real.cos (k * z) * vθ r)
    (huz : ∀ t r z, uz t r z = T t * Real.sin (k * z) * w r)
    (hp : ∀ t r z, p t r z = S t * Real.cos (k * z) * P r)
    (hRadial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => ur s r z) t - 2 * Ω r * uθ t r z = -deriv (fun s => p t s z) r)
    (hAzimuthal : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => uθ s r z) t + deriv (fun s => s ^ 2 * Ω s) r / r * ur t r z = 0)
    (hAxial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => uz s r z) t = -deriv (fun s => p t r s) z)
    (hContinuity : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => s * ur t s z) r / r + deriv (fun s => uz t r s) z = 0) :
    ∀ r ∈ Ioo R₁ R₂, u'' r + u' r / r - u r / r ^ 2 - k ^ 2 * u r =
      k ^ 2 / σ2 * rayleighDiscriminant Ω r * u r := by
  have hpos : ∀ r ∈ Ioo R₁ R₂, 0 < r := fun r hr => hR₁.trans hr.1
  -- the axial point `z₁ = π/(2k)` where `cos(k z₁) = 0`, `sin(k z₁) = 1`
  set z₁ : ℝ := Real.pi / 2 / k with hz₁
  have hkz₁ : k * z₁ = Real.pi / 2 := by rw [hz₁]; field_simp
  -- time derivatives of the mode fields
  have dur : ∀ r z, deriv (fun s => ur s r z) t₀ = σ2 * S t₀ * Real.cos (k * z) * u r := by
    intro r z
    have e : (fun s => ur s r z) = fun s => T s * (Real.cos (k * z) * u r) := by
      funext s; rw [hur]; ring
    rw [e, ((hT t₀).mul_const _).deriv]; ring
  have duθ : ∀ r z, deriv (fun s => uθ s r z) t₀ = T t₀ * Real.cos (k * z) * vθ r := by
    intro r z
    have e : (fun s => uθ s r z) = fun s => S s * (Real.cos (k * z) * vθ r) := by
      funext s; rw [huθ]; ring
    rw [e, ((hS t₀).mul_const _).deriv]; ring
  have duz : ∀ r z, deriv (fun s => uz s r z) t₀ = σ2 * S t₀ * Real.sin (k * z) * w r := by
    intro r z
    have e : (fun s => uz s r z) = fun s => T s * (Real.sin (k * z) * w r) := by
      funext s; rw [huz]; ring
    rw [e, ((hT t₀).mul_const _).deriv]; ring
  -- axial derivatives
  have dpz : ∀ r z, deriv (fun s => p t₀ r s) z = -(S t₀ * P r * k * Real.sin (k * z)) := by
    intro r z
    have e : (fun s => p t₀ r s) = fun s => S t₀ * P r * Real.cos (k * s) := by
      funext s; rw [hp]; ring
    have h := (((hasDerivAt_id' (x := z)).const_mul k).cos).const_mul (S t₀ * P r)
    rw [e, h.deriv]; ring
  have duzz : ∀ r z, deriv (fun s => uz t₀ r s) z = T t₀ * w r * k * Real.cos (k * z) := by
    intro r z
    have e : (fun s => uz t₀ r s) = fun s => T t₀ * w r * Real.sin (k * s) := by
      funext s; rw [huz]; ring
    have h := (((hasDerivAt_id' (x := z)).const_mul k).sin).const_mul (T t₀ * w r)
    rw [e, h.deriv]; ring
  -- radial derivatives
  have dpr : ∀ r z, deriv (fun s => p t₀ s z) r = S t₀ * Real.cos (k * z) * deriv P r := by
    intro r z
    have e : (fun s => p t₀ s z) = fun s => (S t₀ * Real.cos (k * z)) * P s := by
      funext s; rw [hp]
    rw [e, deriv_const_mul_field]
  have drur : ∀ r ∈ Ioo R₁ R₂, ∀ z, deriv (fun s => s * ur t₀ s z) r =
      T t₀ * Real.cos (k * z) * (u r + r * u' r) := by
    intro r hr z
    have e : (fun s => s * ur t₀ s z) = fun s => (T t₀ * Real.cos (k * z)) * (s * u s) := by
      funext s; rw [hur]; ring
    have h := ((hasDerivAt_id' (x := r)).fun_mul (hu r hr)).const_mul (T t₀ * Real.cos (k * z))
    rw [e, h.deriv]; ring
  -- amplitude equations on the open gap
  have hcos1 : Real.cos (k * z₁) = 0 := by rw [hkz₁, Real.cos_pi_div_two]
  have hsin1 : Real.sin (k * z₁) = 1 := by rw [hkz₁, Real.sin_pi_div_two]
  have Az : ∀ r ∈ Ioo R₁ R₂, vθ r = -(deriv (fun s => s ^ 2 * Ω s) r / r) * u r := by
    intro r hr
    have h := hAzimuthal t₀ 0 r hr
    rw [duθ, hur] at h
    simp only [mul_zero, Real.cos_zero, mul_one] at h
    have h' : T t₀ * (vθ r + deriv (fun s => s ^ 2 * Ω s) r / r * u r) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hT₀
    · linarith
  have Ac : ∀ r ∈ Ioo R₁ R₂, w r = -(u' r + u r / r) / k := by
    intro r hr
    have hr0 : r ≠ 0 := (hpos r hr).ne'
    have h := hContinuity t₀ 0 r hr
    rw [drur r hr, duzz] at h
    simp only [mul_zero, Real.cos_zero, mul_one] at h
    have h' : T t₀ * ((u r + r * u' r) / r + w r * k) = 0 := by
      rw [← h]; ring
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hT₀
    · field_simp
      field_simp at h0
      linarith
  have Ax : ∀ r ∈ Ioo R₁ R₂, σ2 * w r = k * P r := by
    intro r hr
    have h := hAxial t₀ z₁ r hr
    rw [duz, dpz, hsin1] at h
    have h' : S t₀ * (σ2 * w r - k * P r) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hS₀
    · linarith
  have hP : ∀ r ∈ Ioo R₁ R₂, P r = -(σ2 / k ^ 2) * (u' r + u r / r) := by
    intro r hr
    have h1 := Ax r hr
    rw [Ac r hr] at h1
    field_simp at h1 ⊢
    linear_combination -h1
  have dP : ∀ r ∈ Ioo R₁ R₂, deriv P r =
      -(σ2 / k ^ 2) * (u'' r + (u' r * r - u r * 1) / r ^ 2) := by
    intro r hr
    have hd : HasDerivAt (fun s => -(σ2 / k ^ 2) * (u' s + u s / s))
        (-(σ2 / k ^ 2) * (u'' r + (u' r * r - u r * 1) / r ^ 2)) r :=
      ((hu' r hr).add ((hu r hr).div (hasDerivAt_id' (x := r)) (hpos r hr).ne')).const_mul _
    have hev : P =ᶠ[nhds r] fun s => -(σ2 / k ^ 2) * (u' s + u s / s) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs => hP s hs
    exact (hd.congr_of_eventuallyEq hev).deriv
  intro r hr
  have hr0 : r ≠ 0 := (hpos r hr).ne'
  have h := hRadial t₀ 0 r hr
  rw [dur, huθ, dpr, dP r hr, Az r hr] at h
  simp only [mul_zero, Real.cos_zero, mul_one] at h
  have h' : S t₀ * (σ2 * u r + 2 * Ω r * (deriv (fun s => s ^ 2 * Ω s) r / r) * u r -
      σ2 / k ^ 2 * (u'' r + (u' r * r - u r * 1) / r ^ 2)) = 0 := by
    linear_combination h
  have hE : σ2 * u r + 2 * Ω r * (deriv (fun s => s ^ 2 * Ω s) r / r) * u r -
      σ2 / k ^ 2 * (u'' r + (u' r * r - u r * 1) / r ^ 2) = 0 := by
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hS₀
    · exact h0
  rw [rayleighDiscriminant_eq_two_mul Ω r hr0 (hΩ r hr)]
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have key : u'' r + u' r / r - u r / r ^ 2 - k ^ 2 * u r -
      k ^ 2 / σ2 * (2 * Ω r * (deriv (fun s => s ^ 2 * Ω s) r / r)) * u r =
      -(k ^ 2 / σ2) * (σ2 * u r + 2 * Ω r * (deriv (fun s => s ^ 2 * Ω s) r / r) * u r -
        σ2 / k ^ 2 * (u'' r + (u' r * r - u r * 1) / r ^ 2)) := by
    field_simp
    ring
  rw [hE, mul_zero] at key
  linarith

/-- **Rayleigh's criterion for the linearized Euler equations.** Between coaxial cylinders with
impermeable walls, if the squared circulation `(r²Ω)²` does not decrease outward, every nontrivial
axisymmetric normal mode of the linearized inviscid Euler equations with real `σ²` has `σ² ≤ 0`:
no such mode grows exponentially. The radial mode equation is derived, not assumed. -/
theorem rayleigh_linearized_euler_stable (R₁ R₂ k σ2 t₀ : ℝ)
    (Ω T S u u' u'' vθ w P : ℝ → ℝ) (ur uθ uz p : ℝ → ℝ → ℝ → ℝ)
    (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) (hk : k ≠ 0)
    (hΩ : ∀ r ∈ Ioo R₁ R₂, DifferentiableAt ℝ Ω r)
    (hu : ∀ r ∈ Icc R₁ R₂, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Icc R₁ R₂, HasDerivAt u' (u'' r) r)
    (hu''c : ContinuousOn u'' (Icc R₁ R₂))
    (hInner : u R₁ = 0) (hOuter : u R₂ = 0)
    (hT : ∀ t, HasDerivAt T (σ2 * S t) t) (hS : ∀ t, HasDerivAt S (T t) t)
    (hT₀ : T t₀ ≠ 0) (hS₀ : S t₀ ≠ 0)
    (hur : ∀ t r z, ur t r z = T t * Real.cos (k * z) * u r)
    (huθ : ∀ t r z, uθ t r z = S t * Real.cos (k * z) * vθ r)
    (huz : ∀ t r z, uz t r z = T t * Real.sin (k * z) * w r)
    (hp : ∀ t r z, p t r z = S t * Real.cos (k * z) * P r)
    (hRadial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => ur s r z) t - 2 * Ω r * uθ t r z = -deriv (fun s => p t s z) r)
    (hAzimuthal : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => uθ s r z) t + deriv (fun s => s ^ 2 * Ω s) r / r * ur t r z = 0)
    (hAxial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => uz s r z) t = -deriv (fun s => p t r s) z)
    (hContinuity : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => s * ur t s z) r / r + deriv (fun s => uz t r s) z = 0)
    (hRayleigh : ∀ r ∈ Icc R₁ R₂, 0 ≤ deriv (fun s => (s ^ 2 * Ω s) ^ 2) r)
    (hNontrivial : ∫ r in R₁..R₂, r * u r ^ 2 ≠ 0) :
    σ2 ≤ 0 := by
  by_contra hσ
  have hσpos : 0 < σ2 := not_le.mp hσ
  have hMode := rayleigh_mode_equation_of_linearized_euler R₁ R₂ k σ2 t₀ Ω T S u u' u'' vθ w P
    ur uθ uz p hR₁ hk hσpos.ne' hΩ (fun r hr => hu r (Ioo_subset_Icc_self hr))
    (fun r hr => hu' r (Ioo_subset_Icc_self hr)) hT hS hT₀ hS₀ hur huθ huz hp hRadial
    hAzimuthal hAxial hContinuity
  exact hNontrivial (rayleigh_growing_mode_trivial_Ioo R₁ R₂ k σ2 u u' u'' Ω hR₁ hR hu hu'
    hu''c hInner hOuter hk hMode hRayleigh hσpos)

-- ==== appended: R-FL61-PP03 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## Complex normal modes: σ² is real and negative

Here the normal mode is complex, `(u_r, u_θ, u_z, p) = e^{σt} e^{ikz} (u, v_θ, w, P)(r)` with
complex growth rate `σ` and complex amplitudes; the physical perturbation is its real part. The
linearized axisymmetric Euler equations are the same as above (they are linear with real
coefficients). `rayleigh_complex_mode_equation_of_linearized_euler` derives the radial equation
`u'' + u'/r − u/r² − k² u = (k²/σ²) Φ u` for `σ ≠ 0`; `rayleigh_complex_mode_sq_real_neg` shows
that under Rayleigh's condition a nontrivial solution with impermeable walls forces `σ²` to be real
and negative; `rayleigh_complex_linearized_euler_stable` concludes `Re σ = 0`: no axisymmetric
normal mode, oscillatory or not, grows (or decays) exponentially.

Proof sketch for the middle step. Write `u = a + ib`, `λ = k²/σ² = α + iβ`, `X f = D D_* f`. The
real and imaginary parts of the equation give, pointwise, `r (a X a + b X b) − k² r |u|² = α Ψ`
and `r (b X a − a X b) = −β Ψ` with `Ψ = Φ r |u|² ≥ 0`. Integration by parts with
`a = b = 0` at the walls gives `∫ r g X f = −∫ r D_*g D_*f`, so the first integral is
`≤ −k² ∫ r |u|² < 0` and the second is `0`. If `β ≠ 0` the first integrand is a multiple of
the second, a contradiction; so `β = 0`, and then `α < 0` since `Ψ ≥ 0`. -/

/-- Derivative of `s ↦ exp(c s)` along the real line. -/
private theorem hasDerivAt_cexp_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * s)) (c * Complex.exp (c * x)) x := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  exact ((h1.const_mul c).cexp).congr_deriv (by ring)

private theorem hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y).re) f'.re x := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

private theorem hasDerivAt_im_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y).im) f'.im x := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

/-- Integration by parts for the operator `X f = D D_* f`: if `g` vanishes at both walls,
`∫ r g X f = −∫ r (D_* g)(D_* f)`. -/
private theorem rayleigh_ibp_bilinear (R₁ R₂ : ℝ) (f f' f'' g g' : ℝ → ℝ)
    (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (hf : ∀ x ∈ Icc R₁ R₂, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc R₁ R₂, HasDerivAt f' (f'' x) x)
    (hf''c : ContinuousOn f'' (Icc R₁ R₂))
    (hg : ∀ x ∈ Icc R₁ R₂, HasDerivAt g (g' x) x)
    (hg'c : ContinuousOn g' (Icc R₁ R₂))
    (hg₁ : g R₁ = 0) (hg₂ : g R₂ = 0) :
    ∫ x in R₁..R₂, x * g x * (f'' x + (f' x * x - f x * 1) / x ^ 2) =
      -∫ x in R₁..R₂, x * ((g' x + g x / x) * (f' x + f x / x)) := by
  have hpos : ∀ x ∈ Icc R₁ R₂, 0 < x := fun x hx => lt_of_lt_of_le hR₁ hx.1
  have hIcc : uIcc R₁ R₂ = Icc R₁ R₂ := uIcc_of_le hR
  have hfc : ContinuousOn f (Icc R₁ R₂) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hf'c : ContinuousOn f' (Icc R₁ R₂) := fun x hx =>
    (hf' x hx).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc R₁ R₂) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hU : ∀ x ∈ uIcc R₁ R₂, HasDerivAt (fun r => r * g r) (1 * g x + x * g' x) x := by
    intro x hx
    rw [hIcc] at hx
    exact (hasDerivAt_id' (x := x)).fun_mul (hg x hx)
  have hV : ∀ x ∈ uIcc R₁ R₂, HasDerivAt (fun r => f' r + f r / r)
      (f'' x + (f' x * x - f x * 1) / x ^ 2) x := by
    intro x hx
    rw [hIcc] at hx
    exact (hf' x hx).fun_add ((hf x hx).fun_div (hasDerivAt_id' (x := x)) (hpos x hx).ne')
  have hU'c : ContinuousOn (fun x => 1 * g x + x * g' x) (Icc R₁ R₂) :=
    (continuousOn_const.mul hgc).add (continuousOn_id.mul hg'c)
  have hV'c : ContinuousOn (fun x => f'' x + (f' x * x - f x * 1) / x ^ 2) (Icc R₁ R₂) :=
    hf''c.add (((hf'c.mul continuousOn_id).sub (hfc.mul continuousOn_const)).div
      (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (hpos x hx).ne'))
  have hibp := integral_mul_deriv_eq_deriv_mul (a := R₁) (b := R₂)
    (u := fun r => r * g r) (v := fun r => f' r + f r / r)
    (u' := fun x => 1 * g x + x * g' x) (v' := fun x => f'' x + (f' x * x - f x * 1) / x ^ 2)
    hU hV (hU'c.intervalIntegrable_of_Icc hR) (hV'c.intervalIntegrable_of_Icc hR)
  simp only [hg₁, hg₂, mul_zero, zero_mul, sub_zero, zero_sub] at hibp
  rw [hibp]
  congr 1
  refine integral_congr fun x hx => ?_
  rw [hIcc] at hx
  have hx0 : x ≠ 0 := (hpos x hx).ne'
  field_simp
  ring

/-- Equality of interval integrals from equality on the open interval. -/
private theorem integral_eq_of_eq_on_Ioo {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) {F G : ℝ → ℝ}
    (hF : IntervalIntegrable F MeasureTheory.volume R₁ R₂)
    (hG : IntervalIntegrable G MeasureTheory.volume R₁ R₂)
    (h : ∀ x ∈ Ioo R₁ R₂, F x = G x) :
    ∫ x in R₁..R₂, F x = ∫ x in R₁..R₂, G x :=
  le_antisymm (integral_mono_on_of_le_Ioo hR hF hG fun x hx => (h x hx).le)
    (integral_mono_on_of_le_Ioo hR hG hF fun x hx => (h x hx).ge)

/-- The energy argument for complex modes, with a general complex eigenvalue factor `λ`. -/
private theorem rayleigh_complex_energy (R₁ R₂ k : ℝ) (lam : ℂ) (u u' u'' : ℝ → ℂ)
    (Ω : ℝ → ℝ) (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (hu : ∀ r ∈ Icc R₁ R₂, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Icc R₁ R₂, HasDerivAt u' (u'' r) r)
    (hu''c : ContinuousOn u'' (Icc R₁ R₂))
    (hInner : u R₁ = 0) (hOuter : u R₂ = 0) (hk : k ≠ 0)
    (hMode : ∀ r ∈ Ioo R₁ R₂, u'' r + u' r / r - u r / r ^ 2 - k ^ 2 * u r =
      lam * (rayleighDiscriminant Ω r : ℂ) * u r)
    (hRayleigh : ∀ r ∈ Icc R₁ R₂, 0 ≤ deriv (fun s => (s ^ 2 * Ω s) ^ 2) r)
    (hNontrivial : ∫ r in R₁..R₂, r * Complex.normSq (u r) ≠ 0) :
    lam.im = 0 ∧ lam.re < 0 := by
  have hpos : ∀ x ∈ Icc R₁ R₂, 0 < x := fun x hx => lt_of_lt_of_le hR₁ hx.1
  -- real and imaginary parts
  have ha : ∀ x ∈ Icc R₁ R₂, HasDerivAt (fun y => (u y).re) (u' x).re x :=
    fun x hx => hasDerivAt_re_comp (hu x hx)
  have ha' : ∀ x ∈ Icc R₁ R₂, HasDerivAt (fun y => (u' y).re) (u'' x).re x :=
    fun x hx => hasDerivAt_re_comp (hu' x hx)
  have hb : ∀ x ∈ Icc R₁ R₂, HasDerivAt (fun y => (u y).im) (u' x).im x :=
    fun x hx => hasDerivAt_im_comp (hu x hx)
  have hb' : ∀ x ∈ Icc R₁ R₂, HasDerivAt (fun y => (u' y).im) (u'' x).im x :=
    fun x hx => hasDerivAt_im_comp (hu' x hx)
  have ha''c : ContinuousOn (fun y => (u'' y).re) (Icc R₁ R₂) :=
    Complex.continuous_re.comp_continuousOn hu''c
  have hb''c : ContinuousOn (fun y => (u'' y).im) (Icc R₁ R₂) :=
    Complex.continuous_im.comp_continuousOn hu''c
  have hac : ContinuousOn (fun y => (u y).re) (Icc R₁ R₂) := fun x hx =>
    (ha x hx).continuousAt.continuousWithinAt
  have hbc : ContinuousOn (fun y => (u y).im) (Icc R₁ R₂) := fun x hx =>
    (hb x hx).continuousAt.continuousWithinAt
  have ha'c : ContinuousOn (fun y => (u' y).re) (Icc R₁ R₂) := fun x hx =>
    (ha' x hx).continuousAt.continuousWithinAt
  have hb'c : ContinuousOn (fun y => (u' y).im) (Icc R₁ R₂) := fun x hx =>
    (hb' x hx).continuousAt.continuousWithinAt
  -- the operator X applied to a and b
  have hXac : ContinuousOn (fun x => (u'' x).re + ((u' x).re * x - (u x).re * 1) / x ^ 2)
      (Icc R₁ R₂) :=
    ha''c.add (((ha'c.mul continuousOn_id).sub (hac.mul continuousOn_const)).div
      (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (hpos x hx).ne'))
  have hXbc : ContinuousOn (fun x => (u'' x).im + ((u' x).im * x - (u x).im * 1) / x ^ 2)
      (Icc R₁ R₂) :=
    hb''c.add (((hb'c.mul continuousOn_id).sub (hbc.mul continuousOn_const)).div
      (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (hpos x hx).ne'))
  have hDac : ContinuousOn (fun x => (u' x).re + (u x).re / x) (Icc R₁ R₂) :=
    ha'c.add (hac.div continuousOn_id fun x hx => (hpos x hx).ne')
  have hDbc : ContinuousOn (fun x => (u' x).im + (u x).im / x) (Icc R₁ R₂) :=
    hb'c.add (hbc.div continuousOn_id fun x hx => (hpos x hx).ne')
  have hInnerRe : (u R₁).re = 0 := by rw [hInner]; rfl
  have hOuterRe : (u R₂).re = 0 := by rw [hOuter]; rfl
  have hInnerIm : (u R₁).im = 0 := by rw [hInner]; rfl
  have hOuterIm : (u R₂).im = 0 := by rw [hOuter]; rfl
  have Iaa := rayleigh_ibp_bilinear R₁ R₂ _ _ _ _ _ hR₁ hR ha ha' ha''c ha ha'c hInnerRe hOuterRe
  have Ibb := rayleigh_ibp_bilinear R₁ R₂ _ _ _ _ _ hR₁ hR hb hb' hb''c hb hb'c hInnerIm hOuterIm
  have Iba := rayleigh_ibp_bilinear R₁ R₂ _ _ _ _ _ hR₁ hR ha ha' ha''c hb hb'c hInnerIm hOuterIm
  have Iab := rayleigh_ibp_bilinear R₁ R₂ _ _ _ _ _ hR₁ hR hb hb' hb''c ha ha'c hInnerRe hOuterRe
  -- integrability
  have int : ∀ {F : ℝ → ℝ}, ContinuousOn F (Icc R₁ R₂) →
      IntervalIntegrable F MeasureTheory.volume R₁ R₂ := fun hF => hF.intervalIntegrable_of_Icc hR
  have hnsc : ContinuousOn (fun x => x * Complex.normSq (u x)) (Icc R₁ R₂) := by
    have : (fun x => x * Complex.normSq (u x)) =
        fun x => x * ((u x).re * (u x).re + (u x).im * (u x).im) := by
      funext x; rw [Complex.normSq_apply]
    rw [this]
    exact continuousOn_id.mul ((hac.mul hac).add (hbc.mul hbc))
  -- the two integrands
  set Xa : ℝ → ℝ := fun x => (u'' x).re + ((u' x).re * x - (u x).re * 1) / x ^ 2 with hXa
  set Xb : ℝ → ℝ := fun x => (u'' x).im + ((u' x).im * x - (u x).im * 1) / x ^ 2 with hXb
  set F1 : ℝ → ℝ := fun x => x * (u x).re * Xa x + x * (u x).im * Xb x -
    k ^ 2 * (x * Complex.normSq (u x)) with hF1
  set F2 : ℝ → ℝ := fun x => x * (u x).im * Xa x - x * (u x).re * Xb x with hF2
  have c1 : ContinuousOn (fun x => x * (u x).re * Xa x) (Icc R₁ R₂) :=
    (continuousOn_id.mul hac).mul hXac
  have c2 : ContinuousOn (fun x => x * (u x).im * Xb x) (Icc R₁ R₂) :=
    (continuousOn_id.mul hbc).mul hXbc
  have c3 : ContinuousOn (fun x => x * (u x).im * Xa x) (Icc R₁ R₂) :=
    (continuousOn_id.mul hbc).mul hXac
  have c4 : ContinuousOn (fun x => x * (u x).re * Xb x) (Icc R₁ R₂) :=
    (continuousOn_id.mul hac).mul hXbc
  have hF1c : ContinuousOn F1 (Icc R₁ R₂) := (c1.add c2).sub (continuousOn_const.mul hnsc)
  have hF2c : ContinuousOn F2 (Icc R₁ R₂) := c3.sub c4
  -- integral of F1 is negative
  have hA : 0 < ∫ x in R₁..R₂, x * Complex.normSq (u x) := by
    refine lt_of_le_of_ne (integral_nonneg hR fun x hx =>
      mul_nonneg (hpos x hx).le (Complex.normSq_nonneg _)) (Ne.symm hNontrivial)
  have hk2 : 0 < k ^ 2 := lt_of_le_of_ne (sq_nonneg k) (Ne.symm (pow_ne_zero 2 hk))
  have hDaa : 0 ≤ ∫ x in R₁..R₂, x * (((u' x).re + (u x).re / x) * ((u' x).re + (u x).re / x)) :=
    integral_nonneg hR fun x hx => mul_nonneg (hpos x hx).le (mul_self_nonneg _)
  have hDbb : 0 ≤ ∫ x in R₁..R₂, x * (((u' x).im + (u x).im / x) * ((u' x).im + (u x).im / x)) :=
    integral_nonneg hR fun x hx => mul_nonneg (hpos x hx).le (mul_self_nonneg _)
  have hI1 : ∫ x in R₁..R₂, F1 x < 0 := by
    have e : ∫ x in R₁..R₂, F1 x = (∫ x in R₁..R₂, x * (u x).re * Xa x) +
        (∫ x in R₁..R₂, x * (u x).im * Xb x) -
        k ^ 2 * ∫ x in R₁..R₂, x * Complex.normSq (u x) := by
      rw [hF1, integral_sub ((int c1).add (int c2)) ((int hnsc).const_mul _),
        integral_add (int c1) (int c2), integral_const_mul]
    rw [e, hXa, hXb, Iaa, Ibb]
    nlinarith
  -- integral of F2 vanishes
  have hI2 : ∫ x in R₁..R₂, F2 x = 0 := by
    rw [hF2, integral_sub (int c3) (int c4), hXa, hXb, Iba, Iab]
    have : ∫ x in R₁..R₂, x * (((u' x).im + (u x).im / x) * ((u' x).re + (u x).re / x)) =
        ∫ x in R₁..R₂, x * (((u' x).re + (u x).re / x) * ((u' x).im + (u x).im / x)) := by
      congr 1; funext x; ring
    rw [this]; ring
  -- pointwise identities on the open gap
  set Ψ : ℝ → ℝ := fun x => rayleighDiscriminant Ω x * (x * Complex.normSq (u x)) with hΨ
  have hΨnn : ∀ x ∈ Ioo R₁ R₂, 0 ≤ Ψ x := by
    intro x hx
    have hxI : x ∈ Icc R₁ R₂ := Ioo_subset_Icc_self hx
    exact mul_nonneg (div_nonneg (hRayleigh x hxI) (pow_nonneg (hpos x hxI).le 3))
      (mul_nonneg (hpos x hxI).le (Complex.normSq_nonneg _))
  have hpt : ∀ x ∈ Ioo R₁ R₂, F1 x = lam.re * Ψ x ∧ F2 x = -lam.im * Ψ x := by
    intro x hx
    have hxI : x ∈ Icc R₁ R₂ := Ioo_subset_Icc_self hx
    have hx0 : x ≠ 0 := (hpos x hxI).ne'
    have h := hMode x hx
    have e1 : u' x / (x : ℂ) = ((x⁻¹ : ℝ) : ℂ) * u' x := by push_cast; ring
    have e2 : u x / (x : ℂ) ^ 2 = (((x ^ 2)⁻¹ : ℝ) : ℂ) * u x := by push_cast; ring
    have e3 : (k : ℂ) ^ 2 * u x = ((k ^ 2 : ℝ) : ℂ) * u x := by push_cast; ring
    rw [e1, e2, e3] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at hre
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, zero_mul] at hre him
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_add] at him
    have eXa : Xa x = (u'' x).re + x⁻¹ * (u' x).re - (x ^ 2)⁻¹ * (u x).re := by
      rw [hXa]; field_simp; ring
    have eXb : Xb x = (u'' x).im + x⁻¹ * (u' x).im - (x ^ 2)⁻¹ * (u x).im := by
      rw [hXb]; field_simp; ring
    have hns : Complex.normSq (u x) = (u x).re * (u x).re + (u x).im * (u x).im :=
      Complex.normSq_apply _
    constructor
    · rw [hF1, hΨ]
      simp only
      rw [eXa, eXb, hns]
      linear_combination (x * (u x).re) * hre + (x * (u x).im) * him
    · rw [hF2, hΨ]
      simp only
      rw [eXa, eXb, hns]
      linear_combination (x * (u x).im) * hre - (x * (u x).re) * him
  -- conclusions
  have hβ : lam.im = 0 := by
    by_contra hβ
    have hEq : ∫ x in R₁..R₂, F1 x = ∫ x in R₁..R₂, (-(lam.re / lam.im)) * F2 x := by
      refine integral_eq_of_eq_on_Ioo hR (int hF1c) ((int hF2c).const_mul _) fun x hx => ?_
      obtain ⟨h1, h2⟩ := hpt x hx
      rw [h1, h2]
      field_simp
    rw [integral_const_mul, hI2, mul_zero] at hEq
    linarith
  refine ⟨hβ, ?_⟩
  by_contra hα'
  have hα : 0 ≤ lam.re := not_lt.mp hα'
  have h0 : ∫ x in R₁..R₂, (0 : ℝ) ≤ ∫ x in R₁..R₂, F1 x :=
    integral_mono_on_of_le_Ioo hR intervalIntegrable_const (int hF1c) fun x hx => by
      rw [(hpt x hx).1]
      exact mul_nonneg hα (hΨnn x hx)
  simp at h0
  linarith

/-- **Complex modes: σ² is real and negative.** Under Rayleigh's condition, a nontrivial complex
radial amplitude `u` with impermeable walls that solves the radial mode equation with complex
`σ` has `σ²` real and negative. -/
theorem rayleigh_complex_mode_sq_real_neg (R₁ R₂ k : ℝ) (σ : ℂ) (u u' u'' : ℝ → ℂ)
    (Ω : ℝ → ℝ) (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (hu : ∀ r ∈ Icc R₁ R₂, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Icc R₁ R₂, HasDerivAt u' (u'' r) r)
    (hu''c : ContinuousOn u'' (Icc R₁ R₂))
    (hInner : u R₁ = 0) (hOuter : u R₂ = 0) (hk : k ≠ 0)
    (hMode : ∀ r ∈ Ioo R₁ R₂, u'' r + u' r / r - u r / r ^ 2 - k ^ 2 * u r =
      k ^ 2 / σ ^ 2 * (rayleighDiscriminant Ω r : ℂ) * u r)
    (hRayleigh : ∀ r ∈ Icc R₁ R₂, 0 ≤ deriv (fun s => (s ^ 2 * Ω s) ^ 2) r)
    (hNontrivial : ∫ r in R₁..R₂, r * Complex.normSq (u r) ≠ 0) :
    (σ ^ 2).im = 0 ∧ (σ ^ 2).re < 0 := by
  obtain ⟨him, hre⟩ := rayleigh_complex_energy R₁ R₂ k ((k : ℂ) ^ 2 / σ ^ 2) u u' u'' Ω hR₁ hR
    hu hu' hu''c hInner hOuter hk hMode hRayleigh hNontrivial
  set lam : ℂ := (k : ℂ) ^ 2 / σ ^ 2 with hlam
  have hσ2 : σ ^ 2 ≠ 0 := by
    intro h0
    rw [hlam, h0, div_zero] at hre
    simp at hre
  have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk)
  have hlam0 : lam ≠ 0 := div_ne_zero hk2 hσ2
  have hσeq : σ ^ 2 = (k : ℂ) ^ 2 / lam := by
    rw [hlam]; field_simp
  have hlamR : lam = ((lam.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hσR : σ ^ 2 = ((k ^ 2 / lam.re : ℝ) : ℂ) := by
    rw [hσeq]; nth_rewrite 1 [hlamR]; norm_cast
  have hkR : 0 < k ^ 2 := lt_of_le_of_ne (sq_nonneg k) (Ne.symm (pow_ne_zero 2 hk))
  rw [hσR, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_neg_of_pos_of_neg hkR hre⟩

/-- **The radial mode equation for complex normal modes.** For a complex normal mode
`e^{σt} e^{ikz}` of the linearized axisymmetric inviscid Euler equations about `Ω(r)`, with
`σ ≠ 0` and `k ≠ 0`, the radial-velocity amplitude satisfies
`u'' + u'/r − u/r² − k² u = (k²/σ²) Φ u` on the open gap. -/
theorem rayleigh_complex_mode_equation_of_linearized_euler (R₁ R₂ k : ℝ) (σ : ℂ)
    (Ω : ℝ → ℝ) (u u' u'' vθ w P : ℝ → ℂ) (ur uθ uz p : ℝ → ℝ → ℝ → ℂ)
    (hR₁ : 0 < R₁) (hk : k ≠ 0) (hσ : σ ≠ 0)
    (hΩ : ∀ r ∈ Ioo R₁ R₂, DifferentiableAt ℝ Ω r)
    (hu : ∀ r ∈ Ioo R₁ R₂, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Ioo R₁ R₂, HasDerivAt u' (u'' r) r)
    (hur : ∀ t r z, ur t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * u r)
    (huθ : ∀ t r z, uθ t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * vθ r)
    (huz : ∀ t r z, uz t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * w r)
    (hp : ∀ t r z, p t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * P r)
    (hRadial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => ur s r z) t - 2 * (Ω r : ℂ) * uθ t r z =
        -deriv (fun s : ℝ => p t s z) r)
    (hAzimuthal : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => uθ s r z) t +
        ((deriv (fun s => s ^ 2 * Ω s) r / r : ℝ) : ℂ) * ur t r z = 0)
    (hAxial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => uz s r z) t = -deriv (fun s : ℝ => p t r s) z)
    (hContinuity : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => (s : ℂ) * ur t s z) r / r + deriv (fun s : ℝ => uz t r s) z = 0) :
    ∀ r ∈ Ioo R₁ R₂, u'' r + u' r / r - u r / r ^ 2 - k ^ 2 * u r =
      k ^ 2 / σ ^ 2 * (rayleighDiscriminant Ω r : ℂ) * u r := by
  have hpos : ∀ r ∈ Ioo R₁ R₂, 0 < r := fun r hr => hR₁.trans hr.1
  have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  -- the mode fields at `t = 0`, `z = 0` and their derivatives there
  have z0 : ∀ q : ℂ, Complex.exp (σ * ((0 : ℝ) : ℂ)) * Complex.exp (Complex.I * k * ((0 : ℝ) : ℂ)) * q
      = q := fun q => by simp
  have dt : ∀ (F : ℝ → ℝ → ℝ → ℂ) (A : ℝ → ℂ),
      (∀ t r z, F t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * A r) →
      ∀ r, deriv (fun s : ℝ => F s r 0) 0 = σ * A r := by
    intro F A hF r
    have e : (fun s : ℝ => F s r 0) = fun s : ℝ => Complex.exp (σ * s) * A r := by
      funext s; rw [hF]; simp
    rw [e, ((hasDerivAt_cexp_mul_ofReal σ 0).mul_const (A r)).deriv]
    simp
  have dz : ∀ (F : ℝ → ℝ → ℝ → ℂ) (A : ℝ → ℂ),
      (∀ t r z, F t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * A r) →
      ∀ r, deriv (fun s : ℝ => F 0 r s) 0 = Complex.I * k * A r := by
    intro F A hF r
    have e : (fun s : ℝ => F 0 r s) = fun s : ℝ => Complex.exp (Complex.I * k * s) * A r := by
      funext s; rw [hF]; simp
    rw [e, ((hasDerivAt_cexp_mul_ofReal (Complex.I * k) 0).mul_const (A r)).deriv]
    simp
  have F0 : ∀ (F : ℝ → ℝ → ℝ → ℂ) (A : ℝ → ℂ),
      (∀ t r z, F t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * A r) →
      ∀ r, F 0 r 0 = A r := by
    intro F A hF r; rw [hF]; simp
  have dpr : (fun s : ℝ => p 0 s 0) = P := by funext s; rw [hp]; simp
  have drur : ∀ r ∈ Ioo R₁ R₂, deriv (fun s : ℝ => (s : ℂ) * ur 0 s 0) r =
      u r + r * u' r := by
    intro r hr
    have e : (fun s : ℝ => (s : ℂ) * ur 0 s 0) = fun s : ℝ => (s : ℂ) * u s := by
      funext s; rw [hur]; simp
    have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    rw [e, (hid.fun_mul (hu r hr)).deriv]
    ring
  -- amplitude equations on the open gap
  set Z : ℝ → ℂ := fun r => ((deriv (fun s => s ^ 2 * Ω s) r / r : ℝ) : ℂ) with hZ
  have Az : ∀ r ∈ Ioo R₁ R₂, σ * vθ r + Z r * u r = 0 := by
    intro r hr
    have h := hAzimuthal 0 0 r hr
    rw [dt uθ vθ huθ, F0 ur u hur] at h
    exact h
  have Ac : ∀ r ∈ Ioo R₁ R₂, u r / r + u' r + Complex.I * k * w r = 0 := by
    intro r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos r hr).ne'
    have h := hContinuity 0 0 r hr
    rw [drur r hr, dz uz w huz] at h
    rw [← h]
    field_simp
  have Ax : ∀ r ∈ Ioo R₁ R₂, σ * w r = -(Complex.I * k * P r) := by
    intro r hr
    have h := hAxial 0 0 r hr
    rw [dt uz w huz, dz p P hp] at h
    exact h
  have hP : ∀ r ∈ Ioo R₁ R₂, P r = -(σ / k ^ 2) * (u' r + u r / r) := by
    intro r hr
    have hkP : (k : ℂ) ^ 2 * P r = -(σ * (u' r + u r / r)) := by
      linear_combination σ * Ac r hr - (Complex.I * k) * Ax r hr +
        ((k : ℂ) ^ 2 * P r) * Complex.I_sq
    field_simp
    linear_combination hkP
  have dP : ∀ r ∈ Ioo R₁ R₂, deriv P r =
      -(σ / k ^ 2) * (u'' r + (u' r * r - u r * 1) / r ^ 2) := by
    intro r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos r hr).ne'
    have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    have hd : HasDerivAt (fun s : ℝ => -(σ / k ^ 2) * (u' s + u s / s))
        (-(σ / k ^ 2) * (u'' r + (u' r * r - u r * 1) / r ^ 2)) r :=
      ((hu' r hr).fun_add ((hu r hr).fun_div hid hr0)).const_mul _
    have hev : P =ᶠ[nhds r] fun s : ℝ => -(σ / k ^ 2) * (u' s + u s / s) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs => hP s hs
    exact (hd.congr_of_eventuallyEq hev).deriv
  intro r hr
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos r hr).ne'
  have h := hRadial 0 0 r hr
  rw [dt ur u hur, F0 uθ vθ huθ, dpr, dP r hr] at h
  set Y : ℂ := u'' r + (u' r * r - u r * 1) / r ^ 2 with hY
  set Q : ℂ := 2 * (Ω r : ℂ) * Z r with hQ
  have E : σ ^ 2 * u r + Q * u r - σ ^ 2 / k ^ 2 * Y = 0 := by
    rw [hQ]
    linear_combination σ * h + 2 * (Ω r : ℂ) * Az r hr
  have hX : u'' r + u' r / r - u r / r ^ 2 = Y := by
    rw [hY]; field_simp; ring
  have hYk : Y = k ^ 2 * u r + k ^ 2 / σ ^ 2 * Q * u r := by
    have hc : σ ^ 2 / (k : ℂ) ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hσ) (pow_ne_zero 2 hk0)
    apply mul_left_cancel₀ hc
    have e : σ ^ 2 / (k : ℂ) ^ 2 * (k ^ 2 * u r + k ^ 2 / σ ^ 2 * Q * u r) =
        σ ^ 2 * u r + Q * u r := by
      field_simp
    rw [e]
    linear_combination -E
  have hΦc : ((rayleighDiscriminant Ω r : ℝ) : ℂ) = Q := by
    rw [hQ, hZ, rayleighDiscriminant_eq_two_mul Ω r (hpos r hr).ne' (hΩ r hr)]
    push_cast
    ring
  rw [hΦc]
  linear_combination hX + hYk

/-- **Rayleigh's criterion for complex normal modes of the linearized Euler equations.** Between
coaxial cylinders with impermeable walls, if `(r²Ω)²` does not decrease outward, every nontrivial
axisymmetric complex normal mode `e^{σt} e^{ikz}` of the linearized inviscid Euler equations has
`Re σ = 0`: no such mode grows exponentially. -/
theorem rayleigh_complex_linearized_euler_stable (R₁ R₂ k : ℝ) (σ : ℂ)
    (Ω : ℝ → ℝ) (u u' u'' vθ w P : ℝ → ℂ) (ur uθ uz p : ℝ → ℝ → ℝ → ℂ)
    (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) (hk : k ≠ 0)
    (hΩ : ∀ r ∈ Ioo R₁ R₂, DifferentiableAt ℝ Ω r)
    (hu : ∀ r ∈ Icc R₁ R₂, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Icc R₁ R₂, HasDerivAt u' (u'' r) r)
    (hu''c : ContinuousOn u'' (Icc R₁ R₂))
    (hInner : u R₁ = 0) (hOuter : u R₂ = 0)
    (hur : ∀ t r z, ur t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * u r)
    (huθ : ∀ t r z, uθ t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * vθ r)
    (huz : ∀ t r z, uz t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * w r)
    (hp : ∀ t r z, p t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * P r)
    (hRadial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => ur s r z) t - 2 * (Ω r : ℂ) * uθ t r z =
        -deriv (fun s : ℝ => p t s z) r)
    (hAzimuthal : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => uθ s r z) t +
        ((deriv (fun s => s ^ 2 * Ω s) r / r : ℝ) : ℂ) * ur t r z = 0)
    (hAxial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => uz s r z) t = -deriv (fun s : ℝ => p t r s) z)
    (hContinuity : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => (s : ℂ) * ur t s z) r / r + deriv (fun s : ℝ => uz t r s) z = 0)
    (hRayleigh : ∀ r ∈ Icc R₁ R₂, 0 ≤ deriv (fun s => (s ^ 2 * Ω s) ^ 2) r)
    (hNontrivial : ∫ r in R₁..R₂, r * Complex.normSq (u r) ≠ 0) :
    σ.re = 0 := by
  by_cases hσ0 : σ = 0
  · rw [hσ0]; rfl
  have hMode := rayleigh_complex_mode_equation_of_linearized_euler R₁ R₂ k σ Ω u u' u'' vθ w P
    ur uθ uz p hR₁ hk hσ0 hΩ (fun r hr => hu r (Ioo_subset_Icc_self hr))
    (fun r hr => hu' r (Ioo_subset_Icc_self hr)) hur huθ huz hp hRadial hAzimuthal hAxial
    hContinuity
  obtain ⟨him, hre⟩ := rayleigh_complex_mode_sq_real_neg R₁ R₂ k σ u u' u'' Ω hR₁ hR hu hu'
    hu''c hInner hOuter hk hMode hRayleigh hNontrivial
  rw [pow_two, Complex.mul_im] at him
  rw [pow_two, Complex.mul_re] at hre
  have h2 : σ.re * σ.im = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h | h
  · exact h
  · rw [h] at hre; nlinarith [mul_self_nonneg σ.re]

-- ==== appended: R-FL61-PP03 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## Toward necessity: two milestones

The converse of Rayleigh's criterion (Rayleigh 1917; Synge 1933) says that if `(r²Ω)²`
decreases somewhere in the gap, some axisymmetric normal mode grows exponentially. In the
variational proof the steps are:

1. (`rayleigh_unstable_test_function`) where `d(r²Ω)²/dr < 0` at an interior point and `Φ` is
   continuous, a smooth amplitude vanishing at both walls makes `∫ r Φ u² < 0`, so the indefinite
   weight `−Φ` is positive on an admissible function;
2. (not formalized) the Sturm–Liouville problem `−D D_* u + k² u = λ (−Φ) u`, `u(R₁) = u(R₂) = 0`,
   then has a positive principal eigenvalue `λ = k²/σ²` with a nontrivial `C²` eigenfunction
   (minimizer of the Rayleigh quotient `∫ r((D_* u)² + k² u²) / ∫ r(−Φ) u²`);
3. (`rayleigh_growing_mode_of_mode_equation`) a solution of the radial equation with real `σ > 0`
   gives a solution of the linearized Euler equations of the real normal-mode form used in
   `rayleigh_mode_equation_of_linearized_euler`, with time factors `T = e^{σt}`, `S = e^{σt}/σ`:
   an exponentially growing mode. -/

/-- **Necessity, step 1: a destabilizing test amplitude.** If `Φ` is continuous on the gap and
`d(r²Ω)²/dr < 0` at an interior point `r₀`, a smooth amplitude `u` vanishing at both walls has
`∫ r Φ u² < 0`. -/
theorem rayleigh_unstable_test_function (R₁ R₂ r₀ : ℝ) (Ω : ℝ → ℝ) (hR₁ : 0 < R₁)
    (hr₀ : r₀ ∈ Ioo R₁ R₂)
    (hΦc : ContinuousOn (rayleighDiscriminant Ω) (Icc R₁ R₂))
    (hDecr : deriv (fun s => (s ^ 2 * Ω s) ^ 2) r₀ < 0) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ u R₁ = 0 ∧ u R₂ = 0 ∧
      ∫ r in R₁..R₂, r * rayleighDiscriminant Ω r * u r ^ 2 < 0 := by
  have hr₀pos : 0 < r₀ := hR₁.trans hr₀.1
  have hΦ₀ : rayleighDiscriminant Ω r₀ < 0 := div_neg_of_neg_of_pos hDecr (pow_pos hr₀pos 3)
  have hcont : ContinuousAt (rayleighDiscriminant Ω) r₀ :=
    hΦc.continuousAt (Icc_mem_nhds hr₀.1 hr₀.2)
  have hev : ∀ᶠ r in nhds r₀, rayleighDiscriminant Ω r < 0 ∧ r ∈ Ioo R₁ R₂ :=
    (hcont.eventually_lt_const hΦ₀).and (Ioo_mem_nhds hr₀.1 hr₀.2)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let b : ContDiffBump r₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hout : ∀ y, y ∉ Ioo R₁ R₂ → b y = 0 := by
    intro y hy
    refine b.zero_of_le_dist ?_
    by_contra hlt
    exact hy (hball (not_le.mp hlt)).2
  refine ⟨b, b.contDiff, hout R₁ (fun h => lt_irrefl _ h.1),
    hout R₂ (fun h => lt_irrefl _ h.2), ?_⟩
  have hR : R₁ < R₂ := hr₀.1.trans hr₀.2
  have hfc : ContinuousOn (fun r => r * rayleighDiscriminant Ω r * b r ^ 2) (Icc R₁ R₂) :=
    (continuousOn_id.mul hΦc).mul (b.continuous.continuousOn.pow 2)
  have h := integral_lt_integral_of_continuousOn_of_le_of_exists_lt hR hfc
    (continuousOn_const (c := (0 : ℝ))) (fun x hx => ?_) ⟨r₀, Ioo_subset_Icc_self hr₀, ?_⟩
  · simpa using h
  · by_cases hx' : dist x r₀ < ε
    · have hneg := (hball hx').1
      have hxpos : 0 ≤ x := (hR₁.trans hx.1).le
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hxpos hneg.le)
        (sq_nonneg _)
    · rw [b.zero_of_le_dist (not_lt.mp hx')]
      simp
  · have h1 : b r₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hε).le)
    rw [h1]
    simpa using mul_neg_of_pos_of_neg hr₀pos hΦ₀

/-- **Necessity, step 3: a growing mode of the radial equation is a growing solution of the
linearized Euler equations.** If `u` solves the radial equation with real `σ > 0` on the open
gap, the fields `u_r = e^{σt} cos(kz) u`, `u_θ = (e^{σt}/σ) cos(kz) v_θ`,
`u_z = e^{σt} sin(kz) w`, `p = (e^{σt}/σ) cos(kz) P` with `v_θ = −Z u`, `w = −D_* u / k`,
`P = −(σ²/k²) D_* u` solve the linearized axisymmetric inviscid Euler equations there. -/
theorem rayleigh_growing_mode_of_mode_equation (R₁ R₂ k σ : ℝ) (Ω u u' u'' : ℝ → ℝ)
    (hR₁ : 0 < R₁) (hk : k ≠ 0) (hσ : 0 < σ)
    (hΩ : ∀ r ∈ Ioo R₁ R₂, DifferentiableAt ℝ Ω r)
    (hu : ∀ r ∈ Ioo R₁ R₂, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Ioo R₁ R₂, HasDerivAt u' (u'' r) r)
    (hMode : ∀ r ∈ Ioo R₁ R₂, u'' r + u' r / r - u r / r ^ 2 - k ^ 2 * u r =
      k ^ 2 / σ ^ 2 * rayleighDiscriminant Ω r * u r) :
    ∃ (vθ w P : ℝ → ℝ) (ur uθ uz p : ℝ → ℝ → ℝ → ℝ),
      (∀ t r z, ur t r z = Real.exp (σ * t) * Real.cos (k * z) * u r) ∧
      (∀ t r z, uθ t r z = Real.exp (σ * t) / σ * Real.cos (k * z) * vθ r) ∧
      (∀ t r z, uz t r z = Real.exp (σ * t) * Real.sin (k * z) * w r) ∧
      (∀ t r z, p t r z = Real.exp (σ * t) / σ * Real.cos (k * z) * P r) ∧
      (∀ t z, ∀ r ∈ Ioo R₁ R₂,
        deriv (fun s => ur s r z) t - 2 * Ω r * uθ t r z = -deriv (fun s => p t s z) r) ∧
      (∀ t z, ∀ r ∈ Ioo R₁ R₂,
        deriv (fun s => uθ s r z) t + deriv (fun s => s ^ 2 * Ω s) r / r * ur t r z = 0) ∧
      (∀ t z, ∀ r ∈ Ioo R₁ R₂,
        deriv (fun s => uz s r z) t = -deriv (fun s => p t r s) z) ∧
      (∀ t z, ∀ r ∈ Ioo R₁ R₂,
        deriv (fun s => s * ur t s z) r / r + deriv (fun s => uz t r s) z = 0) := by
  have hpos : ∀ r ∈ Ioo R₁ R₂, 0 < r := fun r hr => hR₁.trans hr.1
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hexp : ∀ t, HasDerivAt (fun s => Real.exp (σ * s)) (σ * Real.exp (σ * t)) t := fun t =>
    (((hasDerivAt_id' (x := t)).const_mul σ).exp).congr_deriv (by ring)
  refine ⟨fun r => -(deriv (fun s => s ^ 2 * Ω s) r / r) * u r,
    fun r => -(u' r + u r / r) / k, fun r => -(σ ^ 2 / k ^ 2) * (u' r + u r / r),
    fun t r z => Real.exp (σ * t) * Real.cos (k * z) * u r,
    fun t r z => Real.exp (σ * t) / σ * Real.cos (k * z) *
      (-(deriv (fun s => s ^ 2 * Ω s) r / r) * u r),
    fun t r z => Real.exp (σ * t) * Real.sin (k * z) * (-(u' r + u r / r) / k),
    fun t r z => Real.exp (σ * t) / σ * Real.cos (k * z) *
      (-(σ ^ 2 / k ^ 2) * (u' r + u r / r)),
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro t z r hr
    have hr0 : r ≠ 0 := (hpos r hr).ne'
    have h1 : HasDerivAt (fun s => Real.exp (σ * s) * Real.cos (k * z) * u r)
        (σ * Real.exp (σ * t) * Real.cos (k * z) * u r) t :=
      ((hexp t).mul_const _).mul_const _
    have hP : HasDerivAt (fun s => -(σ ^ 2 / k ^ 2) * (u' s + u s / s))
        (-(σ ^ 2 / k ^ 2) * (u'' r + (u' r * r - u r * 1) / r ^ 2)) r :=
      ((hu' r hr).fun_add ((hu r hr).fun_div (hasDerivAt_id' (x := r)) hr0)).const_mul _
    have e : (fun s => Real.exp (σ * t) / σ * Real.cos (k * z) *
        (-(σ ^ 2 / k ^ 2) * (u' s + u s / s))) =
        fun s => (Real.exp (σ * t) / σ * Real.cos (k * z)) *
          (-(σ ^ 2 / k ^ 2) * (u' s + u s / s)) := rfl
    rw [h1.deriv, e, deriv_const_mul_field, hP.deriv]
    have hY : u'' r + (u' r * r - u r * 1) / r ^ 2 = k ^ 2 * u r +
        k ^ 2 / σ ^ 2 * (2 * Ω r * (deriv (fun s => s ^ 2 * Ω s) r / r)) * u r := by
      rw [← rayleighDiscriminant_eq_two_mul Ω r hr0 (hΩ r hr)]
      have hm := hMode r hr
      have eX : u'' r + (u' r * r - u r * 1) / r ^ 2 = u'' r + u' r / r - u r / r ^ 2 := by
        field_simp; ring
      rw [eX]; linarith
    rw [hY]
    field_simp
    ring
  · intro t z r _
    have h1 : HasDerivAt (fun s => Real.exp (σ * s) / σ * Real.cos (k * z) *
        (-(deriv (fun s => s ^ 2 * Ω s) r / r) * u r))
        (σ * Real.exp (σ * t) / σ * Real.cos (k * z) *
          (-(deriv (fun s => s ^ 2 * Ω s) r / r) * u r)) t :=
      (((hexp t).div_const σ).mul_const _).mul_const _
    rw [h1.deriv]
    field_simp
    ring
  · intro t z r _
    have h1 : HasDerivAt (fun s => Real.exp (σ * s) * Real.sin (k * z) * (-(u' r + u r / r) / k))
        (σ * Real.exp (σ * t) * Real.sin (k * z) * (-(u' r + u r / r) / k)) t :=
      ((hexp t).mul_const _).mul_const _
    have h2 : HasDerivAt (fun s => Real.exp (σ * t) / σ * Real.cos (k * s) *
        (-(σ ^ 2 / k ^ 2) * (u' r + u r / r)))
        (Real.exp (σ * t) / σ * (-Real.sin (k * z) * (k * 1)) *
          (-(σ ^ 2 / k ^ 2) * (u' r + u r / r))) z :=
      ((((hasDerivAt_id' (x := z)).const_mul k).cos).const_mul _).mul_const _
    rw [h1.deriv, h2.deriv]
    field_simp
  · intro t z r hr
    have hr0 : r ≠ 0 := (hpos r hr).ne'
    have h1 : HasDerivAt (fun s => s * (Real.exp (σ * t) * Real.cos (k * z) * u s))
        (1 * (Real.exp (σ * t) * Real.cos (k * z) * u r) +
          r * (Real.exp (σ * t) * Real.cos (k * z) * u' r)) r :=
      (hasDerivAt_id' (x := r)).fun_mul ((hu r hr).const_mul _)
    have h2 : HasDerivAt (fun s => Real.exp (σ * t) * Real.sin (k * s) * (-(u' r + u r / r) / k))
        (Real.exp (σ * t) * (Real.cos (k * z) * (k * 1)) * (-(u' r + u r / r) / k)) z :=
      ((((hasDerivAt_id' (x := z)).const_mul k).sin).const_mul _).mul_const _
    rw [h1.deriv, h2.deriv]
    field_simp
    ring

end Coelestis.ContinuumMechanics
