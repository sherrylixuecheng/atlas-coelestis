import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.SqrtDeriv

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

section Westergaard

/-!
## EA-15.6–EA-15.10 · Westergaard stress function of a Griffith crack (proof)

Proofs of the statements in `CoelestisStatements/Elasticity/CrackClosure.lean`, under the
same names. Catalogue ids EA-15.6–EA-15.10.

**Theory.** Westergaard's complex stress function for a straight crack `[-a, a]` on the `x`-axis of
an infinite plate under remote equibiaxial tension `σ` (Mode I) is
`Z(z) = σ z / √(z² − a²)`. In the Westergaard representation the stresses are
`σ_xx = Re Z − y Im Z'`, `σ_yy = Re Z + y Im Z'`, `σ_xy = −y Re Z'`, so on the line `y = 0` they
reduce to `σ_yy = Re Z` and `σ_xy = 0`. This section proves, for this particular `Z`, the facts that
make it the Griffith-crack solution on the crack line:

* the root squares to `z² − a²` (`westergaardRoot_sq`);
* `Z` is complex-differentiable everywhere off the closed segment `[-a, a]`
  (`westergaardRoot_differentiableAt`, `westergaardZ_differentiableAt`);
* the crack faces are traction-free: `Re Z(x) = 0` for `−a < x < a` (`westergaard_crack_faces`);
* ahead of the tip `Z` is real, `Z(x) = σ x / (√(x − a) √(x + a))` (`westergaardZ_ahead`);
* the far field on the crack line is the applied stress: `Re Z(x) → σ` as `x → ∞`
  (`westergaard_farField`);
* the Mode I stress intensity factor is `K_I = σ √(π a)`:
  `√(2 π (x − a)) · Re Z(x) → σ √(π a)` as `x → a⁺` (`westergaard_stressIntensity`).

**Branch (owner decision).** `√(z² − a²)` is taken as the product of principal square roots
`√(z − a) · √(z + a)` (`Complex.sqrt`, Mathlib's principal branch `z ^ (1/2)` with cut on the
negative real axis). The two cuts `(−∞, a]` and `(−∞, −a]` overlap on `(−∞, −a]`, where the two
sign jumps cancel, so the product is holomorphic off `[−a, a]` only; it behaves like `z` at
infinity and is `i √(a² − x²)` on the upper side of the crack (and at points of the segment
itself, by Mathlib's convention `arg (−r) = π`).

**Setting and assumptions.** Linear elastic, isotropic plane problem, infinite plate, crack
half-length `a > 0` (`ha`), remote equibiaxial stress `σ` (any real). The stress formulas in terms
of `Z` are the standard Westergaard representation and are used only to interpret `Re Z` on
`y = 0`; they are not derived here.

**Not covered.** Derivation of the Westergaard representation from equilibrium and compatibility
(Airy function `Φ = Re Z₂ + y Im Z₁` with `Z₂' = Z₁`, `Z₁' = Z`);
the full-field stresses and displacements off the crack line and the crack-opening
displacement; the far field away from the real axis; uniqueness of the solution; the Williams
expansion and higher-order terms; Mode II/III, uniaxial loading (the `−σ` T-stress correction),
finite geometries. Irwin's energy release rate from `K_I` is EA-15.1–EA-15.5 above, which takes
the near-tip fields as model inputs; this section supplies `K_I = σ √(π a)` for the Griffith crack.

**Sources (pending verification).** H. M. Westergaard, "Bearing pressures and cracks",
J. Appl. Mech. (1939); G. R. Irwin, "Analysis of stresses and strains near the end of a crack
traversing a plate", J. Appl. Mech. (1957); T. L. Anderson, *Fracture Mechanics*, ch. 2.

**Proof sketch.** `(√w)² = w` is `Complex.cpow_ofNat_inv_pow`. For real arguments the principal
roots are `Complex.sqrt_of_nonneg` and `Complex.sqrt_neg_of_nonneg`. Off the real segment, if
`z ∓ a` both lie in the slit plane, Mathlib's `Complex.differentiableAt_sqrt` applies; on the open
half-plane `Re z < −a` both factors pick up the same factor `±i` from
`Complex.sqrt_eq_real_add_ite`, so the product equals `−√(a − z) √(−a − z)`, which is
differentiable there. The limits are continuity of `x ↦ σ x √(2π) / √(x + a)` at `a` and of
`t ↦ σ / √(1 − t)` at `0`.
-/

open Complex Filter Topology
open scoped ComplexOrder Real

/-- The Westergaard root `√(z² − a²)` with the branch **`√(z − a) · √(z + a)`**: the product of
two principal square roots (`Complex.sqrt`), holomorphic off the segment `[−a, a]` only. -/
noncomputable def westergaardRoot (a : ℝ) (z : ℂ) : ℂ :=
  Complex.sqrt (z - a) * Complex.sqrt (z + a)

/-- Westergaard's stress function of a crack `[−a, a]` under remote equibiaxial stress `σ`:
`Z(z) = σ z / (√(z − a) √(z + a))`, with the branch of `westergaardRoot`. -/
noncomputable def westergaardZ (σ a : ℝ) (z : ℂ) : ℂ :=
  (σ : ℂ) * z / westergaardRoot a z

private lemma csqrt_sq (w : ℂ) : (Complex.sqrt w) ^ 2 = w := by
  show (w ^ (2⁻¹ : ℂ)) ^ 2 = w
  exact Complex.cpow_ofNat_inv_pow w 2

private lemma csqrt_ne_zero {w : ℂ} (hw : w ≠ 0) : Complex.sqrt w ≠ 0 := by
  intro h
  have h2 := csqrt_sq w
  rw [h, zero_pow two_ne_zero] at h2
  exact hw h2.symm

private lemma csqrt_ofReal {x : ℝ} (hx : 0 ≤ x) : Complex.sqrt (x : ℂ) = (√x : ℂ) := by
  rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.2 hx), Complex.ofReal_re]

/-- Left of the origin the principal root is `±i` times the principal root of `−w`, the sign
being that of `Im w` (with `+` on the cut). -/
private lemma csqrt_eq_ite_mul_csqrt_neg {w : ℂ} (hw : w.re < 0) :
    Complex.sqrt w = (if 0 ≤ w.im then I else -I) * Complex.sqrt (-w) := by
  rw [Complex.sqrt_eq_real_add_ite (a := w), Complex.sqrt_eq_real_add_ite (a := -w),
    Complex.neg_re, Complex.neg_im, norm_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  rcases lt_trichotomy w.im 0 with h | h | h
  · rw [if_neg (not_le.2 h), if_neg (not_le.2 h), if_pos (by linarith : (0 : ℝ) ≤ -w.im)]
    linear_combination ((√((‖w‖ + w.re) / 2) : ℝ) : ℂ) * I_sq
  · have hn : ‖w‖ = -w.re := by rw [← Complex.abs_re_eq_norm.2 h, abs_of_neg hw]
    have hB : √((‖w‖ + w.re) / 2) = 0 := by rw [hn]; simp
    rw [if_pos h.ge, if_pos h.ge, if_pos (by linarith : (0 : ℝ) ≤ -w.im), hB]
    simp only [Complex.ofReal_zero]
    ring
  · rw [if_pos h.le, if_pos h.le, if_neg (not_le.2 (by linarith : -w.im < (0 : ℝ)))]
    linear_combination ((√((‖w‖ + w.re) / 2) : ℝ) : ℂ) * I_sq

/-- On the half-plane `Re w < −a` the Westergaard root is `−√(a − w) √(−a − w)`. -/
private lemma westergaardRoot_left {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : w.re < -a) :
    westergaardRoot a w = -(Complex.sqrt (a - w) * Complex.sqrt (-a - w)) := by
  rw [westergaardRoot,
    csqrt_eq_ite_mul_csqrt_neg (w := w - a)
      (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith),
    csqrt_eq_ite_mul_csqrt_neg (w := w + a)
      (by simp only [Complex.add_re, Complex.ofReal_re]; linarith),
    show -(w - (a : ℂ)) = a - w by ring, show -(w + (a : ℂ)) = -a - w by ring]
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, sub_zero, add_zero]
  split_ifs <;> linear_combination (Complex.sqrt (a - w) * Complex.sqrt (-a - w)) * I_sq

private lemma westergaardRoot_differentiableAt_of_mem {a : ℝ} {z : ℂ} (h1 : z - a ∈ slitPlane)
    (h2 : z + a ∈ slitPlane) : DifferentiableAt ℂ (westergaardRoot a) z := by
  show DifferentiableAt ℂ (fun w => Complex.sqrt (w - a) * Complex.sqrt (w + a)) z
  exact ((Complex.differentiableAt_sqrt h1).comp z (differentiableAt_id.sub_const (a : ℂ))).fun_mul
    ((Complex.differentiableAt_sqrt h2).comp z (differentiableAt_id.add_const (a : ℂ)))

/-- **The root squares to `z² − a²`.** -/
theorem westergaardRoot_sq (a : ℝ) (z : ℂ) : (westergaardRoot a z) ^ 2 = z ^ 2 - (a : ℂ) ^ 2 := by
  rw [westergaardRoot, mul_pow, csqrt_sq, csqrt_sq]
  ring

/-- The root vanishes only at the crack tips `z = ±a`. -/
theorem westergaardRoot_ne_zero {a : ℝ} {z : ℂ} (hza : z ≠ a) (hzb : z ≠ -a) :
    westergaardRoot a z ≠ 0 := by
  rw [westergaardRoot]
  refine mul_ne_zero (csqrt_ne_zero (sub_ne_zero.2 hza)) (csqrt_ne_zero ?_)
  rwa [ne_eq, add_eq_zero_iff_eq_neg]

/-- **Branch cut on `[−a, a]` only.** The Westergaard root is complex-differentiable at every
point off the closed segment `[−a, a]` of the real axis. -/
theorem westergaardRoot_differentiableAt {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z.im ≠ 0 ∨ a < z.re ∨ z.re < -a) : DifferentiableAt ℂ (westergaardRoot a) z := by
  rcases hz with h | h | h
  · refine westergaardRoot_differentiableAt_of_mem (mem_slitPlane_iff.2 (Or.inr ?_))
      (mem_slitPlane_iff.2 (Or.inr ?_))
    · simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using h
    · simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using h
  · refine westergaardRoot_differentiableAt_of_mem (mem_slitPlane_iff.2 (Or.inl ?_))
      (mem_slitPlane_iff.2 (Or.inl ?_))
    · simp only [Complex.sub_re, Complex.ofReal_re]; linarith
    · simp only [Complex.add_re, Complex.ofReal_re]; linarith
  · have hmem : {w : ℂ | w.re < -a} ∈ 𝓝 z :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds h
    have heq : westergaardRoot a =ᶠ[𝓝 z]
        fun w => -(Complex.sqrt (a - w) * Complex.sqrt (-a - w)) := by
      filter_upwards [hmem] with w hw
      exact westergaardRoot_left ha hw
    have h1 : (a : ℂ) - z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by
      simp only [Complex.sub_re, Complex.ofReal_re]; linarith))
    have h2 : -(a : ℂ) - z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]; linarith))
    have hd : DifferentiableAt ℂ (fun w => -(Complex.sqrt (a - w) * Complex.sqrt (-a - w))) z :=
      (((Complex.differentiableAt_sqrt h1).comp z (differentiableAt_id.const_sub (a : ℂ))).fun_mul
        ((Complex.differentiableAt_sqrt h2).comp z
          (differentiableAt_id.const_sub (-(a : ℂ))))).fun_neg
    exact hd.congr_of_eventuallyEq heq

/-- **`Z` is holomorphic off the crack.** -/
theorem westergaardZ_differentiableAt (σ : ℝ) {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z.im ≠ 0 ∨ a < z.re ∨ z.re < -a) : DifferentiableAt ℂ (westergaardZ σ a) z := by
  have hza : z ≠ a := by
    rintro rfl
    rcases hz with h | h | h <;> simp at h <;> linarith
  have hzb : z ≠ -a := by
    rintro rfl
    rcases hz with h | h | h <;> simp at h <;> linarith
  show DifferentiableAt ℂ (fun w => (σ : ℂ) * w / westergaardRoot a w) z
  exact ((differentiableAt_const (σ : ℂ)).fun_mul differentiableAt_id).fun_div
    (westergaardRoot_differentiableAt ha hz) (westergaardRoot_ne_zero hza hzb)

/-- On the crack line ahead of the tip the root is real and positive. -/
theorem westergaardRoot_ahead {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    westergaardRoot a x = ((√(x - a) * √(x + a) : ℝ) : ℂ) := by
  have h1 : (x : ℂ) - a = ((x - a : ℝ) : ℂ) := by push_cast; ring
  have h2 : (x : ℂ) + a = ((x + a : ℝ) : ℂ) := by push_cast; ring
  rw [westergaardRoot, h1, h2, csqrt_ofReal (x := x - a) (by linarith),
    csqrt_ofReal (x := x + a) (by linarith), Complex.ofReal_mul]

/-- On the crack faces the root is `i √(a² − x²)` (upper-side value of the branch). -/
theorem westergaardRoot_crack {a x : ℝ} (hxl : -a < x) (hxr : x < a) :
    westergaardRoot a x = ((√(a - x) * √(x + a) : ℝ) : ℂ) * I := by
  have h1 : (x : ℂ) - a = -((a - x : ℝ) : ℂ) := by push_cast; ring
  have h2 : (x : ℂ) + a = ((x + a : ℝ) : ℂ) := by push_cast; ring
  rw [westergaardRoot, h1, h2,
    Complex.sqrt_neg_of_nonneg (Complex.zero_le_real.2 (by linarith : (0 : ℝ) ≤ a - x)),
    csqrt_ofReal (x := a - x) (by linarith), csqrt_ofReal (x := x + a) (by linarith),
    Complex.ofReal_mul]
  ring

/-- **Ahead of the tip** `Z` is real: `Z(x) = σ x / (√(x − a) √(x + a))` for `x > a`. -/
theorem westergaardZ_ahead (σ : ℝ) {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    westergaardZ σ a x = ((σ * x / (√(x - a) * √(x + a)) : ℝ) : ℂ) := by
  rw [westergaardZ, westergaardRoot_ahead ha hx]
  push_cast <;> ring

/-- **Traction-free crack faces.** On the crack line `σ_yy = Re Z`, and it vanishes on the open
crack `−a < x < a`. -/
theorem westergaard_crack_faces (σ : ℝ) {a x : ℝ} (hxl : -a < x) (hxr : x < a) :
    (westergaardZ σ a x).re = 0 := by
  rw [westergaardZ, westergaardRoot_crack hxl hxr]
  simp [Complex.div_re]

/-- **Far field.** Along the crack line `σ_yy = Re Z(x) → σ` as `x → ∞`. -/
theorem westergaard_farField (σ : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => (westergaardZ σ a x).re) atTop (𝓝 σ) := by
  have h0 : Tendsto (fun x : ℝ => a ^ 2 / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have hnum : ContinuousAt (fun _ : ℝ => σ) 0 := continuousAt_const
  have hden : ContinuousAt (fun t : ℝ => √(1 - t)) 0 := by fun_prop
  have hc : ContinuousAt (fun t : ℝ => σ / √(1 - t)) 0 :=
    ContinuousAt.div₀ (f := fun _ : ℝ => σ) (g := fun t : ℝ => √(1 - t)) hnum hden (by simp)
  have hlim : Tendsto (fun x : ℝ => σ / √(1 - a ^ 2 / x ^ 2)) atTop (𝓝 σ) := by
    have h := hc.tendsto.comp h0
    simpa [Function.comp_def] using h
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop a] with x hx
  have hxpos : 0 < x := by linarith
  show σ / √(1 - a ^ 2 / x ^ 2) = (westergaardZ σ a x).re
  have hq : (x - a) * (x + a) = x ^ 2 * (1 - a ^ 2 / x ^ 2) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ (a ^ 2) (pow_ne_zero 2 hxpos.ne')]
    ring
  rw [westergaardZ_ahead σ ha hx, Complex.ofReal_re, ← Real.sqrt_mul (by linarith : 0 ≤ x - a),
    hq, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hxpos.le, mul_comm x,
    mul_div_mul_right _ _ hxpos.ne']

/-- **Mode I stress intensity factor** `K_I = σ √(π a)`: along the crack line ahead of the tip,
`√(2 π (x − a)) · σ_yy(x) → σ √(π a)` as `x → a⁺`. -/
theorem westergaard_stressIntensity (σ : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => √(2 * π * (x - a)) * (westergaardZ σ a x).re) (𝓝[>] a)
      (𝓝 (σ * √(π * a))) := by
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hs2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hval : σ * a * √(2 * π) / √(a + a) = σ * √(π * a) := by
    have e1 : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
    have e2 : √(a + a) = √2 * √a := by
      rw [show a + a = 2 * a by ring]
      exact Real.sqrt_mul (by norm_num) a
    have e3 : √(π * a) = √π * √a := Real.sqrt_mul Real.pi_pos.le a
    have e4 : √a * √a = a := Real.mul_self_sqrt ha.le
    rw [e1, e2, e3, div_eq_iff (mul_pos hs2 hsa).ne']
    linear_combination (-(σ * √2 * √π)) * e4
  have hnum : ContinuousAt (fun x : ℝ => σ * x * √(2 * π)) a := by fun_prop
  have hden : ContinuousAt (fun x : ℝ => √(x + a)) a := by fun_prop
  have hne : √(a + a) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hg : ContinuousAt (fun x : ℝ => σ * x * √(2 * π) / √(x + a)) a :=
    ContinuousAt.div₀ (f := fun x : ℝ => σ * x * √(2 * π)) (g := fun x : ℝ => √(x + a))
      hnum hden hne
  have hlim : Tendsto (fun x : ℝ => σ * x * √(2 * π) / √(x + a)) (𝓝[>] a)
      (𝓝 (σ * √(π * a))) := by
    rw [← hval]
    exact hg.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : a < x := hx
  have h1 : 0 < √(x - a) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < √(x + a) := Real.sqrt_pos.2 (by linarith)
  show σ * x * √(2 * π) / √(x + a) = √(2 * π * (x - a)) * (westergaardZ σ a x).re
  rw [westergaardZ_ahead σ ha hx', Complex.ofReal_re,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) (x - a)]
  rw [eq_comm, ← mul_div_assoc, div_eq_div_iff (mul_pos h1 h2).ne' h2.ne']
  ring

end Westergaard

end Coelestis.Elasticity
