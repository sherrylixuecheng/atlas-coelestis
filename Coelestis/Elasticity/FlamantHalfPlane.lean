import Mathlib

/-!
# Flamant solution: line load on an elastic half-plane

**Theory.** A line load of magnitude `P` per unit length, pressing normally on the boundary of an
isotropic linear-elastic half-plane, produces the purely radial stress field of Flamant
(1892, building on Boussinesq 1885). With `x` along the surface, `y > 0` pointing into the solid
and the load at the origin, and `r² = x² + y²`,

  `σ_xx = −(2P/π) x² y / r⁴`,  `σ_yy = −(2P/π) y³ / r⁴`,  `σ_xy = −(2P/π) x y² / r⁴`

(polar form `σ_rr = −2P cos θ / (π r)`, `σ_θθ = σ_rθ = 0`, `θ` measured from the inward normal).

**Results.**
* `flamant_equilibrium_x`, `flamant_equilibrium_y`: both plane equilibrium equations without body
  force, `∂σ_xx/∂x + ∂σ_xy/∂y = 0` and `∂σ_xy/∂x + ∂σ_yy/∂y = 0`, at every point `(x, y) ≠ 0`.
* `flamant_radial_rank_one`: `σ_xx σ_yy = σ_xy²`, i.e. the stress tensor has rank one (purely
  radial stress).
* `flamant_traction_free_normal`, `flamant_traction_free_shear`: for every `x ≠ 0` the surface
  tractions `σ_yy` and `σ_xy` tend to `0` as `y → 0⁺` (traction-free boundary away from the load).
* `flamant_normal_load_balance`: for every depth `h > 0`, `∫ σ_yy(x, h) dx = −P` over the whole
  line (the vertical force transmitted across `y = h` balances the applied load).
* `flamant_shear_load_balance`: `∫ σ_xy(x, h) dx = 0` (no net tangential force).

**Setting and assumptions.** Two-dimensional (plane strain or plane stress; the stress field is
the same), homogeneous isotropic linear elasticity, concentrated normal line load `P` at the
origin, no body force. The stresses are written directly; equilibrium is checked pointwise by
differentiating the closed forms (partial derivatives are `deriv` of the one-variable sections).
Physically `P > 0` is compressive; the identities hold for every real `P`.

Version: the Cartesian closed-form Flamant field for a normal line load. The Airy-function
derivation (`φ = −(P/π) x arctan(x/y)`) and compatibility via EA-57 are not used here: EA-57's
`airy_equilibrium` needs a `C³` function on the whole plane, while the Flamant field is singular
at the load point, so equilibrium is verified directly on `r ≠ 0`.

**Not covered.** Compatibility / existence of a displacement field (displacements are
logarithmic and defined up to a rigid motion); tangential line loads and distributed loads;
the three-dimensional Boussinesq point load (separate entry); uniqueness of the half-plane
solution.

Proof sketch: each stress is `c · N / (x² + y²)²` with a monomial `N`; a single quotient-rule
lemma gives every partial derivative and the sums cancel by `ring`. The surface limits follow by
continuity at `(x, 0)` with `x ≠ 0`. For the load balance, `σ_yy(x, h) = (k/h) g(x/h)` with
`g(u) = ((1 + u²)²)⁻¹`, whose integral `π/2` comes from the antiderivative
`(u/(1 + u²) + arctan u)/2`; the shear integral vanishes by oddness.

Sources (pending verification): Flamant, C. R. Acad. Sci. Paris 114 (1892); Boussinesq (1885).
Catalogue id: EA-64 (related to EA-57, gap audit F row 74). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Real Filter Topology MeasureTheory

/-- Flamant normal stress `σ_xx = −(2P/π) x² y / (x² + y²)²`. -/
noncomputable def flamantSigmaXX (P x y : ℝ) : ℝ :=
  -(2 * P / π) * (x ^ 2 * y) / (x ^ 2 + y ^ 2) ^ 2

/-- Flamant normal stress `σ_yy = −(2P/π) y³ / (x² + y²)²`. -/
noncomputable def flamantSigmaYY (P x y : ℝ) : ℝ :=
  -(2 * P / π) * y ^ 3 / (x ^ 2 + y ^ 2) ^ 2

/-- Flamant shear stress `σ_xy = −(2P/π) x y² / (x² + y²)²`. -/
noncomputable def flamantSigmaXY (P x y : ℝ) : ℝ :=
  -(2 * P / π) * (x * y ^ 2) / (x ^ 2 + y ^ 2) ^ 2

/-- Quotient rule for `c · N(s) / D(s)²`. -/
private lemma hasDerivAt_quot_sq {N D : ℝ → ℝ} {N' D' t : ℝ} (c : ℝ) (hN : HasDerivAt N N' t)
    (hD : HasDerivAt D D' t) (hD0 : D t ≠ 0) :
    HasDerivAt (fun s => c * N s / D s ^ 2)
      ((c * N' * D t - 2 * c * N t * D') / D t ^ 3) t := by
  have h := (hN.const_mul c).fun_div (hD.fun_pow 2) (pow_ne_zero 2 hD0)
  refine h.congr_deriv ?_
  have h3 : D t ^ 3 ≠ 0 := pow_ne_zero 3 hD0
  have h4 : (D t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hD0)
  rw [div_eq_div_iff h4 h3]
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  ring

/-- **Horizontal equilibrium.** `∂σ_xx/∂x + ∂σ_xy/∂y = 0` away from the load point. -/
theorem flamant_equilibrium_x (P x y : ℝ) (hr : x ^ 2 + y ^ 2 ≠ 0) :
    deriv (fun s => flamantSigmaXX P s y) x + deriv (fun s => flamantSigmaXY P x s) y = 0 := by
  have hNx : HasDerivAt (fun s : ℝ => s ^ 2 * y) (2 * x * y) x := by
    simpa using (hasDerivAt_pow 2 x).mul_const y
  have hDx : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have hNy : HasDerivAt (fun s : ℝ => x * s ^ 2) (x * (2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_mul x
  have hDy : HasDerivAt (fun s : ℝ => x ^ 2 + s ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have hXX : HasDerivAt (fun s => flamantSigmaXX P s y) _ x :=
    hasDerivAt_quot_sq (-(2 * P / π)) hNx hDx hr
  have hXY : HasDerivAt (fun s => flamantSigmaXY P x s) _ y :=
    hasDerivAt_quot_sq (-(2 * P / π)) hNy hDy hr
  rw [hXX.deriv, hXY.deriv, ← add_div, div_eq_zero_iff]
  left
  ring

/-- **Vertical equilibrium.** `∂σ_xy/∂x + ∂σ_yy/∂y = 0` away from the load point. -/
theorem flamant_equilibrium_y (P x y : ℝ) (hr : x ^ 2 + y ^ 2 ≠ 0) :
    deriv (fun s => flamantSigmaXY P s y) x + deriv (fun s => flamantSigmaYY P x s) y = 0 := by
  have hNx : HasDerivAt (fun s : ℝ => s * y ^ 2) (y ^ 2) x := by
    simpa using (hasDerivAt_id' x).mul_const (y ^ 2)
  have hDx : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have hNy : HasDerivAt (fun s : ℝ => s ^ 3) (3 * y ^ 2) y := by
    simpa using hasDerivAt_pow 3 y
  have hDy : HasDerivAt (fun s : ℝ => x ^ 2 + s ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have hXY : HasDerivAt (fun s => flamantSigmaXY P s y) _ x :=
    hasDerivAt_quot_sq (-(2 * P / π)) hNx hDx hr
  have hYY : HasDerivAt (fun s => flamantSigmaYY P x s) _ y :=
    hasDerivAt_quot_sq (-(2 * P / π)) hNy hDy hr
  rw [hXY.deriv, hYY.deriv, ← add_div, div_eq_zero_iff]
  left
  ring

/-- **Purely radial stress.** The Flamant stress tensor has rank one: `σ_xx σ_yy = σ_xy²`. -/
theorem flamant_radial_rank_one (P x y : ℝ) :
    flamantSigmaXX P x y * flamantSigmaYY P x y = flamantSigmaXY P x y ^ 2 := by
  unfold flamantSigmaXX flamantSigmaYY flamantSigmaXY
  ring

/-- **Traction-free surface (normal component).** For `x ≠ 0`, `σ_yy(x, y) → 0` as `y → 0⁺`. -/
theorem flamant_traction_free_normal (P x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun y => flamantSigmaYY P x y) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun y => flamantSigmaYY P x y) 0 := by
    show ContinuousAt (fun y : ℝ => -(2 * P / π) * y ^ 3 / (x ^ 2 + y ^ 2) ^ 2) 0
    have hx2 : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx))
    have hden : (x ^ 2 + (0 : ℝ) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (by nlinarith [hx2]))
    have hnum : ContinuousAt (fun y : ℝ => -(2 * P / π) * y ^ 3) 0 := by fun_prop
    have hdenc : ContinuousAt (fun y : ℝ => (x ^ 2 + y ^ 2) ^ 2) 0 := by fun_prop
    exact ContinuousAt.div (f := fun y : ℝ => -(2 * P / π) * y ^ 3)
      (g := fun y : ℝ => (x ^ 2 + y ^ 2) ^ 2) hnum hdenc hden
  have h0 : flamantSigmaYY P x 0 = 0 := by simp [flamantSigmaYY]
  simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **Traction-free surface (shear component).** For `x ≠ 0`, `σ_xy(x, y) → 0` as `y → 0⁺`. -/
theorem flamant_traction_free_shear (P x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun y => flamantSigmaXY P x y) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun y => flamantSigmaXY P x y) 0 := by
    show ContinuousAt (fun y : ℝ => -(2 * P / π) * (x * y ^ 2) / (x ^ 2 + y ^ 2) ^ 2) 0
    have hx2 : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx))
    have hden : (x ^ 2 + (0 : ℝ) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (by nlinarith [hx2]))
    have hnum : ContinuousAt (fun y : ℝ => -(2 * P / π) * (x * y ^ 2)) 0 := by fun_prop
    have hdenc : ContinuousAt (fun y : ℝ => (x ^ 2 + y ^ 2) ^ 2) 0 := by fun_prop
    exact ContinuousAt.div (f := fun y : ℝ => -(2 * P / π) * (x * y ^ 2))
      (g := fun y : ℝ => (x ^ 2 + y ^ 2) ^ 2) hnum hdenc hden
  have h0 : flamantSigmaXY P x 0 = 0 := by simp [flamantSigmaXY]
  simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- `∫ ((1 + u²)²)⁻¹ du = π/2` over the real line. -/
private lemma integral_inv_one_add_sq_sq : ∫ u : ℝ, ((1 + u ^ 2) ^ 2)⁻¹ = π / 2 := by
  have hpos : ∀ u : ℝ, 0 < 1 + u ^ 2 := fun u => by positivity
  have hderiv : ∀ u : ℝ, HasDerivAt (fun v : ℝ => (v / (1 + v ^ 2) + arctan v) / 2)
      (((1 + u ^ 2) ^ 2)⁻¹) u := by
    intro u
    have h1 : HasDerivAt (fun v : ℝ => 1 + v ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add 1
    have h2 := (hasDerivAt_id' u).fun_div h1 (hpos u).ne'
    have h3 := (h2.fun_add (hasDerivAt_arctan' u)).div_const 2
    refine h3.congr_deriv ?_
    have hne := (hpos u).ne'
    field_simp
    ring
  have hint : Integrable (fun u : ℝ => ((1 + u ^ 2) ^ 2)⁻¹) := by
    refine integrable_inv_one_add_sq.mono' ?_ ?_
    · exact (Continuous.inv₀ (by fun_prop) (fun u => (pow_pos (hpos u) 2).ne')).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos (hpos u) 2))]
      apply inv_anti₀ (hpos u)
      nlinarith [hpos u, sq_nonneg u, mul_nonneg (hpos u).le (sq_nonneg u)]
  have hbound : ∀ u : ℝ, ‖u / (1 + u ^ 2)‖ ≤ |u|⁻¹ := by
    intro u
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos u), div_le_iff₀ (hpos u)]
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have h1 : |u|⁻¹ * |u| = 1 := inv_mul_cancel₀ (abs_pos.mpr hu).ne'
      have h2 : |u|⁻¹ * u ^ 2 = |u| := by rw [← sq_abs u, sq, ← mul_assoc, h1, one_mul]
      rw [mul_add, mul_one, h2]
      linarith [inv_nonneg.mpr (abs_nonneg u)]
  have hbot : Tendsto (fun v : ℝ => (v / (1 + v ^ 2) + arctan v) / 2) atBot
      (𝓝 ((0 + -(π / 2)) / 2)) := by
    have hA : Tendsto (fun v : ℝ => v / (1 + v ^ 2)) atBot (𝓝 0) :=
      squeeze_zero_norm hbound ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_abs_atBot_atTop)
    exact (hA.add (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot)).div_const 2
  have htop : Tendsto (fun v : ℝ => (v / (1 + v ^ 2) + arctan v) / 2) atTop
      (𝓝 ((0 + π / 2) / 2)) := by
    have hA : Tendsto (fun v : ℝ => v / (1 + v ^ 2)) atTop (𝓝 0) :=
      squeeze_zero_norm hbound ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_abs_atTop_atTop)
    exact (hA.add (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop)).div_const 2
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]
  ring

/-- **Normal load balance.** Across every horizontal line `y = h > 0` the normal stress carries
the applied load: `∫ σ_yy(x, h) dx = −P`. -/
theorem flamant_normal_load_balance (P h : ℝ) (hh : 0 < h) :
    ∫ x : ℝ, flamantSigmaYY P x h = -P := by
  have hpt : (fun x : ℝ => flamantSigmaYY P x h) =
      fun x => (-(2 * P / π) / h) * ((1 + (x / h) ^ 2) ^ 2)⁻¹ := by
    funext x
    unfold flamantSigmaYY
    have hπ : π ≠ 0 := Real.pi_ne_zero
    have hh0 : h ≠ 0 := hh.ne'
    have hx : x ^ 2 + h ^ 2 ≠ 0 := by positivity
    have hx' : h ^ 2 + x ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hpt, integral_const_mul, Measure.integral_comp_div (fun u : ℝ => ((1 + u ^ 2) ^ 2)⁻¹) h,
    integral_inv_one_add_sq_sq, abs_of_pos hh, smul_eq_mul]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hh0 : h ≠ 0 := hh.ne'
  field_simp

/-- **Tangential load balance.** Across every horizontal line `y = h` the shear stress carries no
net force: `∫ σ_xy(x, h) dx = 0`. -/
theorem flamant_shear_load_balance (P h : ℝ) : ∫ x : ℝ, flamantSigmaXY P x h = 0 := by
  have hodd : ∀ x : ℝ, flamantSigmaXY P (-x) h = -flamantSigmaXY P x h := by
    intro x
    unfold flamantSigmaXY
    rw [neg_sq]
    ring
  have hsym := integral_neg_eq_self (fun x : ℝ => flamantSigmaXY P x h) volume
  simp only [hodd, integral_neg] at hsym
  linarith

end Coelestis.Elasticity
