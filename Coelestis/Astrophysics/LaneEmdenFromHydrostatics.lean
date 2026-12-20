import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Coelestis.Astrophysics.VirialStar

set_option autoImplicit false

/-!
# Lane–Emden equation derived from hydrostatic equilibrium and a polytrope (AC-01 extension)

The converse direction of AC-13.5. AC-13.5 builds a hydrostatic star from a Lane–Emden solution;
here a hydrostatic star (AC-13 `IsHydrostaticStar`) with a polytropic equation of state yields a
Lane–Emden solution.

Setting and assumptions, collected in `IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ`:
* `IsHydrostaticStar G R ρ P m` (AC-13): mass continuity, hydrostatic equilibrium on `0 < r < R`,
  `m(0) = 0`, `P(R) = 0`, and continuity of `ρ`, `P`, `m` on `[0, R]`;
* real polytropic index `n > 0`, polytropic constant `K > 0`, central density `ρ_c > 0`,
  gravitational constant `G > 0`, length scale `α > 0` with
  `α² = (n + 1) K ρ_c^(1/n − 1) / (4π G)`;
* the radius is `R = α ξ₁`;
* polytropic equation of state `P = K ρ^(1 + 1/n)` on `0 < r < R` (real power);
* `ρ(α ξ) = ρ_c θ(ξ)^n` for `0 ≤ ξ < ξ₁` (real power), and `ρ(0) = ρ_c`;
* `θ > 0` on `0 < ξ < ξ₁`.

Results:
* `IsPolytropicHydrostaticStar.mass_eq`: `m(α ξ) = −4π α³ ρ_c ξ² θ'(ξ)` on `0 < ξ < ξ₁`
  (the mass function of AC-13.5, now derived).
* `IsPolytropicHydrostaticStar.laneEmden`: on `0 < ξ < ξ₁`, `θ` is differentiable and `θ'` has
  derivative `−(2/ξ) θ' − θ^n`; `IsPolytropicHydrostaticStar.laneEmden_ode` gives the equation
  `θ'' + (2/ξ) θ' + θ^n = 0`. No differentiability of `θ` is assumed: it follows from that of `P`.
* `IsPolytropicHydrostaticStar.centre_value`: `θ(0) = 1`, under the extra explicit hypothesis
  `0 ≤ θ(0)`. Without it the real power allows `θ(0)^n = 1` with `θ(0) < 0` (for example
  `n = 2`, `θ(0) = −1`), because the profile relations only fix `θ(0)^n`.
* `IsPolytropicHydrostaticStar.centre_slope`: `θ'(0) = 0` as a right derivative on `[0, ∞)`,
  under the same hypothesis `0 ≤ θ(0)`. Regularity of the centre comes from AC-13: continuity
  of `ρ` at `0` and `m(0) = 0` give `|m(r)| ≤ 4π B r³`, so `|θ'(ξ)| ≤ (B/ρ_c) ξ → 0`.

Proof sketch: on `0 < ξ < ξ₁`, `P(α ξ) = K ρ_c^(1+1/n) θ^(n+1)`, so `θ = (P(α ξ)/(K ρ_c^(1+1/n)))^(1/(n+1))`
is differentiable; comparing the two derivatives of `P(α ξ)` and cancelling `θ^n > 0` gives the
mass relation; differentiating it with mass continuity gives `(ξ² θ')' = −ξ² θ^n`. At the centre
the mean value theorem bounds `m`, and `hasDerivWithinAt_Ici_of_tendsto_deriv` gives the slope.

Not covered: AC-01's `IsLaneEmdenSolution` is not concluded. That predicate needs a natural index,
the equation on all `ξ > 0` (a star only determines `θ` on `[0, ξ₁)`), and a two-sided
derivative at `0` (a star does not determine `θ` for `ξ < 0`). The surface condition
`θ(ξ₁) = 0`, the Poisson-equation route, `n = 0` (incompressible) and `n = ∞` (isothermal) are
not treated.

Catalogue id: AC-38 (extension of AC-13). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.Astrophysics

open Real Set Filter Topology

/-- A hydrostatic star (AC-13) with polytropic equation of state `P = K ρ^(1+1/n)`, density
`ρ(α ξ) = ρ_c θ(ξ)^n` on `[0, ξ₁)`, `θ > 0` on `(0, ξ₁)`, radius `R = α ξ₁` and Lane–Emden
length scale `α² = (n + 1) K ρ_c^(1/n − 1) / (4π G)`. -/
structure IsPolytropicHydrostaticStar (G R : ℝ) (ρ P m : ℝ → ℝ) (n K ρc α ξ₁ : ℝ)
    (θ : ℝ → ℝ) : Prop where
  hydrostatic : IsHydrostaticStar G R ρ P m
  index_pos : 0 < n
  constant_pos : 0 < K
  centralDensity_pos : 0 < ρc
  gravity_pos : 0 < G
  scale_pos : 0 < α
  scale_sq : α ^ 2 = (n + 1) * K * ρc ^ (1 / n - 1) / (4 * π * G)
  radius : α * ξ₁ = R
  polytrope : ∀ r ∈ Ioo 0 R, P r = K * ρ r ^ (1 + 1 / n)
  density : ∀ ξ ∈ Ico 0 ξ₁, ρ (α * ξ) = ρc * θ ξ ^ n
  centre_density : ρ 0 = ρc
  theta_pos : ∀ ξ ∈ Ioo 0 ξ₁, 0 < θ ξ

namespace IsPolytropicHydrostaticStar

variable {G R : ℝ} {ρ P m : ℝ → ℝ} {n K ρc α ξ₁ : ℝ} {θ : ℝ → ℝ}

private lemma xi_one_pos (hPoly : IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ) :
    0 < ξ₁ := by
  have hR := hPoly.hydrostatic.radius_pos
  rw [← hPoly.radius] at hR
  exact pos_of_mul_pos_right hR hPoly.scale_pos.le

private lemma scaled_mem (hPoly : IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 ξ₁) : α * ξ ∈ Ioo 0 R := by
  have hα := hPoly.scale_pos
  refine ⟨mul_pos hα hξ.1, ?_⟩
  rw [← hPoly.radius]
  exact mul_lt_mul_of_pos_left hξ.2 hα

/-- On `0 < ξ < ξ₁`, `P(α ξ) = K ρ_c^(1+1/n) θ(ξ)^(n+1)`. -/
private lemma pressure_eq (hPoly : IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 ξ₁) :
    P (α * ξ) = K * ρc ^ (1 + 1 / n) * θ ξ ^ (n + 1) := by
  have hθ := hPoly.theta_pos ξ hξ
  have hn0 : n ≠ 0 := hPoly.index_pos.ne'
  have hexp : n * (1 + 1 / n) = n + 1 := by rw [mul_add, mul_one, mul_one_div_cancel hn0]
  rw [mul_assoc, hPoly.polytrope _ (hPoly.scaled_mem hξ), hPoly.density ξ ⟨hξ.1.le, hξ.2⟩,
    Real.mul_rpow hPoly.centralDensity_pos.le (Real.rpow_nonneg hθ.le n),
    ← Real.rpow_mul hθ.le, hexp]

/-- `|m(r)| ≤ 4π B r³` on `0 < r < R` when `|ρ| ≤ B` on `[0, R]`. -/
private lemma abs_mass_le {ρ P m : ℝ → ℝ} (hS : IsHydrostaticStar G R ρ P m) {B : ℝ}
    (hB : ∀ x ∈ Icc 0 R, ‖ρ x‖ ≤ B) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    |m r| ≤ 4 * π * B * r ^ 3 := by
  have hr0 : 0 < r := hr.1
  obtain ⟨c, hc, hcE⟩ := exists_hasDerivAt_eq_slope m (fun s => 4 * π * s ^ 2 * ρ s) hr0
    (hS.continuousOn_mass.mono (Icc_subset_Icc le_rfl hr.2.le))
    (fun s hs => hS.mass_continuity s ⟨hs.1, hs.2.trans hr.2⟩)
  have hcE' : 4 * π * c ^ 2 * ρ c = (m r - m 0) / (r - 0) := hcE
  have hc0 : 0 < c := hc.1
  have hmr : m r = 4 * π * c ^ 2 * ρ c * r := by
    rw [hcE', hS.mass_centre, sub_zero, sub_zero, div_mul_cancel₀ _ hr0.ne']
  have h4c : 0 < 4 * π * c ^ 2 := by positivity
  have hρB : |ρ c| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact hB c ⟨hc0.le, (hc.2.trans hr.2).le⟩
  calc |m r| = (4 * π * r) * (c ^ 2 * |ρ c|) := by
        rw [hmr, abs_mul, abs_mul, abs_of_pos h4c, abs_of_pos hr0]; ring
    _ ≤ (4 * π * r) * (r ^ 2 * B) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ hc0.le hc.2.le 2) hρB (abs_nonneg _) (sq_nonneg r))
          (by positivity)
    _ = 4 * π * B * r ^ 3 := by ring

/-- `θ` is differentiable on `0 < ξ < ξ₁`, since `θ = (P(α ξ)/(K ρ_c^(1+1/n)))^(1/(n+1))`
there and `P` is differentiable by hydrostatic equilibrium. -/
theorem differentiableAt (hPoly : IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 ξ₁) : DifferentiableAt ℝ θ ξ := by
  have hK := hPoly.constant_pos
  have hρc := hPoly.centralDensity_pos
  have hθ := hPoly.theta_pos ξ hξ
  have hn1 : 0 < n + 1 := by linarith [hPoly.index_pos]
  have hc : K * ρc ^ (1 + 1 / n) ≠ 0 := by positivity
  have hEv : θ =ᶠ[𝓝 ξ] fun y => (P (α * y) / (K * ρc ^ (1 + 1 / n))) ^ (n + 1)⁻¹ := by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with y hy
    rw [hPoly.pressure_eq hy, mul_div_cancel_left₀ _ hc,
      Real.rpow_rpow_inv (hPoly.theta_pos y hy).le hn1.ne']
  have hP' := (hPoly.hydrostatic.hydrostatic (α * ξ) (hPoly.scaled_mem hξ)).comp ξ
    ((hasDerivAt_id ξ).const_mul α)
  have hne : (P ∘ fun y => α * id y) ξ / (K * ρc ^ (1 + 1 / n)) ≠ 0 := by
    show P (α * ξ) / (K * ρc ^ (1 + 1 / n)) ≠ 0
    rw [hPoly.pressure_eq hξ]
    positivity
  exact ((hP'.div_const _).rpow_const (Or.inl hne)).differentiableAt.congr_of_eventuallyEq hEv

/-- The mass function of AC-13.5, derived: `m(α ξ) = −4π α³ ρ_c ξ² θ'(ξ)` on `0 < ξ < ξ₁`. -/
theorem mass_eq (hPoly : IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 ξ₁) :
    m (α * ξ) = -(4 * π * α ^ 3 * ρc * (ξ ^ 2 * deriv θ ξ)) := by
  have hα := hPoly.scale_pos
  have hρc := hPoly.centralDensity_pos
  have hG := hPoly.gravity_pos
  have hθ := hPoly.theta_pos ξ hξ
  have hξ0 : 0 < ξ := hξ.1
  have hr := hPoly.scaled_mem hξ
  have hθd : HasDerivAt θ (deriv θ ξ) ξ := (hPoly.differentiableAt hξ).hasDerivAt
  have hR := (hθd.rpow_const (p := n + 1) (Or.inl hθ.ne')).const_mul (K * ρc ^ (1 + 1 / n))
  have hEv : (fun y => K * ρc ^ (1 + 1 / n) * θ y ^ (n + 1)) =ᶠ[𝓝 ξ] fun y => P (α * y) := by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with y hy
    exact (hPoly.pressure_eq hy).symm
  have hL := ((hPoly.hydrostatic.hydrostatic (α * ξ) hr).comp ξ
    ((hasDerivAt_id ξ).const_mul α)).congr_of_eventuallyEq hEv
  have hEq := hL.unique hR
  have hρcpow : ρc ^ (1 + 1 / n) = ρc ^ (1 / n - 1) * ρc ^ 2 := by
    rw [show (1 + 1 / n : ℝ) = (1 / n - 1) + 2 by ring, Real.rpow_add hρc, Real.rpow_two]
  have hρ : ρ (α * ξ) = ρc * θ ξ ^ n := hPoly.density ξ ⟨hξ.1.le, hξ.2⟩
  rw [add_sub_cancel_right, hρcpow, hρ] at hEq
  have hX : G * m (α * ξ) * (ρc * θ ξ ^ n) / (α * ξ) ^ 2 * (α * ξ) ^ 2 =
      G * m (α * ξ) * (ρc * θ ξ ^ n) := div_mul_cancel₀ _ (by positivity)
  have hKey : α ^ 2 * (4 * π * G) = (n + 1) * K * ρc ^ (1 / n - 1) := by
    rw [hPoly.scale_sq, div_mul_cancel₀ _ (by positivity)]
  have hne : G * ρc * θ ξ ^ n * α ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  linear_combination (-α) * hX + (-α ^ 2 * ξ ^ 2) * hEq +
    (α ^ 2 * ξ ^ 2 * ρc ^ 2 * deriv θ ξ * θ ξ ^ n) * hKey

/-- Lane–Emden equation on `0 < ξ < ξ₁`: `θ` is differentiable and `θ'` has derivative
`−(2/ξ) θ' − θ^n` (real power `θ^n`). -/
theorem laneEmden (hPoly : IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 ξ₁) :
    DifferentiableAt ℝ θ ξ ∧
      HasDerivAt (deriv θ) (-(2 / ξ * deriv θ ξ) - θ ξ ^ n) ξ := by
  refine ⟨hPoly.differentiableAt hξ, ?_⟩
  have hα := hPoly.scale_pos
  have hρc := hPoly.centralDensity_pos
  have hξ0 : 0 < ξ := hξ.1
  have hπ : π ≠ 0 := pi_ne_zero
  have hξne : ξ ≠ 0 := hξ0.ne'
  have hαne : α ≠ 0 := hα.ne'
  have hρcne : ρc ≠ 0 := hρc.ne'
  have hA : 4 * π * α ^ 3 * ρc ≠ 0 := by positivity
  have hEvg : (fun y => y ^ 2 * deriv θ y) =ᶠ[𝓝 ξ]
      fun y => -(4 * π * α ^ 3 * ρc)⁻¹ * m (α * y) := by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with y hy
    rw [hPoly.mass_eq hy, neg_mul_neg, inv_mul_cancel_left₀ hA]
  have hg := (((hPoly.hydrostatic.mass_continuity (α * ξ) (hPoly.scaled_mem hξ)).comp ξ
    ((hasDerivAt_id ξ).const_mul α)).const_mul (-(4 * π * α ^ 3 * ρc)⁻¹)).congr_of_eventuallyEq
      hEvg
  have hEvd : deriv θ =ᶠ[𝓝 ξ] fun y => y ^ 2 * deriv θ y / y ^ 2 := by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with y hy
    exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 hy.1.ne')).symm
  refine ((hg.fun_div (hasDerivAt_pow 2 ξ) (pow_ne_zero 2 hξ0.ne')).congr_of_eventuallyEq
    hEvd).congr_deriv ?_
  rw [hPoly.density ξ ⟨hξ.1.le, hξ.2⟩]
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  field_simp
  ring

/-- Lane–Emden equation in the form `θ'' + (2/ξ) θ' + θ^n = 0` on `0 < ξ < ξ₁`. -/
theorem laneEmden_ode (hPoly : IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 ξ₁) :
    deriv (deriv θ) ξ + 2 / ξ * deriv θ ξ + θ ξ ^ n = 0 := by
  rw [(hPoly.laneEmden hξ).2.deriv]
  ring

/-- Centre value `θ(0) = 1`, given `0 ≤ θ(0)` (the profile relations only fix `θ(0)^n = 1`). -/
theorem centre_value (hPoly : IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ)
    (hCentre : 0 ≤ θ 0) : θ 0 = 1 := by
  have hρc := hPoly.centralDensity_pos
  have h0 := hPoly.density 0 ⟨le_rfl, hPoly.xi_one_pos⟩
  rw [mul_zero, hPoly.centre_density] at h0
  have h1 : θ 0 ^ n = 1 := (mul_right_inj' hρc.ne').1 (h0.symm.trans (mul_one ρc).symm)
  calc θ 0 = (θ 0 ^ n) ^ n⁻¹ := (Real.rpow_rpow_inv hCentre hPoly.index_pos.ne').symm
    _ = 1 := by rw [h1, Real.one_rpow]

/-- Centre slope `θ'(0) = 0`, as a right derivative on `[0, ∞)`, given `0 ≤ θ(0)`. -/
theorem centre_slope (hPoly : IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ)
    (hCentre : 0 ≤ θ 0) : HasDerivWithinAt θ 0 (Ici 0) 0 := by
  have hα := hPoly.scale_pos
  have hρc := hPoly.centralDensity_pos
  have hn := hPoly.index_pos
  have hS := hPoly.hydrostatic
  have hξ₁ := hPoly.xi_one_pos
  have hs : Ioo 0 ξ₁ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hξ₁
  -- continuity of `θ` at the centre, through `θ = (ρ(α ξ)/ρ_c)^(1/n)`
  have hρ0 : ContinuousWithinAt ρ (Icc 0 R) 0 :=
    hS.continuousOn_density 0 ⟨le_rfl, hS.radius_pos.le⟩
  have hmaps : MapsTo (fun y => α * y) (Ioo 0 ξ₁) (Icc 0 R) := fun y hy =>
    ⟨(hPoly.scaled_mem hy).1.le, (hPoly.scaled_mem hy).2.le⟩
  have hlin : ContinuousWithinAt (fun y : ℝ => α * y) (Ioo 0 ξ₁) 0 :=
    (continuous_const.mul continuous_id').continuousWithinAt
  have hcomp := hρ0.comp_of_eq hlin hmaps (mul_zero α)
  have hcont : ContinuousWithinAt θ (Ioo 0 ξ₁) 0 := by
    refine ((hcomp.div_const ρc).rpow_const (Or.inr (inv_nonneg.2 hn.le))).congr
      (fun y hy => ?_) ?_
    · show θ y = (ρ (α * y) / ρc) ^ n⁻¹
      rw [hPoly.density y ⟨hy.1.le, hy.2⟩, mul_div_cancel_left₀ _ hρc.ne',
        Real.rpow_rpow_inv (hPoly.theta_pos y hy).le hn.ne']
    · show θ 0 = (ρ (α * 0) / ρc) ^ n⁻¹
      rw [hPoly.centre_value hCentre, mul_zero, hPoly.centre_density, div_self hρc.ne',
        Real.one_rpow]
  -- `|θ'(ξ)| ≤ (B/ρ_c) ξ` near the centre
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hS.continuousOn_density
  have hbound : ∀ y ∈ Ioo 0 ξ₁, ‖deriv θ y‖ ≤ B / ρc * y := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hA : 0 < 4 * π * α ^ 3 * ρc := by positivity
    have hm := abs_mass_le hS hB (hPoly.scaled_mem hy)
    have e : |m (α * y)| = (4 * π * α ^ 3 * y ^ 2) * (ρc * |deriv θ y|) := by
      rw [hPoly.mass_eq hy, abs_neg, abs_mul, abs_of_pos hA, abs_mul,
        abs_of_nonneg (sq_nonneg y)]
      ring
    have hK : 0 < 4 * π * α ^ 3 * y ^ 2 := by positivity
    have hle : (4 * π * α ^ 3 * y ^ 2) * (ρc * |deriv θ y|) ≤
        (4 * π * α ^ 3 * y ^ 2) * (B * y) := by
      rw [← e]
      calc |m (α * y)| ≤ 4 * π * B * (α * y) ^ 3 := hm
        _ = (4 * π * α ^ 3 * y ^ 2) * (B * y) := by ring
    have h2 := le_of_mul_le_mul_left hle hK
    rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hρc]
    linarith
  have hcy : Continuous fun y : ℝ => B / ρc * y := continuous_const.mul continuous_id'
  have htend : Tendsto (fun y : ℝ => B / ρc * y) (𝓝[>] 0) (𝓝 0) :=
    (hcy.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  exact hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun y hy => (hPoly.differentiableAt hy).differentiableWithinAt) hcont hs
    (squeeze_zero_norm' (by filter_upwards [hs] with y hy using hbound y hy) htend)

end IsPolytropicHydrostaticStar

end Coelestis.Astrophysics
