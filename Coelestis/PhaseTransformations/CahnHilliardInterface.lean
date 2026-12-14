import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Stoodfast.Fields.Mechanics.Drag
import Stoodfast.Fields.Fluids.WaterWaves

/-!
# PT-11 · Cahn–Hilliard interface: tanh profile and interfacial tension (proof)

Proofs of the statements in `CoelestisStatements/PhaseTransformations/CahnHilliardInterface.lean`,
under the same names. Catalogue id PT-11.

**Proof sketch.** With `c(x) = tanh(x/ξ)` one has `c' = (1 − c²)/ξ` and
`c'' = −2c(1 − c²)/ξ²`, while `Δf'(c) = 4W c(c² − 1)`. So `2κc'' = Δf'(c)` reads
`c(1 − c²)(W − κ/ξ²) = 0`; it holds for all `x` when `ξ² = κ/W`, and evaluating at `x = ξ`
(where `c = tanh 1 ∉ {0, ±1}`) shows that this width is forced. With `ξ² = κ/W`,
`κc'² = κ(1 − c²)²/ξ² = W(1 − c²)² = Δf(c)` (equipartition), so the integrand is
`2W(1 − c²)²`, the derivative of `F(x) = 2√(κW)(c − c³/3)`; `F → ±(4/3)√(κW)` at `±∞`, so the
integral is `(8/3)√(κW)` (integrability: the integrand is non-negative and its integrals over
`[−i, i]` are bounded by `(8/3)√(κW)`). The same antiderivative in the variable `c` gives
`∫₋₁¹ √(κΔf) dc = √(κW) ∫₋₁¹ (1 − c²) dc = (4/3)√(κW)`.

`tanh′ = 1/cosh²` and `tanh → 1` at `+∞` are reused from the vendored Stoodfast library
(`Stoodfast.Fields.Mechanics.hasDerivAt_tanh'`, `Stoodfast.Fields.Fluids.WaterWaves.tendsto_tanh_atTop`).
-/

namespace Coelestis.PhaseTransformations

open Real Filter Topology MeasureTheory Set

/-- Double-well excess free-energy density `Δf(c) = W (c² − 1)²`, measured from the common tangent,
with the two coexisting phases at `c = ±1`. -/
def doubleWell (W c : ℝ) : ℝ := W * (c ^ 2 - 1) ^ 2

/-- The interface profile `c(x) = tanh(x/ξ)` of width `ξ`. -/
noncomputable def tanhProfile (ξ x : ℝ) : ℝ := tanh (x / ξ)

/-- Interface width `ξ = √(κ/W)`. -/
noncomputable def interfaceWidth (κ W : ℝ) : ℝ := √(κ / W)

/-- `c` is a stationary (Euler–Lagrange) profile of the Cahn–Hilliard functional
`∫ (Δf(c) + κ c'²) dx` for the double well: `2κ c''(x) = Δf'(c(x))` for every `x`. -/
def IsCahnHilliardInterface (κ W : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ x, 2 * κ * deriv (deriv c) x = deriv (doubleWell W) (c x)

/-- Interfacial tension of a profile `c` in the square-gradient (Cahn–Hilliard) theory:
`σ = ∫ (Δf(c(x)) + κ c'(x)²) dx` over the whole line. -/
noncomputable def squareGradientTension (κ W : ℝ) (c : ℝ → ℝ) : ℝ :=
  ∫ x, (doubleWell W (c x) + κ * deriv c x ^ 2)

/-! ### Auxiliary calculus -/

private lemma hasDerivAt_doubleWell (W c : ℝ) :
    HasDerivAt (doubleWell W) (4 * W * c * (c ^ 2 - 1)) c := by
  have h : HasDerivAt (fun c => W * (c ^ 2 - 1) ^ 2)
      (W * (2 * (c ^ 2 - 1) ^ (2 - 1) * (2 * c ^ (2 - 1)))) c := by
    simpa using (((hasDerivAt_pow 2 c).sub_const 1).pow 2).const_mul W
  exact h.congr_deriv (by ring)

private lemma deriv_doubleWell (W : ℝ) : deriv (doubleWell W) = fun c => 4 * W * c * (c ^ 2 - 1) :=
  funext fun c => (hasDerivAt_doubleWell W c).deriv

private lemma hasDerivAt_tanhProfile {ξ : ℝ} (hξ : ξ ≠ 0) (x : ℝ) :
    HasDerivAt (tanhProfile ξ) ((1 - tanhProfile ξ x ^ 2) / ξ) x := by
  have h := (Stoodfast.Fields.Mechanics.hasDerivAt_tanh' (x / ξ)).comp x
    ((hasDerivAt_id x).div_const ξ)
  show HasDerivAt (fun y => tanh (y / ξ)) ((1 - tanh (x / ξ) ^ 2) / ξ) x
  refine HasDerivAt.congr_deriv (f := fun y => tanh (y / ξ)) h ?_
  have hc := (cosh_pos (x / ξ)).ne'
  have hcs := cosh_sq_sub_sinh_sq (x / ξ)
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  simp

private lemma deriv_tanhProfile {ξ : ℝ} (hξ : ξ ≠ 0) :
    deriv (tanhProfile ξ) = fun x => (1 - tanhProfile ξ x ^ 2) / ξ :=
  funext fun x => (hasDerivAt_tanhProfile hξ x).deriv

private lemma deriv_deriv_tanhProfile {ξ : ℝ} (hξ : ξ ≠ 0) (x : ℝ) :
    deriv (deriv (tanhProfile ξ)) x =
      -2 * tanhProfile ξ x * (1 - tanhProfile ξ x ^ 2) / ξ ^ 2 := by
  rw [deriv_tanhProfile hξ]
  have h : HasDerivAt (fun x => (1 - tanhProfile ξ x ^ 2) / ξ)
      (-(2 * tanhProfile ξ x ^ (2 - 1) * ((1 - tanhProfile ξ x ^ 2) / ξ)) / ξ) x := by
    simpa using (((hasDerivAt_tanhProfile hξ x).pow 2).const_sub 1).div_const ξ
  rw [h.deriv]
  field_simp; ring

private lemma interfaceWidth_pos {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) : 0 < interfaceWidth κ W :=
  sqrt_pos.2 (div_pos hκ hW)

private lemma interfaceWidth_sq {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) :
    interfaceWidth κ W ^ 2 = κ / W :=
  sq_sqrt (div_pos hκ hW).le

/-- `√(κW) = W ξ` for `ξ = √(κ/W)`. -/
private lemma sqrt_mul_eq_interfaceWidth {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) :
    √(κ * W) = W * interfaceWidth κ W := by
  have hξ := interfaceWidth_pos hκ hW
  have hsq := interfaceWidth_sq hκ hW
  rw [← sqrt_sq (mul_pos hW hξ).le, mul_pow, hsq]
  congr 1; field_simp

/-! ### Euler–Lagrange equation -/

/-- PT-11.1: `c(x) = tanh(x/ξ)` with `ξ = √(κ/W)` solves `2κ c'' = Δf'(c)`. -/
theorem tanhProfile_isCahnHilliardInterface {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) :
    IsCahnHilliardInterface κ W (tanhProfile (interfaceWidth κ W)) := by
  intro x
  have hξ := (interfaceWidth_pos hκ hW).ne'
  have hsq := interfaceWidth_sq hκ hW
  rw [deriv_deriv_tanhProfile hξ, deriv_doubleWell, hsq]
  field_simp; ring

/-- PT-11.2: among profiles `tanh(x/ξ)` with `ξ > 0`, the Euler–Lagrange equation holds exactly for
the width `ξ = √(κ/W)`. -/
theorem tanhProfile_isCahnHilliardInterface_iff {κ W ξ : ℝ} (hκ : 0 < κ) (hW : 0 < W)
    (hξ : 0 < ξ) :
    IsCahnHilliardInterface κ W (tanhProfile ξ) ↔ ξ = interfaceWidth κ W := by
  constructor
  · intro h
    have hx := h ξ
    rw [deriv_deriv_tanhProfile hξ.ne', deriv_doubleWell] at hx
    have ht : tanhProfile ξ ξ = tanh 1 := by simp [tanhProfile, div_self hξ.ne']
    rw [ht] at hx
    have ht0 : tanh 1 ≠ 0 := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_ne_zero (sinh_pos_iff.2 one_pos).ne' (cosh_pos 1).ne'
    have ht1 : 1 - tanh 1 ^ 2 ≠ 0 := (sub_pos.2 (tanh_sq_lt_one 1)).ne'
    have key : W * ξ ^ 2 = κ := by
      have hx' : tanh 1 * (1 - tanh 1 ^ 2) * (W * ξ ^ 2 - κ) = 0 := by
        field_simp at hx; linear_combination (tanh 1 / 4) * hx
      rcases mul_eq_zero.1 hx' with h0 | h0
      · exact absurd h0 (mul_ne_zero ht0 ht1)
      · linarith
    unfold interfaceWidth
    rw [← key, mul_div_cancel_left₀ _ hW.ne', sqrt_sq hξ.le]
  · rintro rfl
    exact tanhProfile_isCahnHilliardInterface hκ hW

/-! ### Boundary conditions and equipartition -/

/-- PT-11.3: the two coexisting phases `c = ±1` are the zeros of the double well. -/
theorem doubleWell_one (W : ℝ) : doubleWell W 1 = 0 ∧ doubleWell W (-1) = 0 := by
  constructor <;> simp [doubleWell]

/-- PT-11.4: `Δf ≥ 0` for `W ≥ 0`. -/
theorem doubleWell_nonneg {W : ℝ} (hW : 0 ≤ W) (c : ℝ) : 0 ≤ doubleWell W c :=
  mul_nonneg hW (sq_nonneg _)

/-- PT-11.5: the profile connects the two phases: `c → 1` as `x → +∞`. -/
theorem tendsto_tanhProfile_atTop {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (tanhProfile ξ) atTop (𝓝 1) :=
  Stoodfast.Fields.Fluids.WaterWaves.tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const hξ)

/-- PT-11.6: `c → −1` as `x → −∞`. -/
theorem tendsto_tanhProfile_atBot {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (tanhProfile ξ) atBot (𝓝 (-1)) := by
  have h := (Stoodfast.Fields.Fluids.WaterWaves.tendsto_tanh_atTop.comp
    (tendsto_neg_atBot_atTop.comp (tendsto_id.atBot_div_const hξ))).neg
  refine h.congr fun x => ?_
  show -tanh (-(x / ξ)) = tanh (x / ξ)
  rw [tanh_neg, neg_neg]

/-- PT-11.7: equipartition `κ c'(x)² = Δf(c(x))` along the profile. -/
theorem tanhProfile_equipartition {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) (x : ℝ) :
    κ * deriv (tanhProfile (interfaceWidth κ W)) x ^ 2 =
      doubleWell W (tanhProfile (interfaceWidth κ W) x) := by
  have hξ := (interfaceWidth_pos hκ hW).ne'
  have hsq := interfaceWidth_sq hκ hW
  rw [deriv_tanhProfile hξ, div_pow, hsq]
  unfold doubleWell
  field_simp; ring

/-! ### Interfacial tension -/

/-- The common antiderivative `c − c³/3` of `1 − c²`. -/
private lemma hasDerivAt_cubic (c : ℝ) : HasDerivAt (fun c : ℝ => c - c ^ 3 / 3) (1 - c ^ 2) c := by
  have h : HasDerivAt (fun c : ℝ => c - c ^ 3 / 3) (1 - ((3 : ℕ) * c ^ (3 - 1)) / 3) c :=
    (hasDerivAt_id' c).sub ((hasDerivAt_pow 3 c).div_const 3)
  exact h.congr_deriv (by push_cast; ring)

private lemma cubic_bound {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) : |c - c ^ 3 / 3| ≤ 2 / 3 := by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (c - 1), sq_nonneg (c + 1)]

/-- The integrand of the tension along the profile and its antiderivative. -/
private lemma tension_integrand {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) (x : ℝ) :
    HasDerivAt (fun x => 2 * √(κ * W) * (tanhProfile (interfaceWidth κ W) x -
        tanhProfile (interfaceWidth κ W) x ^ 3 / 3))
      (doubleWell W (tanhProfile (interfaceWidth κ W) x) +
        κ * deriv (tanhProfile (interfaceWidth κ W)) x ^ 2) x := by
  have hξ := (interfaceWidth_pos hκ hW).ne'
  have h : HasDerivAt (fun x => 2 * √(κ * W) * (tanhProfile (interfaceWidth κ W) x -
        tanhProfile (interfaceWidth κ W) x ^ 3 / 3))
      (2 * √(κ * W) * ((1 - tanhProfile (interfaceWidth κ W) x ^ 2) *
        ((1 - tanhProfile (interfaceWidth κ W) x ^ 2) / interfaceWidth κ W))) x :=
    ((hasDerivAt_cubic _).comp x (hasDerivAt_tanhProfile hξ x)).const_mul (2 * √(κ * W))
  refine h.congr_deriv ?_
  rw [tanhProfile_equipartition hκ hW, sqrt_mul_eq_interfaceWidth hκ hW]
  unfold doubleWell
  field_simp; ring

private lemma tension_integrand_nonneg {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) (x : ℝ) :
    0 ≤ doubleWell W (tanhProfile (interfaceWidth κ W) x) +
        κ * deriv (tanhProfile (interfaceWidth κ W)) x ^ 2 :=
  add_nonneg (doubleWell_nonneg hW.le _) (mul_nonneg hκ.le (sq_nonneg _))

/-- A non-negative continuous derivative of a bounded function is integrable on the line. -/
private lemma integrable_of_hasDerivAt_of_nonneg {F g : ℝ → ℝ} {B : ℝ}
    (hder : ∀ x, HasDerivAt F (g x) x) (hcont : Continuous g) (hnn : ∀ x, 0 ≤ g x)
    (hB : ∀ x, |F x| ≤ B) : Integrable g := by
  refine integrable_of_intervalIntegral_norm_bounded (l := atTop) (a := fun i : ℝ => -i)
    (b := fun i => i) (2 * B) (fun i => hcont.integrableOn_Ioc)
    tendsto_neg_atTop_atBot tendsto_id (Eventually.of_forall fun i => ?_)
  have hnorm : (fun x => ‖g x‖) = g := funext fun x => Real.norm_of_nonneg (hnn x)
  simp only [hnorm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    (hcont.intervalIntegrable _ _)]
  have h1 := hB i; have h2 := hB (-i)
  rw [abs_le] at h1 h2
  linarith

/-- PT-11.8: the tension integrand is integrable on the whole line (the integral is not a junk
value). -/
theorem integrable_tanhProfile_tension {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) :
    Integrable fun x => doubleWell W (tanhProfile (interfaceWidth κ W) x) +
        κ * deriv (tanhProfile (interfaceWidth κ W)) x ^ 2 := by
  have hξ := interfaceWidth_pos hκ hW
  have hc : Continuous (tanhProfile (interfaceWidth κ W)) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_tanhProfile hξ.ne' x).continuousAt
  refine integrable_of_hasDerivAt_of_nonneg (tension_integrand hκ hW) ?_
    (tension_integrand_nonneg hκ hW) (B := 2 * √(κ * W) * (2 / 3)) fun x => ?_
  · simp only [deriv_tanhProfile hξ.ne', doubleWell]
    fun_prop
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (cubic_bound (neg_one_lt_tanh _).le (tanh_lt_one _).le)
      (by positivity)

/-- PT-11.9: `∫₋₁¹ √(κΔf(c)) dc = (4/3)√(κW)`. -/
theorem integral_sqrt_doubleWell {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) :
    ∫ c in (-1 : ℝ)..1, √(κ * doubleWell W c) = 4 / 3 * √(κ * W) := by
  have hcongr : EqOn (fun c => √(κ * doubleWell W c)) (fun c => √(κ * W) * (1 - c ^ 2))
      (uIcc (-1) 1) := by
    intro c hc
    rw [uIcc_of_le (by norm_num)] at hc
    have h1 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    simp only [doubleWell]
    rw [show κ * (W * (c ^ 2 - 1) ^ 2) = (κ * W) * (1 - c ^ 2) ^ 2 by ring,
      sqrt_mul (mul_pos hκ hW).le, sqrt_sq h1]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun c _ => hasDerivAt_cubic c)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

/-- PT-11.10: the interfacial tension of the tanh profile is `σ = (8/3)√(κW)`. -/
theorem squareGradientTension_tanhProfile {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) :
    squareGradientTension κ W (tanhProfile (interfaceWidth κ W)) = 8 / 3 * √(κ * W) := by
  have hξ := interfaceWidth_pos hκ hW
  unfold squareGradientTension
  rw [integral_of_hasDerivAt_of_tendsto (tension_integrand hκ hW)
    (integrable_tanhProfile_tension hκ hW)
    (((tendsto_tanhProfile_atBot hξ).sub (((tendsto_tanhProfile_atBot hξ).pow 3).div_const 3))
      |>.const_mul (2 * √(κ * W)))
    (((tendsto_tanhProfile_atTop hξ).sub (((tendsto_tanhProfile_atTop hξ).pow 3).div_const 3))
      |>.const_mul (2 * √(κ * W)))]
  ring

/-- PT-11.11 (Cahn–Hilliard 1958): the interfacial tension equals `2 ∫₋₁¹ √(κ Δf(c)) dc`. -/
theorem squareGradientTension_eq_two_integral_sqrt {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) :
    squareGradientTension κ W (tanhProfile (interfaceWidth κ W)) =
      2 * ∫ c in (-1 : ℝ)..1, √(κ * doubleWell W c) := by
  rw [squareGradientTension_tanhProfile hκ hW, integral_sqrt_doubleWell hκ hW]
  ring

end Coelestis.PhaseTransformations
