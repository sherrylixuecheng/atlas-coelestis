import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# PS-109 · Derjaguin approximation for paraboloidal surfaces (proof)

Proofs of the statements in `CoelestisStatements/SoftMatter/Derjaguin.lean`, under the same names;
see that file for the theory, the setting and what is not covered.

Proof sketch:
1. The gap `h(r) = D + r²/(2R)` has derivative `r/R`, is injective on `r > 0` (because `r² = s²`
   with `r, s ≥ 0` forces `r = s`) and maps `(0, ∞)` onto `(D, ∞)` (preimage of `u > D` is
   `r = √(2R(u − D))`).
2. Mathlib's one-dimensional change of variables for injective differentiable maps
   (`integral_image_eq_integral_abs_deriv_smul`, `integrableOn_image_iff_integrableOn_abs_deriv_smul`)
   gives `∫_{(D,∞)} f = ∫_{(0,∞)} (r/R) f(h(r)) dr`, and the force integrand is
   `f(h(r)) 2πr = 2πR · (r/R) f(h(r))`. Both the value and the integrability transfer, with no
   integrability hypothesis needed for the value identity (Bochner integrals of non-integrable
   functions are `0` on both sides).
3. With `f = −W'` on `[D, ∞)`, `f` integrable on `(D, ∞)` and `W → 0`, the improper
   fundamental theorem of calculus (`integral_Ioi_of_hasDerivAt_of_tendsto'`) gives
   `∫_{(D,∞)} (−f) = 0 − W(D)`, so `F(D) = 2πR W(D)`.
4. Sphere–sphere: `r²/(2R₁) + r²/(2R₂) = r²/(2R₁R₂/(R₁+R₂))` by field arithmetic; sphere–plane is
   the case of one curvature `1/R`. The plane limit `R₂ → ∞` of `R₁R₂/(R₁+R₂)` is
   `R₁/(1 + R₁R₂⁻¹) → R₁`.

Catalogue id PS-109 (propositions PS-109.1–PS-109.8).
-/

namespace Coelestis.SoftMatter

open Real Set Filter Topology MeasureTheory

/-- The gap between two coaxial paraboloidal surfaces at radial distance `r` from the axis:
`h(r) = D + r²/(2 R_eff)`, with closest-approach distance `D` and effective radius `R_eff`. -/
noncomputable def paraboloidGap (D Reff r : ℝ) : ℝ :=
  D + r ^ 2 / (2 * Reff)

/-- The Derjaguin force: the force per unit area `f` between parallel flat plates, evaluated at the
local gap and summed over annuli, `F(D) = ∫₀^∞ f(h(r)) 2πr dr` (a Bochner integral over `(0, ∞)`). -/
noncomputable def derjaguinForce (f : ℝ → ℝ) (D Reff : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), f (paraboloidGap D Reff r) * (2 * π * r)

/-- The effective radius of two spheres of radii `R₁`, `R₂`: `R₁R₂/(R₁ + R₂)`. -/
noncomputable def sphereSphereReff (R₁ R₂ : ℝ) : ℝ :=
  R₁ * R₂ / (R₁ + R₂)

/-- Derivative of the paraboloidal gap: `h'(r) = r / R_eff`. -/
theorem paraboloidGap_hasDerivAt (D Reff r : ℝ) :
    HasDerivAt (paraboloidGap D Reff) (r / Reff) r := by
  have h := ((hasDerivAt_pow 2 r).div_const (2 * Reff)).const_add D
  have heq : ((2 : ℕ) : ℝ) * r ^ (2 - 1) / (2 * Reff) = r / Reff := by
    rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      mul_div_mul_left r Reff two_ne_zero]
  exact h.congr_deriv heq

/-- The paraboloidal gap is injective on `r > 0`. -/
theorem paraboloidGap_injOn (D : ℝ) {Reff : ℝ} (hR : 0 < Reff) :
    InjOn (paraboloidGap D Reff) (Ioi 0) := by
  intro r hr s hs hrs
  have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
  have h1 : r ^ 2 / (2 * Reff) = s ^ 2 / (2 * Reff) := add_left_cancel hrs
  have h2R : (2 * Reff) ≠ 0 := mul_ne_zero two_ne_zero hR.ne'
  have h2 : r ^ 2 = s ^ 2 := (div_left_inj₀ h2R).1 h1
  exact (pow_left_inj₀ hr0 hs0 two_ne_zero).1 h2

/-- PS-109.1: the gap maps the radial half-line `(0, ∞)` onto `(D, ∞)`. -/
theorem paraboloidGap_image_Ioi (D : ℝ) {Reff : ℝ} (hR : 0 < Reff) :
    paraboloidGap D Reff '' Ioi 0 = Ioi D := by
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr0 : (0 : ℝ) < r := hr
    show D < D + r ^ 2 / (2 * Reff)
    have hpos : 0 < r ^ 2 / (2 * Reff) := div_pos (pow_pos hr0 2) (by linarith)
    linarith
  · intro hu
    have hu' : D < u := hu
    have hprod : 0 < 2 * Reff * (u - D) := mul_pos (by linarith) (by linarith)
    refine ⟨Real.sqrt (2 * Reff * (u - D)), Real.sqrt_pos.2 hprod, ?_⟩
    show D + Real.sqrt (2 * Reff * (u - D)) ^ 2 / (2 * Reff) = u
    have h2R : (2 * Reff) ≠ 0 := mul_ne_zero two_ne_zero hR.ne'
    rw [Real.sq_sqrt hprod.le, mul_div_cancel_left₀ (u - D) h2R]
    ring

/-- Pointwise form of the force integrand after the substitution `h = D + r²/(2R_eff)`. -/
private theorem force_integrand_eq (f : ℝ → ℝ) (D : ℝ) {Reff : ℝ} (hR : 0 < Reff) {r : ℝ}
    (hr : 0 < r) :
    f (paraboloidGap D Reff r) * (2 * π * r) =
      2 * π * Reff * (|r / Reff| • f (paraboloidGap D Reff r)) := by
  rw [smul_eq_mul, abs_of_pos (div_pos hr hR), div_eq_mul_inv]
  have hc : Reff * Reff⁻¹ = 1 := mul_inv_cancel₀ hR.ne'
  linear_combination (-(2 * π * r * f (paraboloidGap D Reff r))) * hc

/-- PS-109.2: change of variables. For every `f`, with no integrability assumption,
`F(D) = 2π R_eff ∫_{(D,∞)} f(h) dh`. -/
theorem derjaguinForce_eq_integral (f : ℝ → ℝ) (D : ℝ) {Reff : ℝ} (hR : 0 < Reff) :
    derjaguinForce f D Reff = 2 * π * Reff * ∫ h in Ioi D, f h := by
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r _ => (paraboloidGap_hasDerivAt D Reff r).hasDerivWithinAt)
    (paraboloidGap_injOn D hR) f
  rw [paraboloidGap_image_Ioi D hR] at hcv
  rw [hcv, ← integral_const_mul]
  unfold derjaguinForce
  exact setIntegral_congr_fun measurableSet_Ioi
    (fun r hr => force_integrand_eq f D hR (r := r) hr)

/-- PS-109.3: the force integral converges (is Lebesgue integrable over `r > 0`) exactly when the
plate–plate force per area `f` is integrable over `(D, ∞)`. -/
theorem integrableOn_derjaguin_iff (f : ℝ → ℝ) (D : ℝ) {Reff : ℝ} (hR : 0 < Reff) :
    IntegrableOn (fun r => f (paraboloidGap D Reff r) * (2 * π * r)) (Ioi 0) ↔
      IntegrableOn f (Ioi D) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun r _ => (paraboloidGap_hasDerivAt D Reff r).hasDerivWithinAt)
    (paraboloidGap_injOn D hR) f
  rw [paraboloidGap_image_Ioi D hR] at h
  rw [h, integrableOn_congr_fun (fun r hr => force_integrand_eq f D hR (r := r) hr)
    measurableSet_Ioi]
  have hc : (2 * π * Reff) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) hR.ne'
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc) _

/-- PS-109.4: **Derjaguin approximation, exact for paraboloids.** If the interaction energy per unit
area `W` has derivative `−f` on `[D, ∞)` (so `f` is the force per area), `f` is integrable on
`(D, ∞)` and `W(h) → 0` as `h → ∞`, then `F(D) = 2π R_eff W(D)`. -/
theorem derjaguinForce_eq (f W : ℝ → ℝ) {D Reff : ℝ} (hR : 0 < Reff)
    (hForce : ∀ h ∈ Ici D, HasDerivAt W (-f h) h) (hIntegrable : IntegrableOn f (Ioi D))
    (hDecay : Tendsto W atTop (𝓝 0)) :
    derjaguinForce f D Reff = 2 * π * Reff * W D := by
  have hW : ∫ h in Ioi D, -f h = 0 - W D :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hForce hIntegrable.neg hDecay
  rw [integral_neg, zero_sub, neg_inj] at hW
  rw [derjaguinForce_eq_integral f D hR, hW]

/-- PS-109.5: two spheres of radii `R₁`, `R₂` in their paraboloidal (osculating) form,
`h(r) = D + r²/(2R₁) + r²/(2R₂)`, have the paraboloidal gap with `R_eff = R₁R₂/(R₁+R₂)`. -/
theorem sphereSphere_gap_eq (D r : ℝ) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    D + r ^ 2 / (2 * R₁) + r ^ 2 / (2 * R₂) = paraboloidGap D (sphereSphereReff R₁ R₂) r := by
  unfold paraboloidGap sphereSphereReff
  have h1 : R₁ ≠ 0 := hR₁.ne'
  have h2 : R₂ ≠ 0 := hR₂.ne'
  have h12 : R₁ + R₂ ≠ 0 := (add_pos hR₁ hR₂).ne'
  field_simp <;> ring

/-- PS-109.6: Derjaguin force between two spheres (paraboloidal form):
`F(D) = 2π R₁R₂/(R₁+R₂) · W(D)`. -/
theorem derjaguinForce_sphereSphere (f W : ℝ → ℝ) {D R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hForce : ∀ h ∈ Ici D, HasDerivAt W (-f h) h) (hIntegrable : IntegrableOn f (Ioi D))
    (hDecay : Tendsto W atTop (𝓝 0)) :
    ∫ r in Ioi (0 : ℝ), f (D + r ^ 2 / (2 * R₁) + r ^ 2 / (2 * R₂)) * (2 * π * r) =
      2 * π * sphereSphereReff R₁ R₂ * W D := by
  have hReff : 0 < sphereSphereReff R₁ R₂ := by
    unfold sphereSphereReff
    exact div_pos (mul_pos hR₁ hR₂) (add_pos hR₁ hR₂)
  have hmain := derjaguinForce_eq f W (Reff := sphereSphereReff R₁ R₂) hReff hForce hIntegrable
    hDecay
  rw [← hmain]
  unfold derjaguinForce
  refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
  show f (D + r ^ 2 / (2 * R₁) + r ^ 2 / (2 * R₂)) * (2 * π * r) =
    f (paraboloidGap D (sphereSphereReff R₁ R₂) r) * (2 * π * r)
  rw [sphereSphere_gap_eq D r hR₁ hR₂]

/-- PS-109.7: Derjaguin force between a sphere of radius `R` (paraboloidal form) and a flat plane:
`F(D) = 2π R W(D)`. -/
theorem derjaguinForce_spherePlane (f W : ℝ → ℝ) {D R : ℝ} (hR : 0 < R)
    (hForce : ∀ h ∈ Ici D, HasDerivAt W (-f h) h) (hIntegrable : IntegrableOn f (Ioi D))
    (hDecay : Tendsto W atTop (𝓝 0)) :
    ∫ r in Ioi (0 : ℝ), f (D + r ^ 2 / (2 * R)) * (2 * π * r) = 2 * π * R * W D :=
  derjaguinForce_eq f W hR hForce hIntegrable hDecay

/-- PS-109.8: the sphere–plane radius is the plane limit of the sphere–sphere one:
`R₁R₂/(R₁+R₂) → R₁` as `R₂ → ∞`. -/
theorem sphereSphereReff_tendsto_plane (R₁ : ℝ) :
    Tendsto (fun R₂ => sphereSphereReff R₁ R₂) atTop (𝓝 R₁) := by
  have h0 : Tendsto (fun R₂ : ℝ => R₁ / (1 + R₁ * R₂⁻¹)) atTop (𝓝 (R₁ / (1 + R₁ * 0))) :=
    tendsto_const_nhds.div
      (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)) (by simp)
  rw [mul_zero, add_zero, div_one] at h0
  refine Tendsto.congr' ?_ h0
  filter_upwards [eventually_gt_atTop (max 0 (-R₁))] with R₂ hR₂
  have hpos : 0 < R₂ := lt_of_le_of_lt (le_max_left _ _) hR₂
  have hsum : R₁ + R₂ ≠ 0 := by
    have := lt_of_le_of_lt (le_max_right _ _) hR₂
    intro h
    linarith
  have hsplit : 1 + R₁ * R₂⁻¹ = (R₁ + R₂) * R₂⁻¹ := by
    rw [add_mul, mul_inv_cancel₀ hpos.ne']
    ring
  have hden : 1 + R₁ * R₂⁻¹ ≠ 0 := by
    rw [hsplit]
    exact mul_ne_zero hsum (inv_ne_zero hpos.ne')
  have hc : R₂ * R₂⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  show R₁ / (1 + R₁ * R₂⁻¹) = R₁ * R₂ / (R₁ + R₂)
  rw [div_eq_div_iff hden hsum, hsplit]
  linear_combination (-(R₁ * (R₁ + R₂))) * hc

end Coelestis.SoftMatter
