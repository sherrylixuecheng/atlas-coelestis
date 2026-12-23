import Mathlib

/-!
# AM-27 · Whole-line comparison with a positive stationary GP profile

Use real amplitudes, unit kinetic coefficient, and a repulsive local
interaction. A strictly positive stationary profile with logarithmic
derivative w gives an exact energy gap: the square of v' − wv and the
quartic density gap. Equal masses remove the chemical potential term.
The logarithmic-derivative boundary term must vanish at both infinities.
This proves global minimality and uniqueness among nonnegative competitors
satisfying those conditions, conditional on a positive stationary profile.
-/

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology

namespace Coelestis.AMOPhysics

/-- Energy density with the convention that the stationary equation has
nonlinear coefficient g and the quartic energy has coefficient g/2. -/
noncomputable def gpRepulsiveDensity (V g u du : ℝ) : ℝ :=
  du ^ 2 + V * u ^ 2 + g / 2 * u ^ 4

/-- The nonlinear whole-line energy difference after subtracting the
chemical potential contribution. Writing the stationary equation in
logarithmic-derivative form makes the boundary term explicit. -/
theorem gp_positive_stationary_gap
    (u du v dv w dw V : ℝ → ℝ) (g μ : ℝ)
    (hLog : ∀ x, du x = w x * u x)
    (hRic : ∀ x, dw x = V x + g * u x ^ 2 - μ - w x ^ 2)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hv : ∀ x, HasDerivAt v (dv x) x)
    (hw : ∀ x, HasDerivAt w (dw x) x)
    (he : Integrable (fun x => gpRepulsiveDensity (V x) g (v x) (dv x) -
      gpRepulsiveDensity (V x) g (u x) (du x)))
    (hm : Integrable (fun x => v x ^ 2 - u x ^ 2))
    (hmass : (∫ x, v x ^ 2 - u x ^ 2) = 0)
    (hk : Integrable (fun x => (dv x - w x * v x) ^ 2))
    (hp : Integrable (fun x => g / 2 * (v x ^ 2 - u x ^ 2) ^ 2))
    (hLeft : Tendsto (fun x => w x * (v x ^ 2 - u x ^ 2)) atBot (𝓝 0))
    (hRight : Tendsto (fun x => w x * (v x ^ 2 - u x ^ 2)) atTop (𝓝 0)) :
    (∫ x, gpRepulsiveDensity (V x) g (v x) (dv x) -
      gpRepulsiveDensity (V x) g (u x) (du x)) =
      (∫ x, (dv x - w x * v x) ^ 2) +
      (∫ x, g / 2 * (v x ^ 2 - u x ^ 2) ^ 2) := by
  let e := fun x => gpRepulsiveDensity (V x) g (v x) (dv x) -
    gpRepulsiveDensity (V x) g (u x) (du x)
  let m := fun x => μ * (v x ^ 2 - u x ^ 2)
  let k := fun x => (dv x - w x * v x) ^ 2
  let p := fun x => g / 2 * (v x ^ 2 - u x ^ 2) ^ 2
  have hmi : Integrable m := hm.const_mul μ
  have hd (x : ℝ) : HasDerivAt (fun y => w y * (v y ^ 2 - u y ^ 2))
      (e x - m x - k x - p x) x := by
    apply ((hw x).mul (((hv x).pow 2).sub ((hu x).pow 2))).congr_deriv
    simp only [e, m, k, p, gpRepulsiveDensity, hLog x, hRic x, Nat.cast_ofNat,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one, Pi.pow_apply, Pi.sub_apply]
    ring
  have hz := integral_of_hasDerivAt_of_tendsto hd (((he.sub hmi).sub hk).sub hp) hLeft hRight
  change (∫ x, (e - m - k - p) x) = 0 - 0 at hz
  rw [integral_sub' (f := e - m - k) (g := p) ((he.sub hmi).sub hk) hp,
    integral_sub' (f := e - m) (g := k) (he.sub hmi) hk,
    integral_sub' (f := e) (g := m) he hmi] at hz
  have hzm : (∫ x, m x) = 0 := by
    simp [m, integral_const_mul, hmass]
  rw [hzm, sub_zero, sub_self] at hz
  change (∫ x, e x) = (∫ x, k x) + (∫ x, p x)
  linarith

/-- The energy gap is nonnegative for g ≥ 0. For g > 0, equality
forces the continuous nonnegative amplitudes to coincide everywhere. -/
private theorem gp_repulsive_gap_minimal_unique
    (u v k : ℝ → ℝ) (g E : ℝ) (hg : 0 ≤ g)
    (hu : Continuous u) (hv : Continuous v)
    (huPos : ∀ x, 0 ≤ u x) (hvPos : ∀ x, 0 ≤ v x)
    (hp : Integrable (fun x => g / 2 * (v x ^ 2 - u x ^ 2) ^ 2))
    (hK : ∀ x, 0 ≤ k x)
    (hGap : E = (∫ x, k x) + (∫ x, g / 2 * (v x ^ 2 - u x ^ 2) ^ 2)) :
    0 ≤ E ∧ (0 < g → E = 0 → v = u) := by
  have hKn := integral_nonneg (μ := volume) hK
  have hPn (x : ℝ) : 0 ≤ g / 2 * (v x ^ 2 - u x ^ 2) ^ 2 := by positivity
  have hPi := integral_nonneg (μ := volume) hPn
  refine ⟨by rw [hGap]; exact add_nonneg hKn hPi, ?_⟩
  intro hgPos hE
  have hPiZero : (∫ x, g / 2 * (v x ^ 2 - u x ^ 2) ^ 2) = 0 := by linarith
  have hAE := (integral_eq_zero_iff_of_nonneg hPn hp).mp hPiZero
  have hEqAE : v =ᵐ[volume] u := by
    filter_upwards [hAE] with x hx
    have hsq := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left
      (div_ne_zero hgPos.ne' (by norm_num)))
    have hd : v x ^ 2 = u x ^ 2 := sub_eq_zero.mp hsq
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hd).elim id (fun h => by linarith [huPos x, hvPos x])
  exact (Continuous.ae_eq_iff_eq volume hv hu).mp hEqAE

/-- Global comparison in the equal-mass class with the stated tail
conditions. For a repulsive interaction, equality identifies the
nonnegative competitor with the positive stationary profile. -/
theorem gp_positive_stationary_minimal_unique
    (u du v dv w dw V : ℝ → ℝ) (g μ : ℝ) (hg : 0 < g)
    (huPos : ∀ x, 0 < u x) (hvPos : ∀ x, 0 ≤ v x)
    (hLog : ∀ x, du x = w x * u x)
    (hRic : ∀ x, dw x = V x + g * u x ^ 2 - μ - w x ^ 2)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hv : ∀ x, HasDerivAt v (dv x) x)
    (hw : ∀ x, HasDerivAt w (dw x) x)
    (he : Integrable (fun x => gpRepulsiveDensity (V x) g (v x) (dv x) -
      gpRepulsiveDensity (V x) g (u x) (du x)))
    (hm : Integrable (fun x => v x ^ 2 - u x ^ 2))
    (hmass : (∫ x, v x ^ 2 - u x ^ 2) = 0)
    (hk : Integrable (fun x => (dv x - w x * v x) ^ 2))
    (hp : Integrable (fun x => g / 2 * (v x ^ 2 - u x ^ 2) ^ 2))
    (hLeft : Tendsto (fun x => w x * (v x ^ 2 - u x ^ 2)) atBot (𝓝 0))
    (hRight : Tendsto (fun x => w x * (v x ^ 2 - u x ^ 2)) atTop (𝓝 0)) :
    let E := ∫ x, gpRepulsiveDensity (V x) g (v x) (dv x) -
      gpRepulsiveDensity (V x) g (u x) (du x)
    0 ≤ E ∧ (E = 0 → v = u) := by
  let E := ∫ x, gpRepulsiveDensity (V x) g (v x) (dv x) -
    gpRepulsiveDensity (V x) g (u x) (du x)
  have hGap := gp_positive_stationary_gap u du v dv w dw V g μ hLog hRic hu hv hw
    he hm hmass hk hp hLeft hRight
  obtain ⟨hMin, hUnique⟩ := gp_repulsive_gap_minimal_unique u v
    (fun x => (dv x - w x * v x) ^ 2) g E hg.le
    (continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt)
    (fun x => (huPos x).le) hvPos hp (fun _ => sq_nonneg _) hGap
  exact ⟨hMin, hUnique hg⟩

end Coelestis.AMOPhysics
