import ChemPaperLib.ChemicalEngineering.Transport
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# CE-11 · Weisz–Prater criterion for internal diffusion limitation (proof)

Proofs of the statements in `CoelestisStatements/ChemicalEngineering/WeiszPrater.lean`, under the
same names. Catalogue id CE-11. The spherical effectiveness factor `etaSphere`, its single-fraction
form and `0 < η < 1` are reused from FormalChem M3-Transport (CE-02).

**Proof sketch.**
* CE-11.1: `φ² = R² k c_s^(n−1)/D_eff` and `c_s^n = c_s^(n−1) c_s`.
* CE-11.2: `η φ² = 3φ(coth φ − 1/φ) = 3(φ coth φ − 1)`.
* CE-11.3: `d/dφ [φ coth φ] = (sinh φ cosh φ − φ)/sinh² φ > 0`, since `sinh 2φ > 2φ`.
* CE-11.4: with `η = 3(φ cosh φ − sinh φ)/(φ² sinh φ)` the bound is
  `g(φ) = (15 + φ²)(φ cosh φ − sinh φ) − 5φ² sinh φ > 0`. Here `g(0) = 0` and
  `g′ = φ p`, `p = (φ² + 3) sinh φ − 3φ cosh φ`, `p(0) = 0`, `p′ = φ (φ cosh φ − sinh φ)`, and
  `(φ cosh φ − sinh φ)′ = φ sinh φ > 0`; three monotonicity steps give `g > 0`.
* CE-11.5–6: `η(15 + φ²) > 15` rearranges to `1 − η < η φ²/15`; with CE-11.1 at `n = 1`.
* CE-11.7: `η < 3/φ ⇔ φ(cosh φ − sinh φ) = φ e^{−φ} < sinh φ`, true since `φ < sinh φ`.
* CE-11.8: `η · C_WP = (ηφ)² < 9`.
-/

namespace Coelestis.ChemicalEngineering

set_option autoImplicit false

open Real Set
open ChemPaperLib.ChemicalEngineering.Transport (etaSphere etaSphere_eq_frac etaSphere_pos
  etaSphere_lt_one)

/-- Generalized Thiele modulus of a sphere of radius `R` for `n`-th order kinetics
`r = k c^n`: `φ = R √(k c_s^(n−1) / D_eff)` (`c_s` the surface concentration). For `n = 1` it is the
first-order modulus `R √(k/D_eff)` used by CE-02 (`etaSphere`). -/
noncomputable def thieleModulus (R k D cs n : ℝ) : ℝ := R * Real.sqrt (k * cs ^ (n - 1) / D)

/-- Weisz–Prater observable modulus `C_WP = r_obs R² / (D_eff c_s)`, built only from the observed
volumetric rate `r_obs`, the particle radius `R`, the effective diffusivity `D_eff` and the surface
concentration `c_s`. -/
noncomputable def weiszPraterModulus (robs R D cs : ℝ) : ℝ := robs * R ^ 2 / (D * cs)

/-- Weisz–Prater modulus of a first-order sphere as a function of the Thiele modulus:
`C_WP(φ) = η(φ) φ²` with `η = etaSphere` from CE-02. -/
noncomputable def weiszPraterSphere (φ : ℝ) : ℝ := etaSphere φ * φ ^ 2

/-- If `f 0 = 0` and `f' > 0` on `(0, ∞)`, then `f > 0` on `(0, ∞)`. -/
private theorem wp_pos_of_pos_deriv {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hzero : f 0 = 0) (hd : ∀ x > 0, 0 < d x) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have hm := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    (f := f) (fun u _ => (hf u).continuousAt.continuousWithinAt) (fun u hu => by
      rw [(hf u).deriv]
      exact hd u (by simpa using hu))
  simpa only [hzero] using hm (show (0 : ℝ) ∈ Ici 0 by simp) hx.le hx

/-- `x cosh x − sinh x > 0` for `x > 0`. -/
private theorem wp_helper_pos {x : ℝ} (hx : 0 < x) : 0 < x * cosh x - sinh x := by
  apply wp_pos_of_pos_deriv (f := fun u => u * cosh u - sinh u) (d := fun u => u * sinh u) _
    (by simp) (fun u hu => mul_pos hu (sinh_pos_iff.mpr hu)) hx
  intro u
  exact (((hasDerivAt_id u).fun_mul (hasDerivAt_cosh u)).fun_sub (hasDerivAt_sinh u)).congr_deriv
    (by simp)

/-- `(x² + 3) sinh x − 3 x cosh x > 0` for `x > 0`. -/
private theorem wp_p_pos {x : ℝ} (hx : 0 < x) : 0 < (x ^ 2 + 3) * sinh x - 3 * x * cosh x := by
  apply wp_pos_of_pos_deriv (f := fun u => (u ^ 2 + 3) * sinh u - 3 * u * cosh u)
    (d := fun u => u * (u * cosh u - sinh u)) _ (by simp)
    (fun u hu => mul_pos hu (wp_helper_pos hu)) hx
  intro u
  apply (((((hasDerivAt_id u).fun_pow 2).add_const 3).fun_mul (hasDerivAt_sinh u)).fun_sub
    (((hasDerivAt_id u).const_mul 3).fun_mul (hasDerivAt_cosh u))).congr_deriv
  simp
  ring

/-- `(15 + x²)(x cosh x − sinh x) − 5 x² sinh x > 0` for `x > 0`. -/
private theorem wp_g_pos {x : ℝ} (hx : 0 < x) :
    0 < (15 + x ^ 2) * (x * cosh x - sinh x) - 5 * x ^ 2 * sinh x := by
  apply wp_pos_of_pos_deriv (f := fun u => (15 + u ^ 2) * (u * cosh u - sinh u) - 5 * u ^ 2 * sinh u)
    (d := fun u => u * ((u ^ 2 + 3) * sinh u - 3 * u * cosh u)) _ (by simp)
    (fun u hu => mul_pos hu (wp_p_pos hu)) hx
  intro u
  apply ((((hasDerivAt_id u).fun_pow 2).const_add 15).fun_mul
    (((hasDerivAt_id u).fun_mul (hasDerivAt_cosh u)).fun_sub (hasDerivAt_sinh u))).fun_sub
    ((((hasDerivAt_id u).fun_pow 2).const_mul 5).fun_mul (hasDerivAt_sinh u)) |>.congr_deriv
  simp
  ring

/-- **CE-11.1** Observable identity. If the observed rate is `r_obs = η k c_s^n` (effectiveness
factor `η`, any real order `n`), then `C_WP = r_obs R²/(D_eff c_s) = η φ²` with the generalized
Thiele modulus `φ = R √(k c_s^(n−1)/D_eff)`. -/
theorem weiszPrater_eq_eta_mul_thiele_sq {R k D cs n η robs : ℝ} (hR : 0 < R) (hk : 0 < k)
    (hD : 0 < D) (hcs : 0 < cs) (hobs : robs = η * k * cs ^ n) :
    weiszPraterModulus robs R D cs = η * thieleModulus R k D cs n ^ 2 := by
  have hnn : 0 ≤ k * cs ^ (n - 1) / D := by positivity
  rw [weiszPraterModulus, thieleModulus, mul_pow, sq_sqrt hnn, hobs,
    rpow_sub_one hcs.ne']
  field_simp

/-- **CE-11.2** Closed form for a first-order sphere: `C_WP = η φ² = 3 (φ coth φ − 1)`. -/
theorem weiszPraterSphere_eq {φ : ℝ} (hφ : 0 < φ) :
    weiszPraterSphere φ = 3 * (φ * cosh φ / sinh φ - 1) := by
  have hs := (sinh_pos_iff.mpr hφ).ne'
  rw [weiszPraterSphere, etaSphere]
  field_simp

/-- **CE-11.3** For a first-order sphere `C_WP(φ)` is strictly increasing in `φ > 0`, so the
observed modulus determines the Thiele modulus and hence `η`. -/
theorem weiszPraterSphere_strictMonoOn : StrictMonoOn weiszPraterSphere (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun u => 3 * (u * cosh u / sinh u - 1))
      (3 * ((sinh x * cosh x - x) / sinh x ^ 2)) x := by
    have hs := (sinh_pos_iff.mpr hx).ne'
    apply ((((hasDerivAt_id x).fun_mul (hasDerivAt_cosh x)).fun_div (hasDerivAt_sinh x)
      hs).sub_const 1 |>.const_mul 3).congr_deriv
    simp only [id_eq, one_mul]
    congr 1
    field_simp
    linear_combination (-x) * cosh_sq_sub_sinh_sq x
  have hm : StrictMonoOn (fun u => 3 * (u * cosh u / sinh u - 1)) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    intro x hx
    have hp : 0 < x := interior_subset hx
    rw [(hd x hp).deriv]
    have h2 : 2 * x < sinh (2 * x) := self_lt_sinh_iff.mpr (by linarith)
    rw [sinh_two_mul] at h2
    have : 0 < sinh x * cosh x - x := by linarith
    positivity
  intro a ha b hb hab
  rw [weiszPraterSphere_eq ha, weiszPraterSphere_eq hb]
  exact hm ha hb hab

/-- **CE-11.4** Lower bound `η(φ) > 15/(15 + φ²)` for the first-order spherical effectiveness
factor, for every `φ > 0`. -/
theorem etaSphere_gt_pade {φ : ℝ} (hφ : 0 < φ) : 15 / (15 + φ ^ 2) < etaSphere φ := by
  have hs := sinh_pos_iff.mpr hφ
  have hg := wp_g_pos hφ
  rw [etaSphere_eq_frac hs.ne', ChemPaperLib.ChemicalEngineering.Transport.etaSphereFrac,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hg]

/-- **CE-11.5** Weisz–Prater bound in terms of the modulus: for every `φ > 0`,
`0 < 1 − η < C_WP/15` with `C_WP = η φ²`. -/
theorem one_sub_etaSphere_lt {φ : ℝ} (hφ : 0 < φ) :
    0 < 1 - etaSphere φ ∧ 1 - etaSphere φ < weiszPraterSphere φ / 15 := by
  refine ⟨sub_pos.mpr (etaSphere_lt_one hφ), ?_⟩
  have h := etaSphere_gt_pade hφ
  rw [div_lt_iff₀ (by positivity)] at h
  rw [weiszPraterSphere]
  linarith

/-- **CE-11.6** Weisz–Prater criterion from observables, first-order sphere. If the observed rate
is `r_obs = η k c_s` with `η = etaSphere(R √(k/D_eff))` and the observable modulus satisfies
`C_WP ≤ ε`, then `1 − ε/15 < η < 1`: a small `C_WP` means no significant pore-diffusion
limitation. -/
theorem weiszPrater_criterion_sphere {R k D cs robs ε : ℝ} (hR : 0 < R) (hk : 0 < k)
    (hD : 0 < D) (hcs : 0 < cs)
    (hobs : robs = etaSphere (thieleModulus R k D cs 1) * k * cs)
    (hC : weiszPraterModulus robs R D cs ≤ ε) :
    1 - ε / 15 < etaSphere (thieleModulus R k D cs 1) ∧
      etaSphere (thieleModulus R k D cs 1) < 1 := by
  have hφ : 0 < thieleModulus R k D cs 1 := by
    unfold thieleModulus
    exact mul_pos hR (sqrt_pos.mpr (by positivity))
  have hid := weiszPrater_eq_eta_mul_thiele_sq (n := 1) hR hk hD hcs
    (hobs.trans (by rw [rpow_one]))
  have hb := (one_sub_etaSphere_lt hφ).2
  rw [weiszPraterSphere, ← hid] at hb
  exact ⟨by linarith, etaSphere_lt_one hφ⟩

/-- **CE-11.7** Upper bound `η(φ) < 3/φ` for the first-order sphere, every `φ > 0`. -/
theorem etaSphere_lt_three_div {φ : ℝ} (hφ : 0 < φ) : etaSphere φ < 3 / φ := by
  have hs := sinh_pos_iff.mpr hφ
  have he : exp (-φ) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hsh : φ < sinh φ := self_lt_sinh_iff.mpr hφ
  have hcs := cosh_sub_sinh φ
  rw [etaSphere_eq_frac hs.ne', ChemPaperLib.ChemicalEngineering.Transport.etaSphereFrac,
    div_lt_div_iff₀ (by positivity) hφ]
  have : φ * (cosh φ - sinh φ) < sinh φ := by
    rw [hcs]; nlinarith
  nlinarith

/-- **CE-11.8** Strong-limitation side: `η < 9 / C_WP` for every `φ > 0`, so a large observable
modulus forces a small effectiveness factor. -/
theorem etaSphere_lt_nine_div_weiszPrater {φ : ℝ} (hφ : 0 < φ) :
    etaSphere φ < 9 / weiszPraterSphere φ := by
  have hη := etaSphere_pos hφ
  have h3 := etaSphere_lt_three_div hφ
  rw [lt_div_iff₀ hφ] at h3
  rw [weiszPraterSphere, lt_div_iff₀ (by positivity)]
  have hp := mul_pos hη hφ
  nlinarith [mul_pos (sub_pos.mpr h3) (add_pos (by norm_num : (0:ℝ) < 3) hp)]

end Coelestis.ChemicalEngineering
