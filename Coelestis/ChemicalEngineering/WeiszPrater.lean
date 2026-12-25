import ChemPaperLib.ChemicalEngineering.Transport
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
* CE-11.9–10: for `u'' = φ² u` the combinations `u' cosh φx − φ u sinh φx` and
  `u' sinh φx − φ u cosh φx` are constant on `[0, 1]`, so `φ u = φ u(0) cosh φx + u'(0) sinh φx`;
  the slab uses `u = c`, the sphere `u = r c`; the boundary values fix the constant and the
  fundamental theorem of calculus gives the means.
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

/-- Proof helper for CE-11.9 and CE-11.10: on `[0, 1]`, a solution of `u'' = φ² u` satisfies
`φ u(x) = φ u(0) cosh(φ x) + u'(0) sinh(φ x)`. Both Wronskian-type combinations
`u' cosh − φ u sinh` and `u' sinh − φ u cosh` have zero derivative. -/
theorem thiele_linear_solution {φ : ℝ} {u u' : ℝ → ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc 0 1) x)
    (hu' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u' (φ ^ 2 * u x) (Icc 0 1) x) :
    ∀ x ∈ Icc (0 : ℝ) 1, φ * u x = φ * u 0 * cosh (φ * x) + u' 0 * sinh (φ * x) := by
  have hlin : ∀ x, HasDerivAt (fun y => φ * y) φ x := fun x => by
    simpa using (hasDerivAt_id' (x := x)).const_mul φ
  have hcosh : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun y => cosh (φ * y)) (sinh (φ * x) * φ) (Icc 0 1) x :=
    fun x _ => ((hlin x).cosh).hasDerivWithinAt
  have hsinh : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun y => sinh (φ * y)) (cosh (φ * x) * φ) (Icc 0 1) x :=
    fun x _ => ((hlin x).sinh).hasDerivWithinAt
  set P : ℝ → ℝ := fun y => u' y * cosh (φ * y) - φ * u y * sinh (φ * y) with hP
  set Q : ℝ → ℝ := fun y => u' y * sinh (φ * y) - φ * u y * cosh (φ * y) with hQ
  have hPd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt P 0 (Icc 0 1) x := by
    intro x hx
    have h := ((hu' x hx).fun_mul (hcosh x hx)).fun_sub
      (((hu x hx).const_mul φ).fun_mul (hsinh x hx))
    convert h using 1
    ring
  have hQd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Q 0 (Icc 0 1) x := by
    intro x hx
    have h := ((hu' x hx).fun_mul (hsinh x hx)).fun_sub
      (((hu x hx).const_mul φ).fun_mul (hcosh x hx))
    convert h using 1
    ring
  have hconst : ∀ {F : ℝ → ℝ}, (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F 0 (Icc 0 1) x) →
      ∀ x ∈ Icc (0 : ℝ) 1, F x = F 0 := by
    intro F hF
    refine constant_of_has_deriv_right_zero
      (fun x hx => (hF x hx).continuousWithinAt) (fun x hx => ?_)
    refine (hF x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl)
  intro x hx
  have hPx := hconst hPd x hx
  have hQx := hconst hQd x hx
  simp only [hP, hQ, mul_zero, cosh_zero, sinh_zero, mul_one] at hPx hQx
  have hid : cosh (φ * x) ^ 2 - sinh (φ * x) ^ 2 = 1 := cosh_sq_sub_sinh_sq (φ * x)
  have key : φ * u x = (u' x * cosh (φ * x) - φ * u x * sinh (φ * x)) * sinh (φ * x) -
      (u' x * sinh (φ * x) - φ * u x * cosh (φ * x)) * cosh (φ * x) := by
    linear_combination (-(φ * u x)) * hid
  rw [key, hPx, hQx]
  ring

/-- **CE-11.9** Slab effectiveness factor from the reaction–diffusion boundary-value problem
(CE-02). In the dimensionless slab coordinate `x ∈ [0, 1]` (centre `0`, surface `1`) a
first-order reaction with Thiele modulus `φ > 0` gives `c'' = φ² c`, with symmetry `c'(0) = 0`
and surface concentration `c(1) = 1`. Every such twice-differentiable profile is
`c(x) = cosh(φ x)/cosh φ`, and the effectiveness factor (mean rate over surface rate)
`∫₀¹ c` equals `etaSlab φ = tanh φ/φ`. -/
theorem slab_effectiveness_of_bvp {φ : ℝ} (hφ : 0 < φ) {c c' : ℝ → ℝ}
    (hc : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c (c' x) (Icc 0 1) x)
    (hc' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c' (φ ^ 2 * c x) (Icc 0 1) x)
    (hsym : c' 0 = 0) (hsurf : c 1 = 1) :
    (∀ x ∈ Icc (0 : ℝ) 1, c x = cosh (φ * x) / cosh φ) ∧
      ∫ x in (0 : ℝ)..1, c x = ChemPaperLib.ChemicalEngineering.Transport.etaSlab φ := by
  have hcosh0 : 0 < cosh φ := cosh_pos φ
  have hW := thiele_linear_solution hc hc'
  have hprof : ∀ x ∈ Icc (0 : ℝ) 1, c x = c 0 * cosh (φ * x) := by
    intro x hx
    have h := hW x hx
    rw [hsym, zero_mul, add_zero] at h
    have h' : φ * (c x - c 0 * cosh (φ * x)) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hφ.ne')
  have hc0 : c 0 = 1 / cosh φ := by
    have h := hprof 1 (right_mem_Icc.mpr zero_le_one)
    rw [hsurf, mul_one] at h
    field_simp
    linarith
  have hexp : ∀ x ∈ Icc (0 : ℝ) 1, c x = cosh (φ * x) / cosh φ := by
    intro x hx
    rw [hprof x hx, hc0]
    ring
  refine ⟨hexp, ?_⟩
  have hcongr : ∫ x in (0 : ℝ)..1, c x = ∫ x in (0 : ℝ)..1, cosh (φ * x) / cosh φ :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx
      exact hexp x hx
  rw [hcongr]
  have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y => sinh (φ * y) / (φ * cosh φ))
      (cosh (φ * x) / cosh φ) x := by
    intro x _
    have h := (((hasDerivAt_id' (x := x)).const_mul φ).sinh).div_const (φ * cosh φ)
    convert h using 1
    field_simp
  have hint : IntervalIntegrable (fun x => cosh (φ * x) / cosh φ) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x => cosh (φ * x) / cosh φ).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [mul_one, mul_zero, sinh_zero, zero_div, sub_zero,
    ChemPaperLib.ChemicalEngineering.Transport.etaSlab, tanh_eq_sinh_div_cosh]
  field_simp

/-- **CE-11.10** Spherical effectiveness factor from the reaction–diffusion boundary-value
problem (CE-02). In the dimensionless radius `r ∈ [0, 1]` a first-order reaction gives
`(1/r²)(r² c')' = φ² c`, written as `r c'' + 2 c' = φ² r c` so that it also holds at the centre,
with surface concentration `c(1) = 1`. Every such profile, twice differentiable on the closed
ball radius `[0, 1]`, is `c(r) = sinh(φ r)/(r sinh φ)` for `0 < r ≤ 1`, and the effectiveness
factor (volume-averaged rate over surface rate) `3 ∫₀¹ r² c` equals
`etaSphere φ = (3/φ)(coth φ − 1/φ)`. -/
theorem sphere_effectiveness_of_bvp {φ : ℝ} (hφ : 0 < φ) {c c' c'' : ℝ → ℝ}
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c (c' r) (Icc 0 1) r)
    (hc' : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c' (c'' r) (Icc 0 1) r)
    (hode : ∀ r ∈ Icc (0 : ℝ) 1, r * c'' r + 2 * c' r = φ ^ 2 * r * c r)
    (hsurf : c 1 = 1) :
    (∀ r ∈ Ioc (0 : ℝ) 1, c r = sinh (φ * r) / (r * sinh φ)) ∧
      3 * ∫ r in (0 : ℝ)..1, r ^ 2 * c r = etaSphere φ := by
  have hsinh0 : 0 < sinh φ := sinh_pos_iff.mpr hφ
  set u : ℝ → ℝ := fun r => r * c r with hu
  set u' : ℝ → ℝ := fun r => c r + r * c' r with hu'
  have hud : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' r) (Icc 0 1) r := by
    intro r hr
    have h := (hasDerivAt_id' (x := r)).hasDerivWithinAt.fun_mul (hc r hr)
    convert h using 1
    simp [hu']
  have hu'd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u' (φ ^ 2 * u r) (Icc 0 1) r := by
    intro r hr
    have h := (hc r hr).fun_add ((hasDerivAt_id' (x := r)).hasDerivWithinAt.fun_mul (hc' r hr))
    convert h using 1
    simp only [hu, one_mul]
    linear_combination -(hode r hr)
  have hW := thiele_linear_solution hud hu'd
  have hprof : ∀ r ∈ Icc (0 : ℝ) 1, φ * (r * c r) = c 0 * sinh (φ * r) := by
    intro r hr
    have h := hW r hr
    simp only [hu, hu', zero_mul, mul_zero, zero_add, add_zero] at h
    exact h
  have hc0 : c 0 = φ / sinh φ := by
    have h := hprof 1 (right_mem_Icc.mpr zero_le_one)
    simp only [hsurf, mul_one] at h
    rw [eq_div_iff hsinh0.ne']
    linarith
  have hru : ∀ r ∈ Icc (0 : ℝ) 1, r * c r = sinh (φ * r) / sinh φ := by
    intro r hr
    have h := hprof r hr
    rw [hc0, div_mul_eq_mul_div, eq_div_iff hsinh0.ne'] at h
    rw [eq_div_iff hsinh0.ne']
    have h' : φ * (r * c r * sinh φ - sinh (φ * r)) = 0 := by
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hφ.ne')
  refine ⟨fun r hr => ?_, ?_⟩
  · have h := hru r (Ioc_subset_Icc_self hr)
    rw [eq_div_iff (mul_pos hr.1 hsinh0).ne', ← mul_assoc, mul_comm (c r) r, h,
      div_mul_cancel₀ _ hsinh0.ne']
  have hcongr : ∫ r in (0 : ℝ)..1, r ^ 2 * c r =
      ∫ r in (0 : ℝ)..1, r * sinh (φ * r) / sinh φ :=
    intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le zero_le_one] at hr
      rw [sq, mul_assoc, hru r hr]
      ring
  rw [hcongr]
  have hF : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun y => (y * cosh (φ * y) / φ - sinh (φ * y) / φ ^ 2) / sinh φ)
      (r * sinh (φ * r) / sinh φ) r := by
    intro r _
    have hl : HasDerivAt (fun y => φ * y) φ r := by
      simpa using (hasDerivAt_id' (x := r)).const_mul φ
    have h := ((((hasDerivAt_id' (x := r)).fun_mul hl.cosh).div_const φ).fun_sub
      (hl.sinh.div_const (φ ^ 2))).div_const (sinh φ)
    convert h using 1
    field_simp <;> ring
  have hint : IntervalIntegrable (fun r => r * sinh (φ * r) / sinh φ) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun r => r * sinh (φ * r) / sinh φ).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [mul_one, mul_zero, sinh_zero, zero_div, sub_zero, cosh_zero, etaSphere]
  field_simp

end Coelestis.ChemicalEngineering
