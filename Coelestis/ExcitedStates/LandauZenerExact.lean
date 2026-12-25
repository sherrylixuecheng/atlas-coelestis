import Coelestis.ExcitedStates.LandauZenerTwoLevel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# ES-09 · Exact Landau–Zener formula

Setting. The diabatic two-level equations `iħ ċ₁ = (αt/2) c₁ + V c₂`,
`iħ ċ₂ = V c₁ − (αt/2) c₂` (`IsLandauZenerSolution`, from `LandauZenerTwoLevel`), with
`ħ > 0`, sweep rate `α ≠ 0` and real coupling `V` as explicit parameters.

Main result (`landauZener_survival_exact`). Every solution with `|c₁(0)|² + |c₂(0)|² = 1`
and `c₂(t) → 0` as `t → −∞` satisfies `|c₁(t)|² → 1` as `t → −∞` and
`|c₁(t)|² → exp(−2πV²/(ħ|α|))` as `t → +∞`. Such a scattering solution exists
(`landauZener_exists_scattering`), and every initial value problem at a finite time has a
global solution (`landauZener_exists_solution`; uniqueness is `landauZener_unique`).

Note on the limits. The amplitudes themselves have no limits as `t → ±∞` (they carry the
diabatic phase `e^{∓iαt²/(4ħ)}` and a logarithmic phase `|t|^{∓iV²/(ħ|α|)}`); the theorem is
about the moduli, which do converge.

Proof.
1. Structure: the Wronskian `c₁d₂ − c₂d₁` of two solutions is constant (`H(t)` is
   traceless), `t ↦ (c₁(−t), −c₂(−t))` is again a solution, and time rescaling, complex
   conjugation and `ħ`-removal reduce everything to the scaled system `ħ = 1`, `α = 2`,
   coupling `g`.
2. Connection formula (`landauZener_connection`): for a normalized solution with
   `c₂(−∞) = 0`, the Wronskian with its reflection, evaluated at `t = 0` and as `t → +∞`,
   gives `|c₁(+∞)|² = (|c₁(0)|² − |c₂(0)|²)²`. No asymptotic expansion is needed.
3. An explicit solution (`lzExact_isSolution`): with `ω = e^{iπ/4}`, `δ = g²/2` and
   `G(r) = r^{iδ} e^{−r²/4}`, the absolutely convergent integrals
   `U₂(t) = ∫₀^∞ e^{ωrt} G(r) dr` and
   `U₁(t) = −igω⁻¹ ∫₀^∞ (e^{ωrt} − 1) G(r)/r dr + (iω/g) ∫₀^∞ r G(r) dr`
   give the solution `c = e^{−it²/2} U` (Laplace-type representation; differentiation under
   the integral sign and one integration by parts in `r`).
4. `|c₂(t)| ≤ √2/|t|` for `t < 0`, so `c₂(−∞) = 0` (`lzExactSol₂_tendsto_atBot`).
5. At `t = 0` the integrals are Gamma functions; the reflection formula gives
   `|c₁(0)|² = π/sinh(πg²/4)` and `|c₂(0)|² = π/cosh(πg²/4)`.
6. Any normalized solution with `c₂(−∞) = 0` has vanishing Wronskian with the explicit one,
   hence the same ratio `|c₂(0)|²/|c₁(0)|² = tanh(πg²/4)`, and step 2 gives
   `((cosh − sinh)/(cosh + sinh))² = exp(−πg²) = exp(−2πV²/(ħ|α|))`.

Not covered: operator-theoretic scattering theory (wave operators, completeness), the
phases of the transition amplitudes, and other sweep profiles.

Catalogue id: ES-09. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ExcitedStates

open Complex Filter Topology MeasureTheory Set
open scoped ComplexConjugate Real

/-! ### Structural lemmas for the Landau–Zener equations -/

/-- The Wronskian `c₁ d₂ − c₂ d₁` of two solutions is constant (`H(t)` is traceless). -/
theorem landauZener_wronskian_const {hbar alpha V : ℝ} {c₁ c₂ d₁ d₂ : ℝ → ℂ}
    (hSolC : IsLandauZenerSolution hbar alpha V c₁ c₂)
    (hSolD : IsLandauZenerSolution hbar alpha V d₁ d₂) (s t : ℝ) :
    c₁ t * d₂ t - c₂ t * d₁ t = c₁ s * d₂ s - c₂ s * d₁ s := by
  have hDeriv : ∀ u, HasDerivAt (fun u => c₁ u * d₂ u - c₂ u * d₁ u) 0 u := by
    intro u
    obtain ⟨hc₁, hc₂⟩ := hSolC u
    obtain ⟨hd₁, hd₂⟩ := hSolD u
    exact ((hc₁.mul hd₂).sub (hc₂.mul hd₁)).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun u => (hDeriv u).differentiableAt)
    (fun u => (hDeriv u).deriv) t s

/-- Reflection symmetry: `t ↦ (c₁(−t), −c₂(−t))` is again a solution. -/
theorem landauZener_reflect {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) :
    IsLandauZenerSolution hbar alpha V (fun t => c₁ (-t)) (fun t => -c₂ (-t)) := by
  intro t
  obtain ⟨h₁, h₂⟩ := hSol (-t)
  have hN : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
  refine ⟨(h₁.scomp t hN).congr_deriv ?_, (h₂.scomp t hN).neg.congr_deriv ?_⟩
  · simp only [real_smul]; push_cast; ring
  · simp only [real_smul]; push_cast; ring

/-- Time rescaling `t ↦ κ t` maps solutions for `(α, V)` to solutions for `(α κ², V κ)`. -/
theorem landauZener_comp_mul {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) (κ : ℝ) :
    IsLandauZenerSolution hbar (alpha * κ ^ 2) (V * κ) (fun t => c₁ (κ * t))
      (fun t => c₂ (κ * t)) := by
  intro t
  obtain ⟨h₁, h₂⟩ := hSol (κ * t)
  have hK : HasDerivAt (fun x : ℝ => κ * x) (κ * 1) t := (hasDerivAt_id t).const_mul κ
  refine ⟨(h₁.scomp t hK).congr_deriv ?_, (h₂.scomp t hK).congr_deriv ?_⟩
  · simp only [real_smul]; push_cast; ring
  · simp only [real_smul]; push_cast; ring

/-- Complex conjugation maps solutions for `(α, V)` to solutions for `(−α, −V)`. -/
theorem landauZener_conj {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) :
    IsLandauZenerSolution hbar (-alpha) (-V) (fun t => conj (c₁ t)) (fun t => conj (c₂ t)) := by
  intro t
  obtain ⟨h₁, h₂⟩ := hSol t
  refine ⟨h₁.star.congr_deriv ?_, h₂.star.congr_deriv ?_⟩
  · simp only [star_def, map_mul, map_add, map_neg, map_div₀, conj_I, conj_ofReal, map_ofNat]
    push_cast; ring
  · simp only [star_def, map_mul, map_sub, map_neg, map_div₀, conj_I, conj_ofReal, map_ofNat]
    push_cast; ring

/-- Removing `ħ`: the equations for `(ħ, α, V)` are those for `(1, α/ħ, V/ħ)`. -/
theorem landauZener_hbar_iff {hbar alpha V : ℝ} (hHbar : hbar ≠ 0) {c₁ c₂ : ℝ → ℂ} :
    IsLandauZenerSolution hbar alpha V c₁ c₂ ↔
      IsLandauZenerSolution 1 (alpha / hbar) (V / hbar) c₁ c₂ := by
  have hH : (hbar : ℂ) ≠ 0 := by exact_mod_cast hHbar
  have hE₁ : ∀ (t : ℝ) (a b : ℂ), -(I / hbar) * ((alpha : ℂ) * t / 2 * a + (V : ℂ) * b) =
      -(I / ((1 : ℝ) : ℂ)) * (((alpha / hbar : ℝ) : ℂ) * t / 2 * a + ((V / hbar : ℝ) : ℂ) * b) := by
    intro t a b; push_cast; field_simp
  have hE₂ : ∀ (t : ℝ) (a b : ℂ), -(I / hbar) * ((V : ℂ) * a - (alpha : ℂ) * t / 2 * b) =
      -(I / ((1 : ℝ) : ℂ)) * (((V / hbar : ℝ) : ℂ) * a - ((alpha / hbar : ℝ) : ℂ) * t / 2 * b) := by
    intro t a b; push_cast; field_simp
  simp only [IsLandauZenerSolution, hE₁, hE₂]

/-- Linear combinations of solutions are solutions. -/
theorem landauZener_linear {hbar alpha V : ℝ} {c₁ c₂ d₁ d₂ : ℝ → ℂ}
    (hSolC : IsLandauZenerSolution hbar alpha V c₁ c₂)
    (hSolD : IsLandauZenerSolution hbar alpha V d₁ d₂) (a b : ℂ) :
    IsLandauZenerSolution hbar alpha V (fun t => a * c₁ t + b * d₁ t)
      (fun t => a * c₂ t + b * d₂ t) := by
  intro t
  obtain ⟨hc₁, hc₂⟩ := hSolC t
  obtain ⟨hd₁, hd₂⟩ := hSolD t
  exact ⟨((hc₁.const_mul a).add (hd₁.const_mul b)).congr_deriv (by ring),
    ((hc₂.const_mul a).add (hd₂.const_mul b)).congr_deriv (by ring)⟩

/-- Connection formula. For a normalized solution whose second amplitude vanishes as
`t → −∞`, the Wronskian with its reflection, evaluated at `t = 0` and as `t → +∞`, gives
`|c₁(+∞)|² = (|c₁(0)|² − |c₂(0)|²)²`. -/
theorem landauZener_connection {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂)
    (hNorm : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1) (hIn : Tendsto c₂ atBot (𝓝 0)) :
    Tendsto (fun t => ‖c₁ t‖ ^ 2) atTop (𝓝 ((‖c₁ 0‖ ^ 2 - ‖c₂ 0‖ ^ 2) ^ 2)) := by
  have hW : ∀ t, c₁ t * -c₂ (-t) - c₂ t * c₁ (-t) = c₁ 0 * -c₂ (-0) - c₂ 0 * c₁ (-0) :=
    fun t => landauZener_wronskian_const hSol (landauZener_reflect hSol) 0 t
  simp only [neg_zero] at hW
  have hNormAll : ∀ t, ‖c₁ t‖ ^ 2 + ‖c₂ t‖ ^ 2 = 1 := by
    intro t; rw [landauZener_norm_conserved hSol 0 t]; exact hNorm
  have hRefl : Tendsto (fun t => c₂ (-t)) atTop (𝓝 0) := hIn.comp tendsto_neg_atTop_atBot
  have hBound : ∀ t, ‖c₁ t‖ ≤ 1 := by
    intro t
    have h := hNormAll t
    have h2 : ‖c₁ t‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖c₂ t‖]
    nlinarith [norm_nonneg (c₁ t)]
  have hProd : Tendsto (fun t => c₁ t * c₂ (-t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) (by simpa using hRefl.norm)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hBound t)
  have hQ : Tendsto (fun t => c₂ t * c₁ (-t)) atTop (𝓝 (2 * (c₁ 0 * c₂ 0))) := by
    have h := (hProd.neg).const_add (2 * (c₁ 0 * c₂ 0))
    rw [neg_zero, add_zero] at h
    refine h.congr fun t => ?_
    linear_combination (hW t)
  have hQn : Tendsto (fun t => ‖c₂ t * c₁ (-t)‖ ^ 2) atTop
      (𝓝 (4 * (‖c₁ 0‖ ^ 2 * ‖c₂ 0‖ ^ 2))) := by
    have h := hQ.norm.pow 2
    convert h using 2
    rw [norm_mul, norm_mul, Complex.norm_two]; ring
  have hR : Tendsto (fun t => ‖c₁ (-t)‖ ^ 2) atTop (𝓝 1) := by
    have h := ((hRefl.norm).pow 2).const_sub 1
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at h
    refine h.congr fun t => ?_
    linarith [hNormAll (-t)]
  have hC₂ : Tendsto (fun t => ‖c₂ t‖ ^ 2) atTop (𝓝 (4 * (‖c₁ 0‖ ^ 2 * ‖c₂ 0‖ ^ 2))) := by
    have h := hQn.div hR one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hR.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with t ht
    simp only [Pi.div_apply]
    rw [norm_mul, mul_pow, mul_div_assoc, div_self (ne_of_gt (by linarith)), mul_one]
  have h := hC₂.const_sub 1
  have hVal : 1 - 4 * (‖c₁ 0‖ ^ 2 * ‖c₂ 0‖ ^ 2) = (‖c₁ 0‖ ^ 2 - ‖c₂ 0‖ ^ 2) ^ 2 := by
    nlinarith [hNorm]
  rw [hVal] at h
  refine h.congr fun t => ?_
  linarith [hNormAll t]

/-! ### An explicit solution of the scaled equations (`ħ = 1`, `α = 2`) -/

/-- `ω = e^{iπ/4}` in Cartesian form. -/
noncomputable def lzOmega : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩

/-- The kernel `G(r) = r^{iδ} e^{−r²/4}` with `δ = g²/2`. -/
noncomputable def lzKernel (g r : ℝ) : ℂ :=
  (r : ℂ) ^ (I * ((g ^ 2 / 2 : ℝ) : ℂ)) * cexp (-(r : ℂ) ^ 2 / 4)

/-- `∫₀^∞ e^{ωrt} G(r) dr`. -/
noncomputable def lzExactU₂ (g t : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), cexp (lzOmega * r * t) * lzKernel g r

/-- `∫₀^∞ (e^{ωrt} − 1) G(r) / r dr`. -/
noncomputable def lzExactA (g t : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (cexp (lzOmega * r * t) - 1) * lzKernel g r / r

/-- `∫₀^∞ r G(r) dr`. -/
noncomputable def lzExactB (g : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (r : ℂ) * lzKernel g r

/-- First amplitude in the gauge `u = e^{it²/2} c`. -/
noncomputable def lzExactU₁ (g t : ℝ) : ℂ :=
  -(I * g * lzOmega⁻¹) * lzExactA g t + I * lzOmega / g * lzExactB g

/-- The explicit solution of the scaled Landau–Zener equations, first amplitude. -/
noncomputable def lzExactSol₁ (g t : ℝ) : ℂ :=
  cexp (-(I * (t : ℂ) ^ 2 / 2)) * lzExactU₁ g t

/-- The explicit solution of the scaled Landau–Zener equations, second amplitude. -/
noncomputable def lzExactSol₂ (g t : ℝ) : ℂ :=
  cexp (-(I * (t : ℂ) ^ 2 / 2)) * lzExactU₂ g t

private lemma lzOmega_sq : lzOmega ^ 2 = I := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [lzOmega, sq]
  nlinarith [h]

private lemma norm_lzOmega : ‖lzOmega‖ = 1 := by
  have h := congrArg norm lzOmega_sq
  rw [norm_pow, norm_I] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

private lemma lzOmega_ne_zero : lzOmega ≠ 0 := by
  intro h
  have h1 := norm_lzOmega
  rw [h, norm_zero] at h1
  norm_num at h1

private lemma lzOmega_mul_re (r t : ℝ) :
    (lzOmega * r * t).re = Real.sqrt 2 / 2 * (r * t) := by
  simp [lzOmega, Complex.mul_re, Complex.mul_im]
  ring

private lemma norm_cexp_omega_le (r t : ℝ) (hr : 0 ≤ r) :
    ‖cexp (lzOmega * r * t)‖ ≤ Real.exp (|t| * r) := by
  rw [Complex.norm_exp, lzOmega_mul_re]
  apply Real.exp_le_exp.2
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h1 : Real.sqrt 2 / 2 * t ≤ |t| := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 (le_abs_self t)),
      mul_nonneg (sub_nonneg.2 hs) (abs_nonneg t)]
  nlinarith [mul_le_mul_of_nonneg_right h1 hr]

private lemma norm_omega_mul (r t : ℝ) (hr : 0 ≤ r) : ‖lzOmega * r * t‖ = r * |t| := by
  rw [norm_mul, norm_mul, norm_lzOmega, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr, one_mul]

private lemma norm_cexp_omega_sub_one_le (r t : ℝ) (hr : 0 ≤ r) :
    ‖cexp (lzOmega * r * t) - 1‖ ≤ r * |t| * Real.exp (|t| * r) := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (lzOmega * r * t) 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one] at h
  rw [norm_omega_mul r t hr] at h
  calc _ ≤ r * |t| * Real.exp (r * |t|) := h
    _ = _ := by rw [mul_comm r |t|]

private lemma norm_lzKernel (g : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖lzKernel g r‖ = Real.exp (-r ^ 2 / 4) := by
  rw [lzKernel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.norm_exp]
  have hre : (-(r : ℂ) ^ 2 / 4).re = -r ^ 2 / 4 := by
    rw [show -(r : ℂ) ^ 2 / 4 = ((-r ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [hre, Complex.I_mul_re, Complex.ofReal_im, neg_zero, Real.rpow_zero, one_mul]

private lemma integrableOn_lzBound (T : ℝ) :
    IntegrableOn (fun r : ℝ => (1 + r) * Real.exp (T * r) * Real.exp (-r ^ 2 / 4)) (Ioi 0) := by
  have hI : Integrable (fun r : ℝ => Real.exp (2 * T ^ 2) *
      (Real.exp (-(1 / 8) * r ^ 2) + r * Real.exp (-(1 / 8) * r ^ 2))) :=
    ((integrable_exp_neg_mul_sq (by norm_num)).add
      (integrable_mul_exp_neg_mul_sq (by norm_num))).const_mul _
  refine Integrable.mono' hI.integrableOn
    ((by fun_prop : Continuous fun r : ℝ =>
      (1 + r) * Real.exp (T * r) * Real.exp (-r ^ 2 / 4)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
  have hr0 : 0 < r := hr
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexp : Real.exp (T * r) * Real.exp (-r ^ 2 / 4) ≤
      Real.exp (2 * T ^ 2) * Real.exp (-(1 / 8) * r ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (r - 4 * T)])
  calc (1 + r) * Real.exp (T * r) * Real.exp (-r ^ 2 / 4)
      = (1 + r) * (Real.exp (T * r) * Real.exp (-r ^ 2 / 4)) := by ring
    _ ≤ (1 + r) * (Real.exp (2 * T ^ 2) * Real.exp (-(1 / 8) * r ^ 2)) := by
      gcongr
    _ = _ := by ring

private lemma lz_integrableOn {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (T K : ℝ)
    (hle : ∀ r, 0 < r → ‖f r‖ ≤ K * ((1 + r) * Real.exp (T * r) * Real.exp (-r ^ 2 / 4))) :
    IntegrableOn f (Ioi 0) :=
  Integrable.mono' ((integrableOn_lzBound T).const_mul K)
    (hf.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hle))

private lemma lzKernel_hasDerivAt (g : ℝ) (hg : g ≠ 0) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (lzKernel g)
      (lzKernel g r * (I * ((g ^ 2 / 2 : ℝ) : ℂ) / r - r / 2)) r := by
  have hδ : (g ^ 2 / 2 : ℝ) ≠ 0 := by positivity
  have hc : I * ((g ^ 2 / 2 : ℝ) : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hδ)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 := hasDerivAt_ofReal_cpow_const hr.ne' hc
  have hId : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 r := (hasDerivAt_id r).ofReal_comp
  have h2 := ((hId.pow 2).neg.div_const 4).cexp
  refine (h1.mul h2).congr_deriv ?_
  rw [Complex.cpow_sub _ _ hrc, Complex.cpow_one]
  simp only [lzKernel, Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, mul_one]
  field_simp
  ring

private lemma lzKernel_continuousOn (g : ℝ) (hg : g ≠ 0) : ContinuousOn (lzKernel g) (Ioi 0) :=
  fun _ hr => (lzKernel_hasDerivAt g hg hr).continuousAt.continuousWithinAt

private noncomputable def lzExactD (g t : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (r : ℂ) * cexp (lzOmega * r * t) * lzKernel g r

private lemma lz_hasDerivAt_integral {F F' : ℝ → ℝ → ℂ} {t₀ : ℝ}
    (hcont : ∀ t, ContinuousOn (F t) (Ioi 0)) (hcont' : ContinuousOn (F' t₀) (Ioi 0))
    (hInt : IntegrableOn (F t₀) (Ioi 0))
    (hle : ∀ r, 0 < r → ∀ t, |t| ≤ |t₀| + 1 →
      ‖F' t r‖ ≤ (1 + r) * Real.exp ((|t₀| + 1) * r) * Real.exp (-r ^ 2 / 4))
    (hdiff : ∀ r, 0 < r → ∀ t, HasDerivAt (fun t => F t r) (F' t r) t) :
    HasDerivAt (fun t => ∫ r in Ioi (0 : ℝ), F t r) (∫ r in Ioi (0 : ℝ), F' t₀ r) t₀ := by
  have hball : ∀ t ∈ Metric.ball t₀ 1, |t| ≤ |t₀| + 1 := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have h1 := abs_sub_abs_le_abs_sub t t₀
    linarith
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (Metric.ball_mem_nhds t₀ one_pos)
    (Eventually.of_forall fun t => (hcont t).aestronglyMeasurable measurableSet_Ioi)
    hInt (hcont'.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun r hr t ht => hle r hr t (hball t ht)))
    (integrableOn_lzBound _)
    ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun r hr t _ => hdiff r hr t))).2

private lemma hasDerivAt_omega_mul (r t : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (lzOmega * r * t)) (cexp (lzOmega * r * t) * (lzOmega * r))
      t := by
  have h := (((hasDerivAt_id' t).ofReal_comp).const_mul (lzOmega * r)).cexp
  simpa using h

private lemma lz_exp_le (r T T' : ℝ) (hr : 0 ≤ r) (hT : T ≤ T') :
    Real.exp (T * r) ≤ Real.exp (T' * r) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hT hr)

private lemma integrableOn_U₂ (g : ℝ) (hg : g ≠ 0) (t : ℝ) :
    IntegrableOn (fun r : ℝ => cexp (lzOmega * r * t) * lzKernel g r) (Ioi 0) := by
  refine lz_integrableOn ((Continuous.continuousOn (by fun_prop)).mul
    (lzKernel_continuousOn g hg)) |t| 1 fun r hr => ?_
  rw [norm_mul, norm_lzKernel g hr]
  have h1 := norm_cexp_omega_le r t hr.le
  calc ‖cexp (lzOmega * r * t)‖ * Real.exp (-r ^ 2 / 4)
      ≤ Real.exp (|t| * r) * Real.exp (-r ^ 2 / 4) := by gcongr
    _ ≤ 1 * ((1 + r) * Real.exp (|t| * r) * Real.exp (-r ^ 2 / 4)) := by
      have := Real.exp_pos (|t| * r); have := Real.exp_pos (-r ^ 2 / 4)
      nlinarith [mul_pos (Real.exp_pos (|t| * r)) (Real.exp_pos (-r ^ 2 / 4))]

private lemma integrableOn_D (g : ℝ) (hg : g ≠ 0) (t : ℝ) :
    IntegrableOn (fun r : ℝ => (r : ℂ) * cexp (lzOmega * r * t) * lzKernel g r) (Ioi 0) := by
  refine lz_integrableOn (((Continuous.continuousOn (by fun_prop)).mul
    (Continuous.continuousOn (by fun_prop))).mul (lzKernel_continuousOn g hg)) |t| 1
    fun r hr => ?_
  rw [norm_mul, norm_mul, norm_lzKernel g hr, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]
  have h1 := norm_cexp_omega_le r t hr.le
  have h2 : r * ‖cexp (lzOmega * r * t)‖ ≤ (1 + r) * Real.exp (|t| * r) :=
    mul_le_mul (by linarith) h1 (norm_nonneg _) (by linarith)
  calc r * ‖cexp (lzOmega * r * t)‖ * Real.exp (-r ^ 2 / 4)
      ≤ (1 + r) * Real.exp (|t| * r) * Real.exp (-r ^ 2 / 4) := by gcongr
    _ = _ := by ring

private lemma integrableOn_B (g : ℝ) (hg : g ≠ 0) :
    IntegrableOn (fun r : ℝ => (r : ℂ) * lzKernel g r) (Ioi 0) := by
  have h := integrableOn_D g hg 0
  simpa using h

private lemma integrableOn_A (g : ℝ) (hg : g ≠ 0) (t : ℝ) :
    IntegrableOn (fun r : ℝ => (cexp (lzOmega * r * t) - 1) * lzKernel g r / r) (Ioi 0) := by
  have hc : ContinuousOn (fun r : ℝ => (cexp (lzOmega * r * t) - 1) * lzKernel g r / r)
      (Ioi 0) := by
    refine ((Continuous.continuousOn (by fun_prop)).mul (lzKernel_continuousOn g hg)).div
      (Continuous.continuousOn (by fun_prop)) fun r hr => ?_
    exact_mod_cast (show r ≠ 0 from (ne_of_gt hr))
  refine lz_integrableOn hc |t| |t| fun r hr => ?_
  rw [norm_div, norm_mul, norm_lzKernel g hr, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]
  have h1 := norm_cexp_omega_sub_one_le r t hr.le
  rw [div_le_iff₀ hr]
  calc ‖cexp (lzOmega * r * t) - 1‖ * Real.exp (-r ^ 2 / 4)
      ≤ r * |t| * Real.exp (|t| * r) * Real.exp (-r ^ 2 / 4) := by gcongr
    _ ≤ |t| * ((1 + r) * Real.exp (|t| * r) * Real.exp (-r ^ 2 / 4)) * r := by
      have hp := mul_pos (Real.exp_pos (|t| * r)) (Real.exp_pos (-r ^ 2 / 4))
      have ht := abs_nonneg t
      nlinarith [mul_nonneg (mul_nonneg ht hp.le) hr.le]

private lemma lzExactU₂_hasDerivAt (g : ℝ) (hg : g ≠ 0) (t₀ : ℝ) :
    HasDerivAt (lzExactU₂ g) (lzOmega * lzExactD g t₀) t₀ := by
  have h := lz_hasDerivAt_integral (t₀ := t₀)
    (F := fun t r => cexp (lzOmega * r * t) * lzKernel g r)
    (F' := fun t r => lzOmega * ((r : ℂ) * cexp (lzOmega * r * t) * lzKernel g r))
    (fun t => (Continuous.continuousOn (by fun_prop)).mul (lzKernel_continuousOn g hg))
    (continuousOn_const.mul (((Continuous.continuousOn (by fun_prop)).mul
      (Continuous.continuousOn (by fun_prop))).mul (lzKernel_continuousOn g hg)))
    (integrableOn_U₂ g hg t₀) ?_ ?_
  · rw [integral_const_mul] at h
    exact h
  · intro r hr t ht
    rw [norm_mul, norm_lzOmega, one_mul, norm_mul, norm_mul, norm_lzKernel g hr,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have h1 := (norm_cexp_omega_le r t hr.le).trans (lz_exp_le r _ _ hr.le ht)
    have h2 : r * ‖cexp (lzOmega * r * t)‖ ≤ (1 + r) * Real.exp ((|t₀| + 1) * r) :=
      mul_le_mul (by linarith) h1 (norm_nonneg _) (by linarith)
    gcongr
  · intro r _ t
    exact ((hasDerivAt_omega_mul r t).mul_const (lzKernel g r)).congr_deriv (by ring)

private lemma lzExactA_hasDerivAt (g : ℝ) (hg : g ≠ 0) (t₀ : ℝ) :
    HasDerivAt (lzExactA g) (lzOmega * lzExactU₂ g t₀) t₀ := by
  have h := lz_hasDerivAt_integral (t₀ := t₀)
    (F := fun t r => (cexp (lzOmega * r * t) - 1) * lzKernel g r / r)
    (F' := fun t r => lzOmega * (cexp (lzOmega * r * t) * lzKernel g r))
    (fun t => by
      refine ((Continuous.continuousOn (by fun_prop)).mul (lzKernel_continuousOn g hg)).div
        (Continuous.continuousOn (by fun_prop)) fun r hr => ?_
      exact_mod_cast (show r ≠ 0 from (ne_of_gt hr)))
    (continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).mul
      (lzKernel_continuousOn g hg)))
    (integrableOn_A g hg t₀) ?_ ?_
  · rw [integral_const_mul] at h
    exact h
  · intro r hr t ht
    rw [norm_mul, norm_lzOmega, one_mul, norm_mul, norm_lzKernel g hr]
    have h1 := (norm_cexp_omega_le r t hr.le).trans (lz_exp_le r _ _ hr.le ht)
    calc ‖cexp (lzOmega * r * t)‖ * Real.exp (-r ^ 2 / 4)
        ≤ Real.exp ((|t₀| + 1) * r) * Real.exp (-r ^ 2 / 4) := by gcongr
      _ ≤ (1 + r) * Real.exp ((|t₀| + 1) * r) * Real.exp (-r ^ 2 / 4) := by
        have hp := mul_pos (Real.exp_pos ((|t₀| + 1) * r)) (Real.exp_pos (-r ^ 2 / 4))
        nlinarith
  · intro r hr t
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    refine ((((hasDerivAt_omega_mul r t).sub_const 1).mul_const (lzKernel g r)).div_const
      (r : ℂ)).congr_deriv ?_
    field_simp

private lemma lzKernel_norm_le_one (g : ℝ) (hg : g ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    ‖lzKernel g r‖ ≤ 1 := by
  rcases hr.lt_or_eq with hr | hr
  · rw [norm_lzKernel g hr]
    exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg r])
  · subst hr
    have hδ : (g ^ 2 / 2 : ℝ) ≠ 0 := by positivity
    have hc : I * ((g ^ 2 / 2 : ℝ) : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hδ)
    rw [lzKernel, Complex.ofReal_zero, Complex.zero_cpow hc]
    simp

/-- Integration by parts in `r`: `∫₀^∞ ∂_r[(e^{ωrt} − 1) G(r)] dr = 0`. -/
private lemma lz_ibp (g : ℝ) (hg : g ≠ 0) (t : ℝ) :
    lzOmega * t * lzExactU₂ g t + I * ((g ^ 2 / 2 : ℝ) : ℂ) * lzExactA g t
      - 1 / 2 * lzExactD g t + 1 / 2 * lzExactB g = 0 := by
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt
      (fun r : ℝ => (cexp (lzOmega * r * t) - 1) * lzKernel g r)
      (lzOmega * t * (cexp (lzOmega * r * t) * lzKernel g r)
        + I * ((g ^ 2 / 2 : ℝ) : ℂ) * ((cexp (lzOmega * r * t) - 1) * lzKernel g r / r)
        - 1 / 2 * ((r : ℂ) * cexp (lzOmega * r * t) * lzKernel g r)
        + 1 / 2 * ((r : ℂ) * lzKernel g r)) r := by
    intro r hr
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
    have hE : HasDerivAt (fun x : ℝ => cexp (lzOmega * x * t))
        (cexp (lzOmega * r * t) * (lzOmega * t)) r := by
      have h := ((((hasDerivAt_id' r).ofReal_comp).const_mul lzOmega).mul_const (t : ℂ)).cexp
      simpa using h
    refine ((hE.sub_const 1).mul (lzKernel_hasDerivAt g hg hr)).congr_deriv ?_
    field_simp
    ring
  have hInt := ((((integrableOn_U₂ g hg t).const_mul (lzOmega * t)).add
    ((integrableOn_A g hg t).const_mul (I * ((g ^ 2 / 2 : ℝ) : ℂ)))).sub
    ((integrableOn_D g hg t).const_mul (1 / 2))).add ((integrableOn_B g hg).const_mul (1 / 2))
  have hdecay : Tendsto (fun r : ℝ => Real.exp (-(1 / 8) * r ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (1 / 8) * r ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)
    have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    refine h2.congr fun r => ?_
    simp only [Function.comp, neg_mul]
  have hlim : Tendsto (fun r : ℝ => (cexp (lzOmega * r * t) - 1) * lzKernel g r) atTop
      (𝓝 0) := by
    have hd2 := hdecay.const_mul (2 * Real.exp (2 * t ^ 2))
    rw [mul_zero] at hd2
    refine squeeze_zero_norm' ?_ hd2
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [norm_mul, norm_lzKernel g hr]
    have hn : ‖cexp (lzOmega * r * t) - 1‖ ≤ Real.exp (|t| * r) + 1 :=
      (norm_sub_le _ _).trans (by rw [norm_one]; gcongr; exact norm_cexp_omega_le r t hr.le)
    have e1 : Real.exp (|t| * r) * Real.exp (-r ^ 2 / 4) ≤
        Real.exp (2 * t ^ 2) * Real.exp (-(1 / 8) * r ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (r - 4 * |t|), sq_abs t])
    have e2 : Real.exp (-r ^ 2 / 4) ≤ Real.exp (2 * t ^ 2) * Real.exp (-(1 / 8) * r ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg t, sq_nonneg r])
    have hp := Real.exp_pos (-r ^ 2 / 4)
    calc ‖cexp (lzOmega * r * t) - 1‖ * Real.exp (-r ^ 2 / 4)
        ≤ (Real.exp (|t| * r) + 1) * Real.exp (-r ^ 2 / 4) := by gcongr
      _ ≤ 2 * Real.exp (2 * t ^ 2) * Real.exp (-(1 / 8) * r ^ 2) := by nlinarith
  have hcont : ContinuousWithinAt (fun r : ℝ => (cexp (lzOmega * r * t) - 1) * lzKernel g r)
      (Ici 0) 0 := by
    have hlim0 : Tendsto (fun r : ℝ => ‖cexp (lzOmega * r * t) - 1‖) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => cexp (lzOmega * r * t) - 1) := by fun_prop
      simpa using (hc.tendsto 0).norm
    rw [ContinuousWithinAt]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_self]
    refine squeeze_zero_norm' ?_ (tendsto_nhdsWithin_of_tendsto_nhds hlim0)
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (lzKernel_norm_le_one g hg hr)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hInt hlim
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_self] at h
  have i1 : Integrable (fun x : ℝ => lzOmega * t * (cexp (lzOmega * x * t) * lzKernel g x))
      (volume.restrict (Ioi 0)) := (integrableOn_U₂ g hg t).const_mul _
  have i2 : Integrable (fun x : ℝ => I * ((g ^ 2 / 2 : ℝ) : ℂ) *
      ((cexp (lzOmega * x * t) - 1) * lzKernel g x / x)) (volume.restrict (Ioi 0)) :=
    (integrableOn_A g hg t).const_mul _
  have i3 : Integrable (fun x : ℝ => 1 / 2 * ((x : ℂ) * cexp (lzOmega * x * t) * lzKernel g x))
      (volume.restrict (Ioi 0)) := (integrableOn_D g hg t).const_mul _
  have i4 : Integrable (fun x : ℝ => 1 / 2 * ((x : ℂ) * lzKernel g x))
      (volume.restrict (Ioi 0)) := (integrableOn_B g hg).const_mul _
  have e1 := integral_add ((i1.add i2).sub i3) i4
  have e2 := integral_sub (i1.add i2) i3
  have e3 := integral_add i1 i2
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3
  rw [e1, e2, e3, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul] at h
  exact h

/-- The explicit integrals solve the scaled Landau–Zener equations
`i ċ₁ = t c₁ + g c₂`, `i ċ₂ = g c₁ − t c₂` (`ħ = 1`, `α = 2`). -/
theorem lzExact_isSolution (g : ℝ) (hg : g ≠ 0) :
    IsLandauZenerSolution 1 2 g (lzExactSol₁ g) (lzExactSol₂ g) := by
  intro t
  have hA := lzExactA_hasDerivAt g hg t
  have hU₂ := lzExactU₂_hasDerivAt g hg t
  have hIBP := lz_ibp g hg t
  have hU₁ : HasDerivAt (lzExactU₁ g) (-(I * g * lzOmega⁻¹) * (lzOmega * lzExactU₂ g t)) t :=
    (hA.const_mul (-(I * g * lzOmega⁻¹))).add_const (I * lzOmega / g * lzExactB g)
  have hq : HasDerivAt (fun s : ℝ => -(I * (s : ℂ) ^ 2 / 2)) (-(I * t)) t := by
    have h := ((((hasDerivAt_pow 2 (t : ℂ)).comp_ofReal).const_mul I).div_const 2).neg
    refine h.congr_deriv ?_
    push_cast
    ring
  have hP : HasDerivAt (fun s : ℝ => cexp (-(I * (s : ℂ) ^ 2 / 2)))
      (cexp (-(I * (t : ℂ) ^ 2 / 2)) * (-(I * t))) t := hq.cexp
  have hωω : lzOmega * lzOmega⁻¹ = 1 := mul_inv_cancel₀ lzOmega_ne_zero
  have hgg : (g : ℂ) * (g : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hg)
  have hK2 : lzOmega * lzExactD g t = -(I * g * lzExactU₁ g t) + 2 * I * t * lzExactU₂ g t := by
    rw [lzExactU₁, div_eq_mul_inv]
    push_cast at hIBP
    linear_combination (-2 * lzOmega) * hIBP
      + (2 * t * lzExactU₂ g t + g ^ 2 * lzExactA g t * I * lzOmega⁻¹) * lzOmega_sq
      + (-(g ^ 2 * lzExactA g t * I * lzOmega)) * hωω
      + (lzOmega * lzExactB g * I ^ 2) * hgg + (lzOmega * lzExactB g) * Complex.I_sq
  refine ⟨(hP.mul hU₁).congr_deriv ?_, (hP.mul hU₂).congr_deriv ?_⟩
  · simp only [lzExactSol₁, lzExactSol₂]
    push_cast
    linear_combination (-(I * g * lzExactU₂ g t * cexp (-(I * (t : ℂ) ^ 2 / 2)))) * hωω
  · simp only [lzExactSol₁, lzExactSol₂]
    push_cast
    linear_combination (cexp (-(I * (t : ℂ) ^ 2 / 2))) * hK2

/-! ### Asymptotics as `t → −∞` and values at `t = 0` -/

private lemma norm_phase (t : ℝ) : ‖cexp (-(I * (t : ℂ) ^ 2 / 2))‖ = 1 := by
  rw [show -(I * (t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- The second amplitude of the explicit solution vanishes as `t → −∞`
(it is bounded by `√2 / |t|`). -/
theorem lzExactSol₂_tendsto_atBot (g : ℝ) : Tendsto (lzExactSol₂ g) atBot (𝓝 0) := by
  set c : ℝ := Real.sqrt 2 / 2 with hc
  have hc0 : 0 < c := by positivity
  have hbound : ∀ t : ℝ, t < 0 → ‖lzExactSol₂ g t‖ ≤ -(1 / c) * t⁻¹ := by
    intro t ht
    have hct : c * t < 0 := mul_neg_of_pos_of_neg hc0 ht
    rw [lzExactSol₂, norm_mul, norm_phase, one_mul, lzExactU₂]
    calc ‖∫ r in Ioi (0 : ℝ), cexp (lzOmega * r * t) * lzKernel g r‖
        ≤ ∫ r in Ioi (0 : ℝ), Real.exp (c * t * r) := by
          refine norm_integral_le_of_norm_le (integrableOn_exp_mul_Ioi hct 0) ?_
          refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
          have hr0 : (0 : ℝ) < r := hr
          rw [norm_mul, norm_lzKernel g hr0, Complex.norm_exp, lzOmega_mul_re, ← Real.exp_add]
          have hcr : Real.sqrt 2 / 2 * (r * t) = c * t * r := by rw [hc]; ring
          exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg r, hcr])
      _ = -(1 / c) * t⁻¹ := by
          rw [integral_exp_mul_Ioi hct 0, mul_zero, Real.exp_zero]
          field_simp
  have hlim : Tendsto (fun t : ℝ => -(1 / c) * t⁻¹) atBot (𝓝 0) := by
    simpa using tendsto_inv_atBot_zero.const_mul (-(1 / c))
  exact squeeze_zero_norm' (by filter_upwards [eventually_lt_atBot 0] with t ht; exact hbound t ht)
    hlim

private lemma normSq_Gamma_half (y : ℝ) :
    ‖Gamma (1 / 2 + y * I)‖ ^ 2 = π / Real.cosh (π * y) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + y * I)
  have hc : 1 - (1 / 2 + (y : ℂ) * I) = conj (1 / 2 + y * I) := by
    apply Complex.ext <;> norm_num
  have hs : Complex.sin (π * (1 / 2 + y * I)) = (Real.cosh (π * y) : ℂ) := by
    rw [mul_add, Complex.sin_add, show (π : ℂ) * (1 / 2) = (π / 2 : ℂ) by ring,
      Complex.sin_pi_div_two, Complex.cos_pi_div_two, show (π : ℂ) * (y * I) = (π * y : ℂ) * I by ring,
      Complex.cos_mul_I]
    push_cast; ring
  rw [hc, Complex.Gamma_conj, Complex.mul_conj', hs] at h
  exact_mod_cast h

private lemma normSq_Gamma_one (y : ℝ) (hy : y ≠ 0) :
    ‖Gamma (1 + y * I)‖ ^ 2 = π * y / Real.sinh (π * y) := by
  have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hy) I_ne_zero
  have h := Complex.Gamma_mul_Gamma_one_sub ((y : ℂ) * I)
  have hc : 1 - (y : ℂ) * I = conj (1 + y * I) := by
    apply Complex.ext <;> simp
  have hs : Complex.sin (π * (y * I)) = Complex.sinh (π * y) * I := by
    rw [show (π : ℂ) * (y * I) = (π * y : ℂ) * I by ring, Complex.sin_mul_I]
  have hG : Gamma (1 + y * I) = y * I * Gamma (y * I) := by
    rw [add_comm, Complex.Gamma_add_one _ hyI]
  have hsinh : Real.sinh (π * y) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero hy
  have hsinhC : Complex.sinh (π * y) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]; exact_mod_cast hsinh
  have key : ((‖Gamma (1 + y * I)‖ ^ 2 : ℝ) : ℂ) = π * y / Complex.sinh (π * y) := by
    push_cast
    rw [← Complex.mul_conj', ← Complex.Gamma_conj, ← hc]
    rw [hG, mul_assoc, h, hs]
    field_simp
  have key2 : ((π * y / Real.sinh (π * y) : ℝ) : ℂ) = π * y / Complex.sinh (π * y) := by
    push_cast; rfl
  exact_mod_cast key.trans key2.symm

private lemma gaussMellin (a : ℂ) (ha : -1 < a.re) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ a * cexp (-(r : ℂ) ^ 2 / 4) =
      (1 / 2) * ((1 / ((1 / 4 : ℝ) : ℂ)) ^ ((a + 1) / 2) * Gamma ((a + 1) / 2)) := by
  have hb : 0 < ((a + 1) / 2).re := by simp; linarith
  rw [← Complex.integral_cpow_mul_exp_neg_mul_Ioi hb (by norm_num : (0 : ℝ) < 1 / 4),
    ← integral_const_mul]
  have hsub := integral_comp_rpow_Ioi_of_pos (E := ℂ)
    (g := fun y : ℝ => (1 / 2 : ℂ) * ((y : ℂ) ^ ((a + 1) / 2 - 1) *
      cexp (-(((1 / 4 : ℝ) : ℂ) * y)))) two_pos
  rw [← hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  simp only [real_smul]
  have hpow : ((x ^ (2 : ℝ) : ℝ) : ℂ) ^ ((a + 1) / 2 - 1) = (x : ℂ) ^ (a - 1) := by
    rw [Complex.ofReal_cpow hx0.le, ← Complex.cpow_mul]
    · congr 1; push_cast; ring
    · rw [← Complex.ofReal_log hx0.le]; simp [Real.pi_pos]
    · rw [← Complex.ofReal_log hx0.le]; simp [Real.pi_pos.le]
  rw [hpow]
  have hx1 : ((x ^ ((2 : ℝ) - 1) : ℝ) : ℂ) = x := by norm_num
  have hx2 : ((x ^ (2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; rfl
  rw [Complex.ofReal_mul, hx1, hx2]
  have hsplit : (x : ℂ) ^ a = (x : ℂ) ^ (a - 1) * x := by
    conv_lhs => rw [show a = (a - 1) + 1 by ring]
    rw [Complex.cpow_add _ _ hxc, Complex.cpow_one]
  rw [hsplit]
  push_cast
  ring_nf

private lemma lzExactSol₂_zero (g : ℝ) : lzExactSol₂ g 0 =
    ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (I * ((g ^ 2 / 2 : ℝ) : ℂ)) * cexp (-(r : ℂ) ^ 2 / 4) := by
  simp only [lzExactSol₂, lzExactU₂, lzKernel, Complex.ofReal_zero, mul_zero, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div, neg_zero, Complex.exp_zero, one_mul]

private lemma lzExactSol₁_zero (g : ℝ) : lzExactSol₁ g 0 = I * lzOmega / g *
    ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (1 + I * ((g ^ 2 / 2 : ℝ) : ℂ)) * cexp (-(r : ℂ) ^ 2 / 4) := by
  have hA0 : lzExactA g 0 = 0 := by
    simp [lzExactA]
  simp only [lzExactSol₁, lzExactU₁, hA0, Complex.ofReal_zero, zero_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, zero_div, neg_zero, Complex.exp_zero,
    one_mul, zero_add, lzExactB, lzKernel]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show (0 : ℝ) < r from hr))
  rw [Complex.cpow_add _ _ hrc, Complex.cpow_one]
  ring

private lemma norm_four_cpow (s : ℂ) : ‖(1 / ((1 / 4 : ℝ) : ℂ)) ^ s‖ = (4 : ℝ) ^ s.re := by
  rw [show (1 / ((1 / 4 : ℝ) : ℂ)) = ((4 : ℝ) : ℂ) by push_cast; norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]

/-- `|c₂(0)|² = π / cosh(πg²/4)` for the explicit solution. -/
theorem lzExactSol₂_normSq_zero (g : ℝ) :
    ‖lzExactSol₂ g 0‖ ^ 2 = π / Real.cosh (π * g ^ 2 / 4) := by
  rw [lzExactSol₂_zero, gaussMellin _ (by rw [Complex.I_mul_re, Complex.ofReal_im]; norm_num)]
  have hΓ : (I * ((g ^ 2 / 2 : ℝ) : ℂ) + 1) / 2 = 1 / 2 + ((g ^ 2 / 4 : ℝ) : ℂ) * I := by
    push_cast; ring
  have hre : (1 / 2 + ((g ^ 2 / 4 : ℝ) : ℂ) * I).re = 1 / 2 := by
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re]; norm_num
  have h4 : ((4 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 4 := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num)]
  rw [hΓ, norm_mul, norm_mul, norm_four_cpow, hre, mul_pow, mul_pow, normSq_Gamma_half, h4,
    show π * g ^ 2 / 4 = π * (g ^ 2 / 4) by ring]
  norm_num
  ring

/-- `|c₁(0)|² = π / sinh(πg²/4)` for the explicit solution. -/
theorem lzExactSol₁_normSq_zero (g : ℝ) (hg : g ≠ 0) :
    ‖lzExactSol₁ g 0‖ ^ 2 = π / Real.sinh (π * g ^ 2 / 4) := by
  rw [lzExactSol₁_zero, gaussMellin _ (by
    rw [Complex.add_re, Complex.one_re, Complex.I_mul_re, Complex.ofReal_im]; norm_num)]
  have hΓ : (1 + I * ((g ^ 2 / 2 : ℝ) : ℂ) + 1) / 2 = 1 + ((g ^ 2 / 4 : ℝ) : ℂ) * I := by
    push_cast; ring
  have hre : (1 + ((g ^ 2 / 4 : ℝ) : ℂ) * I).re = 1 := by
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re]; norm_num
  have hg4 : g ^ 2 / 4 ≠ 0 := by positivity
  rw [hΓ, norm_mul, norm_mul, norm_mul, norm_four_cpow, hre, mul_pow, mul_pow, mul_pow,
    normSq_Gamma_one _ hg4, norm_div, norm_mul, norm_I, norm_lzOmega, Complex.norm_real,
    Real.norm_eq_abs, Real.rpow_one, show π * g ^ 2 / 4 = π * (g ^ 2 / 4) by ring]
  have hsinh : Real.sinh (π * (g ^ 2 / 4)) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero hg4
  have habs : |g| ^ 2 = g ^ 2 := sq_abs g
  have hg2 : g ^ 2 ≠ 0 := by positivity
  rw [div_pow, habs]
  field_simp
  norm_num

/-! ### The exact Landau–Zener formula -/

/-- Exact Landau–Zener formula in scaled units (`ħ = 1`, `α = 2`, coupling `g ≠ 0`):
a normalized solution with `c₂(t) → 0` as `t → −∞` has `|c₁(t)|² → exp(−πg²)` as `t → +∞`. -/
theorem landauZener_survival_scaled {g : ℝ} (hg : g ≠ 0) {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution 1 2 g c₁ c₂) (hNorm : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1)
    (hIn : Tendsto c₂ atBot (𝓝 0)) :
    Tendsto (fun t => ‖c₁ t‖ ^ 2) atTop (𝓝 (Real.exp (-(π * g ^ 2)))) := by
  have hX := lzExact_isSolution g hg
  have hx := lzExactSol₁_normSq_zero g hg
  have hy := lzExactSol₂_normSq_zero g
  have ha : 0 < π * g ^ 2 / 4 := by positivity
  have hsinh : 0 < Real.sinh (π * g ^ 2 / 4) := Real.sinh_pos_iff.2 ha
  have hcosh : 0 < Real.cosh (π * g ^ 2 / 4) := Real.cosh_pos _
  have hxpos : 0 < ‖lzExactSol₁ g 0‖ ^ 2 := by rw [hx]; positivity
  have hypos : 0 < ‖lzExactSol₂ g 0‖ ^ 2 := by rw [hy]; positivity
  have hW : ∀ t, c₁ t * lzExactSol₂ g t - c₂ t * lzExactSol₁ g t =
      c₁ 0 * lzExactSol₂ g 0 - c₂ 0 * lzExactSol₁ g 0 :=
    fun t => landauZener_wronskian_const hSol hX 0 t
  have hXnorm : ∀ t, ‖lzExactSol₁ g t‖ ^ 2 + ‖lzExactSol₂ g t‖ ^ 2 =
      ‖lzExactSol₁ g 0‖ ^ 2 + ‖lzExactSol₂ g 0‖ ^ 2 :=
    fun t => landauZener_norm_conserved hX 0 t
  have hcnorm : ∀ t, ‖c₁ t‖ ^ 2 + ‖c₂ t‖ ^ 2 = 1 := by
    intro t; rw [landauZener_norm_conserved hSol 0 t]; exact hNorm
  set N := ‖lzExactSol₁ g 0‖ ^ 2 + ‖lzExactSol₂ g 0‖ ^ 2 with hN
  have hX1b : ∀ t, ‖lzExactSol₁ g t‖ ≤ Real.sqrt N := by
    intro t
    have h := Real.abs_le_sqrt (x := ‖lzExactSol₁ g t‖) (y := N)
      (by nlinarith [hXnorm t, sq_nonneg ‖lzExactSol₂ g t‖])
    rwa [abs_of_nonneg (norm_nonneg _)] at h
  have hc1b : ∀ t, ‖c₁ t‖ ≤ 1 := by
    intro t
    have h := Real.abs_le_sqrt (x := ‖c₁ t‖) (y := 1)
      (by nlinarith [hcnorm t, sq_nonneg ‖c₂ t‖])
    rwa [abs_of_nonneg (norm_nonneg _), Real.sqrt_one] at h
  have hT1 : Tendsto (fun t => c₁ t * lzExactSol₂ g t) atBot (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) (by simpa using (lzExactSol₂_tendsto_atBot g).norm)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc1b t)
  have hT2 : Tendsto (fun t => c₂ t * lzExactSol₁ g t) atBot (𝓝 0) := by
    have hb : Tendsto (fun t => ‖c₂ t‖ * Real.sqrt N) atBot (𝓝 0) := by
      simpa using hIn.norm.mul_const (Real.sqrt N)
    refine squeeze_zero_norm (fun t => ?_) hb
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hX1b t) (norm_nonneg _)
  have hW0 : c₁ 0 * lzExactSol₂ g 0 - c₂ 0 * lzExactSol₁ g 0 = 0 := by
    have hconst : Tendsto (fun t => c₁ t * lzExactSol₂ g t - c₂ t * lzExactSol₁ g t) atBot
        (𝓝 (c₁ 0 * lzExactSol₂ g 0 - c₂ 0 * lzExactSol₁ g 0)) :=
      tendsto_const_nhds.congr fun t => (hW t).symm
    have h0 := hT1.sub hT2
    rw [sub_zero] at h0
    exact tendsto_nhds_unique hconst h0
  have hrel : ‖c₁ 0‖ ^ 2 * ‖lzExactSol₂ g 0‖ ^ 2 = ‖c₂ 0‖ ^ 2 * ‖lzExactSol₁ g 0‖ ^ 2 := by
    have h := congrArg (fun z => ‖z‖ ^ 2) (sub_eq_zero.mp hW0)
    simpa only [norm_mul, mul_pow] using h
  have hNpos : 0 < N := by rw [hN]; linarith
  have hp : ‖c₁ 0‖ ^ 2 = ‖lzExactSol₁ g 0‖ ^ 2 / N := by
    rw [eq_div_iff hNpos.ne', hN]; nlinarith [hrel, hNorm]
  have hq : ‖c₂ 0‖ ^ 2 = ‖lzExactSol₂ g 0‖ ^ 2 / N := by
    rw [eq_div_iff hNpos.ne', hN]; nlinarith [hrel, hNorm]
  have hconn := landauZener_connection hSol hNorm hIn
  rw [hp, hq] at hconn
  convert hconn using 2
  rw [hN, hx, hy]
  have key : π / Real.sinh (π * g ^ 2 / 4) /
        (π / Real.sinh (π * g ^ 2 / 4) + π / Real.cosh (π * g ^ 2 / 4)) -
      π / Real.cosh (π * g ^ 2 / 4) /
        (π / Real.sinh (π * g ^ 2 / 4) + π / Real.cosh (π * g ^ 2 / 4)) =
      (Real.cosh (π * g ^ 2 / 4) - Real.sinh (π * g ^ 2 / 4)) /
        (Real.cosh (π * g ^ 2 / 4) + Real.sinh (π * g ^ 2 / 4)) := by
    field_simp
  rw [key, Real.cosh_sub_sinh, Real.cosh_add_sinh, ← Real.exp_sub, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- Zero coupling: a normalized solution with `c₂(t) → 0` as `t → −∞` stays in the first
diabatic state, `|c₁(t)|² = 1`. -/
theorem landauZener_zeroCoupling {hbar alpha : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha 0 c₁ c₂) (hNorm : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1)
    (hIn : Tendsto c₂ atBot (𝓝 0)) (t : ℝ) : ‖c₁ t‖ ^ 2 = 1 := by
  have hZ : IsLandauZenerSolution hbar alpha 0 (fun _ => 0) c₂ := by
    intro s
    exact ⟨(hasDerivAt_const s (0 : ℂ)).congr_deriv (by simp),
      (hSol s).2.congr_deriv (by simp)⟩
  have hconst : ∀ s, ‖c₂ s‖ ^ 2 = ‖c₂ 0‖ ^ 2 := by
    intro s
    have h := landauZener_norm_conserved hZ 0 s
    simpa using h
  have hlim : Tendsto (fun s => ‖c₂ s‖ ^ 2) atBot (𝓝 0) := by
    simpa using hIn.norm.pow 2
  have h0 : ‖c₂ 0‖ ^ 2 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun s => (hconst s).symm) hlim
  have h := landauZener_norm_conserved hSol 0 t
  rw [hNorm, hconst t, h0] at h
  linarith

/-- **Landau–Zener formula.** For `ħ > 0`, `α ≠ 0` and real `V`, every normalized solution of
`iħ ċ₁ = (αt/2) c₁ + V c₂`, `iħ ċ₂ = V c₁ − (αt/2) c₂` whose second amplitude vanishes as
`t → −∞` starts in the first diabatic state (`|c₁|² → 1` as `t → −∞`) and ends with
survival probability `|c₁(t)|² → exp(−2πV²/(ħ|α|))` as `t → +∞`. -/
theorem landauZener_survival_exact {hbar alpha V : ℝ} (hHbar : 0 < hbar) (hAlpha : alpha ≠ 0)
    {c₁ c₂ : ℝ → ℂ} (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂)
    (hNorm : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1) (hIn : Tendsto c₂ atBot (𝓝 0)) :
    Tendsto (fun t => ‖c₁ t‖ ^ 2) atBot (𝓝 1) ∧
      Tendsto (fun t => ‖c₁ t‖ ^ 2) atTop
        (𝓝 (Real.exp (-(2 * π * V ^ 2 / (hbar * |alpha|))))) := by
  have hcnorm : ∀ t, ‖c₁ t‖ ^ 2 + ‖c₂ t‖ ^ 2 = 1 := by
    intro t; rw [landauZener_norm_conserved hSol 0 t]; exact hNorm
  refine ⟨?_, ?_⟩
  · have h := ((hIn.norm).pow 2).const_sub 1
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at h
    exact h.congr fun t => by linarith [hcnorm t]
  by_cases hV : V = 0
  · subst hV
    have h1 : ∀ t, ‖c₁ t‖ ^ 2 = 1 := landauZener_zeroCoupling hSol hNorm hIn
    simp only [h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, neg_zero, Real.exp_zero]
    exact tendsto_const_nhds
  have h1 := (landauZener_hbar_iff hHbar.ne').1 hSol
  have hVh : V / hbar ≠ 0 := div_ne_zero hV hHbar.ne'
  rcases lt_or_gt_of_ne hAlpha with hneg | hpos
  · have ha : 0 < -(alpha / hbar) := neg_pos.2 (div_neg_of_neg_of_pos hneg hHbar)
    set lam := Real.sqrt (2 / -(alpha / hbar)) with hlam_def
    have hlam : 0 < lam := Real.sqrt_pos.2 (by positivity)
    have hlam2 : lam ^ 2 = 2 / -(alpha / hbar) := Real.sq_sqrt (by positivity)
    have hd := landauZener_conj (landauZener_comp_mul h1 lam)
    have hα2 : -(alpha / hbar * lam ^ 2) = 2 := by rw [hlam2]; field_simp
    rw [hα2] at hd
    have hg : -(V / hbar * lam) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hVh hlam.ne')
    have hIn' : Tendsto (fun t => conj (c₂ (lam * t))) atBot (𝓝 0) := by
      have h := (Complex.continuous_conj.tendsto 0).comp
        (hIn.comp (tendsto_id.const_mul_atBot hlam))
      rw [map_zero] at h
      exact h
    have hS := landauZener_survival_scaled hg hd (by simpa using hNorm) hIn'
    have hcomp := hS.comp (tendsto_id.atTop_div_const hlam)
    have hval : -(π * (-(V / hbar * lam)) ^ 2) = -(2 * π * V ^ 2 / (hbar * |alpha|)) := by
      rw [neg_sq, mul_pow, hlam2, abs_of_neg hneg]
      field_simp
    rw [hval] at hcomp
    refine hcomp.congr fun t => ?_
    simp [Function.comp, mul_div_cancel₀ _ hlam.ne']
  · have ha : 0 < alpha / hbar := div_pos hpos hHbar
    set lam := Real.sqrt (2 / (alpha / hbar)) with hlam_def
    have hlam : 0 < lam := Real.sqrt_pos.2 (by positivity)
    have hlam2 : lam ^ 2 = 2 / (alpha / hbar) := Real.sq_sqrt (by positivity)
    have hd := landauZener_comp_mul h1 lam
    have hα2 : alpha / hbar * lam ^ 2 = 2 := by rw [hlam2]; field_simp
    rw [hα2] at hd
    have hg : V / hbar * lam ≠ 0 := mul_ne_zero hVh hlam.ne'
    have hIn' : Tendsto (fun t => c₂ (lam * t)) atBot (𝓝 0) :=
      hIn.comp (tendsto_id.const_mul_atBot hlam)
    have hS := landauZener_survival_scaled hg hd (by simpa using hNorm) hIn'
    have hcomp := hS.comp (tendsto_id.atTop_div_const hlam)
    have hval : -(π * (V / hbar * lam) ^ 2) = -(2 * π * V ^ 2 / (hbar * |alpha|)) := by
      rw [mul_pow, hlam2, abs_of_pos hpos]
      field_simp
    rw [hval] at hcomp
    refine hcomp.congr fun t => ?_
    simp [Function.comp, mul_div_cancel₀ _ hlam.ne']

/-! ### Existence of solutions -/

private lemma landauZener_smul {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) (a : ℂ) :
    IsLandauZenerSolution hbar alpha V (fun t => a * c₁ t) (fun t => a * c₂ t) := by
  intro t
  obtain ⟨h₁, h₂⟩ := hSol t
  exact ⟨(h₁.const_mul a).congr_deriv (by ring), (h₂.const_mul a).congr_deriv (by ring)⟩

/-- Free (`g = 0`) scaled solutions `p e^{−i(t²−τ₀²)/2}`, `q e^{i(t²−τ₀²)/2}`. -/
private lemma lz_free_solution (τ₀ : ℝ) (p q : ℂ) :
    IsLandauZenerSolution 1 2 0 (fun t => p * cexp (-I * ((t : ℂ) ^ 2 - τ₀ ^ 2) / 2))
      (fun t => q * cexp (I * ((t : ℂ) ^ 2 - τ₀ ^ 2) / 2)) := by
  intro t
  have hsq : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2 - (τ₀ : ℂ) ^ 2) (2 * t) t := by
    have h := ((hasDerivAt_pow 2 (t : ℂ)).comp_ofReal).sub_const ((τ₀ : ℂ) ^ 2)
    refine h.congr_deriv ?_
    push_cast; ring
  have h₁ := (((hsq.const_mul (-I)).div_const 2).cexp).const_mul p
  have h₂ := (((hsq.const_mul I).div_const 2).cexp).const_mul q
  refine ⟨h₁.congr_deriv ?_, h₂.congr_deriv ?_⟩
  · push_cast; ring
  · push_cast; ring

/-- Existence for the scaled equations with arbitrary data at a finite time. -/
private lemma lz_exists_scaled (g τ₀ : ℝ) (p q : ℂ) :
    ∃ d₁ d₂ : ℝ → ℂ, IsLandauZenerSolution 1 2 g d₁ d₂ ∧ d₁ τ₀ = p ∧ d₂ τ₀ = q := by
  by_cases hg : g = 0
  · subst hg
    exact ⟨_, _, lz_free_solution τ₀ p q, by simp, by simp⟩
  have hX := lzExact_isSolution g hg
  have hv := landauZener_reflect hX
  have hx : 0 < ‖lzExactSol₁ g 0‖ ^ 2 := by
    rw [lzExactSol₁_normSq_zero g hg]
    have : 0 < Real.sinh (π * g ^ 2 / 4) := Real.sinh_pos_iff.2 (by positivity)
    positivity
  have hy : 0 < ‖lzExactSol₂ g 0‖ ^ 2 := by
    rw [lzExactSol₂_normSq_zero g]
    have := Real.cosh_pos (π * g ^ 2 / 4)
    positivity
  have hX1 : lzExactSol₁ g 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; norm_num at hx
  have hX2 : lzExactSol₂ g 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hy; norm_num at hy
  set W := lzExactSol₁ g τ₀ * -lzExactSol₂ g (-τ₀) - lzExactSol₂ g τ₀ * lzExactSol₁ g (-τ₀)
    with hW_def
  have hW : W = -(2 * (lzExactSol₁ g 0 * lzExactSol₂ g 0)) := by
    rw [hW_def, landauZener_wronskian_const hX hv 0 τ₀]
    simp only [neg_zero]
    ring
  have hWne : W ≠ 0 := by
    rw [hW]; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero (mul_ne_zero hX1 hX2))
  refine ⟨_, _, landauZener_linear hX hv
    ((p * -lzExactSol₂ g (-τ₀) - q * lzExactSol₁ g (-τ₀)) / W)
    ((q * lzExactSol₁ g τ₀ - p * lzExactSol₂ g τ₀) / W), ?_, ?_⟩
  · field_simp
    rw [hW_def]
    ring
  · field_simp
    rw [hW_def]
    ring

/-- Reduction to scaled units: solutions of the scaled equations, rescaled in time and
possibly conjugated, solve the general ones. -/
private lemma lz_transport {hbar alpha : ℝ} (hHbar : hbar ≠ 0) (hAlpha : alpha ≠ 0) (V : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ g : ℝ, (V ≠ 0 → g ≠ 0) ∧ ∃ T : ℂ → ℂ, (T = id ∨ T = conj) ∧
      ∀ d₁ d₂ : ℝ → ℂ, IsLandauZenerSolution 1 2 g d₁ d₂ →
        IsLandauZenerSolution hbar alpha V (fun t => T (d₁ (κ * t))) (fun t => T (d₂ (κ * t))) := by
  have ha : alpha / hbar ≠ 0 := div_ne_zero hAlpha hHbar
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · set κ := Real.sqrt (-(alpha / hbar) / 2) with hκ
    have hκ0 : 0 < κ := Real.sqrt_pos.2 (by linarith)
    have hκ2 : κ ^ 2 = -(alpha / hbar) / 2 := Real.sq_sqrt (by linarith)
    refine ⟨κ, hκ0, -(V / hbar) / κ, fun hV => ?_, conj, Or.inr rfl, fun d₁ d₂ hd => ?_⟩
    · exact div_ne_zero (neg_ne_zero.2 (div_ne_zero hV hHbar)) hκ0.ne'
    · have h := landauZener_conj (landauZener_comp_mul hd κ)
      have e1 : -(2 * κ ^ 2) = alpha / hbar := by rw [hκ2]; ring
      have e2 : -(-(V / hbar) / κ * κ) = V / hbar := by field_simp
      rw [e1, e2] at h
      exact (landauZener_hbar_iff hHbar).2 h
  · set κ := Real.sqrt ((alpha / hbar) / 2) with hκ
    have hκ0 : 0 < κ := Real.sqrt_pos.2 (by linarith)
    have hκ2 : κ ^ 2 = (alpha / hbar) / 2 := Real.sq_sqrt (by linarith)
    refine ⟨κ, hκ0, (V / hbar) / κ, fun hV => ?_, id, Or.inl rfl, fun d₁ d₂ hd => ?_⟩
    · exact div_ne_zero (div_ne_zero hV hHbar) hκ0.ne'
    · have h := landauZener_comp_mul hd κ
      have e1 : 2 * κ ^ 2 = alpha / hbar := by rw [hκ2]; ring
      have e2 : V / hbar / κ * κ = V / hbar := by field_simp
      rw [e1, e2] at h
      exact (landauZener_hbar_iff hHbar).2 h

/-- Global existence: for any data `(p, q)` at any finite time `t₀` there is a solution
on all of `ℝ` (unique by `landauZener_unique`). -/
theorem landauZener_exists_solution {hbar alpha V : ℝ} (hHbar : hbar ≠ 0) (hAlpha : alpha ≠ 0)
    (t₀ : ℝ) (p q : ℂ) :
    ∃ c₁ c₂ : ℝ → ℂ, IsLandauZenerSolution hbar alpha V c₁ c₂ ∧ c₁ t₀ = p ∧ c₂ t₀ = q := by
  obtain ⟨κ, -, g, -, T, hT, hTr⟩ := lz_transport hHbar hAlpha V
  obtain ⟨d₁, d₂, hd, hd₁, hd₂⟩ := lz_exists_scaled g (κ * t₀) (T p) (T q)
  refine ⟨_, _, hTr d₁ d₂ hd, ?_, ?_⟩
  · rcases hT with rfl | rfl <;> simp [hd₁]
  · rcases hT with rfl | rfl <;> simp [hd₂]

/-- Existence of the scattering solution: a normalized solution with `c₂(t) → 0` as
`t → −∞` (so `|c₁(t)| → 1` there). -/
theorem landauZener_exists_scattering {hbar alpha V : ℝ} (hHbar : hbar ≠ 0)
    (hAlpha : alpha ≠ 0) :
    ∃ c₁ c₂ : ℝ → ℂ, IsLandauZenerSolution hbar alpha V c₁ c₂ ∧
      ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1 ∧ Tendsto c₂ atBot (𝓝 0) := by
  obtain ⟨κ, hκ, g, -, T, hT, hTr⟩ := lz_transport hHbar hAlpha V
  have hTnorm : ∀ z, ‖T z‖ = ‖z‖ := by
    rcases hT with rfl | rfl
    · intro z; rfl
    · exact Complex.norm_conj
  have hTlim : Tendsto T (𝓝 0) (𝓝 0) := by
    rcases hT with rfl | rfl
    · exact tendsto_id
    · simpa using Complex.continuous_conj.tendsto 0
  have hScaled : ∃ d₁ d₂ : ℝ → ℂ, IsLandauZenerSolution 1 2 g d₁ d₂ ∧
      ‖d₁ 0‖ ^ 2 + ‖d₂ 0‖ ^ 2 = 1 ∧ Tendsto d₂ atBot (𝓝 0) := by
    by_cases hg : g = 0
    · subst hg
      refine ⟨_, _, lz_free_solution 0 1 0, ?_, ?_⟩
      · simp
      · simp
    · have hX := lzExact_isSolution g hg
      set N := ‖lzExactSol₁ g 0‖ ^ 2 + ‖lzExactSol₂ g 0‖ ^ 2 with hN
      have hNpos : 0 < N := by
        rw [hN, lzExactSol₁_normSq_zero g hg, lzExactSol₂_normSq_zero g]
        have := Real.sinh_pos_iff.2 (show 0 < π * g ^ 2 / 4 by positivity)
        have := Real.cosh_pos (π * g ^ 2 / 4)
        positivity
      refine ⟨_, _, landauZener_smul hX ((Real.sqrt N)⁻¹ : ℝ), ?_, ?_⟩
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [← mul_add, ← hN, inv_pow, Real.sq_sqrt hNpos.le, inv_mul_cancel₀ hNpos.ne']
      · simpa using (lzExactSol₂_tendsto_atBot g).const_mul (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
  obtain ⟨d₁, d₂, hd, hdN, hdIn⟩ := hScaled
  refine ⟨_, _, hTr d₁ d₂ hd, ?_, ?_⟩
  · simpa [hTnorm] using hdN
  · exact hTlim.comp (hdIn.comp (tendsto_id.const_mul_atBot hκ))

end Coelestis.ExcitedStates
