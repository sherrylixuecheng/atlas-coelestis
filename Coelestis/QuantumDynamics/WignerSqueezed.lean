import Coelestis.QuantumDynamics.WignerGaussianFamily

/-!
# Squeezed states of the harmonic oscillator: Schrödinger dynamics and Wigner function (QD-13)

Theory. For `Ĥ = p̂²/2m + mω²x̂²/2` and `κ = mω/2ħ`, the squeezed vacuum with initial state
`ψ_0(x) = (2β/π)^{1/4} e^{-βx²}` (`β > 0`; `β = κ` is the ground state) evolves as
`ψ_t(x) = (2β/π)^{1/4} √κ e^{-iωt/2} B(t)^{-1/2} exp(-κ M(t)/B(t) · x²)` with
`E = e^{-2iωt}`, `B = (κ + β)/2 + (κ - β)/2 · E`, `M = (κ + β)/2 - (κ - β)/2 · E`.
Its Wigner function is the initial Gaussian `(πħ)⁻¹ exp(-2βx² - p²/(2βħ²))` carried by the
classical flow, so the squeezing ellipse rotates in phase space at frequency `ω` (and the position
width "breathes" at `2ω`).

Version (one degree of freedom). `ħ, m, ω, β > 0`; states in `𝓢(ℝ, ℂ)`;
`Ĥ = schrodingerHam ħ m (mω²/2 · x²)`; differentiability in the Schwartz topology. The square
root `B^{-1/2}` is the principal branch; `Re B > 0` for all `t`, so it is smooth in `t`.
`E` is written as `cos 2ωt - i sin 2ωt`.

Results.
* `squeeze_riccati`: `α(t) = κM(t)/B(t)` solves the Riccati equation `α' = -(iω/κ)(α² - κ²)`,
  `α(0) = β`.
* `exists_squeezed_path`, `squeezed_solves_schrodinger`: the squeezed state is a path in
  `𝓢(ℝ, ℂ)`, differentiable in the Schwartz topology, solving `iħ ∂ₜψ = Ĥψ`.
* `wigner_squeezed`: `W_t(x,p) = (πħ)⁻¹ exp(-2β X² - P²/(2βħ²))` with
  `X = x cos ωt - p sin ωt/(mω)`, `P = p cos ωt + mωx sin ωt`.
* `squeezed_moyal`: the Moyal evolution theorem on this path gives
  `∂ₜW = -(p/m) ∂ₓW + mω²x ∂ₚW`.

Proof sketch. The state is `λ(t) e^{-α(t)x²}` with `α = κM/B`; from `E' = -2iωE`,
`B + M = κ + β` and `B - M = (κ - β)E`, one gets `α' = iωκ(κ² - β²)E/B²` and
`α'' = 2ω²κ(κ² - β²)EM/B³`, and `Re α = κ²β/|B|² > 0` because `|E| = 1`. So
`gaussian_path_hasDeriv` applies, and the Schrödinger equation reduces to the Riccati equation
`α' = -(2iħ/m)(α² - κ²)` and `λ'/λ = -iħα/m`, both ring identities in `E`. The Wigner function
follows from `wigner_gaussian_state`; `|λ|² √(2π/Re α) = 2`, and the exponent equals the rotated
initial one by `cos² + sin² = 1`.

Not covered: displaced squeezed states (squeezing plus a coherent displacement), squeezed states
of the free particle, and several degrees of freedom.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap ComplexConjugate Filter Topology Polynomial

/-- `E(t) = e^{-2iωt}`. -/
noncomputable def squeezeE (ω t : ℝ) : ℂ :=
  Complex.exp (-(2 * Complex.I * ((ω * t : ℝ) : ℂ)))

/-- `B(t) = (κ + β)/2 + (κ - β)/2 · E(t)`. -/
noncomputable def squeezeB (κ β ω t : ℝ) : ℂ :=
  (((κ + β) / 2 : ℝ) : ℂ) + (((κ - β) / 2 : ℝ) : ℂ) * squeezeE ω t

/-- `M(t) = (κ + β)/2 - (κ - β)/2 · E(t)`. -/
noncomputable def squeezeM (κ β ω t : ℝ) : ℂ :=
  (((κ + β) / 2 : ℝ) : ℂ) - (((κ - β) / 2 : ℝ) : ℂ) * squeezeE ω t

/-- The squeezed oscillator state with `κ = mω/2ħ` and initial width parameter `β`:
`ψ_t(x) = (2β/π)^{1/4} √κ e^{-iωt/2} B(t)^{-1/2} exp(-κ M(t)/B(t) · x²)`. -/
noncomputable def squeezedWave (ħ m ω β t x : ℝ) : ℂ :=
  (((2 * β / Real.pi) ^ (1 / 4 : ℝ) * Real.sqrt (m * ω / (2 * ħ)) : ℝ) : ℂ) *
    Complex.exp (-(Complex.I * ((ω * t / 2 : ℝ) : ℂ))) *
    squeezeB (m * ω / (2 * ħ)) β ω t ^ (-(1 / 2 : ℂ)) *
    Complex.exp (-(((m * ω / (2 * ħ) : ℝ) : ℂ) * squeezeM (m * ω / (2 * ħ)) β ω t /
      squeezeB (m * ω / (2 * ħ)) β ω t) * (x : ℂ) ^ 2)

/-! ### The coefficient functions -/

section Coefficients

variable (κ β ω : ℝ)

private lemma squeezeE_hasDerivAt (t : ℝ) :
    HasDerivAt (squeezeE ω) (-(2 * Complex.I * ω) * squeezeE ω t) t := by
  have hl : HasDerivAt (fun s : ℝ => -(2 * Complex.I * ((ω * s : ℝ) : ℂ))) (-(2 * Complex.I * ω)) t := by
    have h := (((hasDerivAt_id t).const_mul ω).ofReal_comp.const_mul (2 * Complex.I)).neg
    exact h.congr_deriv (by simp)
  exact hl.cexp.congr_deriv (by simp only [squeezeE]; ring)

private lemma squeezeE_continuous : Continuous (squeezeE ω) := by
  unfold squeezeE; fun_prop

private lemma squeezeE_re (t : ℝ) : (squeezeE ω t).re = Real.cos (2 * (ω * t)) := by
  rw [squeezeE, show -(2 * Complex.I * ((ω * t : ℝ) : ℂ)) = ((-(2 * (ω * t)) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma squeezeE_im (t : ℝ) : (squeezeE ω t).im = -Real.sin (2 * (ω * t)) := by
  rw [squeezeE, show -(2 * Complex.I * ((ω * t : ℝ) : ℂ)) = ((-(2 * (ω * t)) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

private lemma squeezeB_hasDerivAt (t : ℝ) :
    HasDerivAt (squeezeB κ β ω) ((((κ - β) / 2 : ℝ) : ℂ) * (-(2 * Complex.I * ω) * squeezeE ω t)) t :=
  ((squeezeE_hasDerivAt ω t).const_mul _).const_add _

private lemma squeezeM_hasDerivAt (t : ℝ) :
    HasDerivAt (squeezeM κ β ω) (-((((κ - β) / 2 : ℝ) : ℂ) * (-(2 * Complex.I * ω) * squeezeE ω t)))
      t :=
  ((squeezeE_hasDerivAt ω t).const_mul _).const_sub _

private lemma squeezeB_re (t : ℝ) :
    (squeezeB κ β ω t).re = (κ + β) / 2 + (κ - β) / 2 * Real.cos (2 * (ω * t)) := by
  simp [squeezeB, squeezeE_re, squeezeE_im]

private lemma squeezeB_im (t : ℝ) :
    (squeezeB κ β ω t).im = -((κ - β) / 2 * Real.sin (2 * (ω * t))) := by
  simp [squeezeB, squeezeE_re, squeezeE_im]

private lemma squeezeM_re (t : ℝ) :
    (squeezeM κ β ω t).re = (κ + β) / 2 - (κ - β) / 2 * Real.cos (2 * (ω * t)) := by
  simp [squeezeM, squeezeE_re, squeezeE_im]

private lemma squeezeM_im (t : ℝ) :
    (squeezeM κ β ω t).im = (κ - β) / 2 * Real.sin (2 * (ω * t)) := by
  simp [squeezeM, squeezeE_re, squeezeE_im]

variable {κ β}

private lemma squeezeB_re_pos (hκ : 0 < κ) (hβ : 0 < β) (t : ℝ) : 0 < (squeezeB κ β ω t).re := by
  rw [squeezeB_re]
  have h1 := Real.neg_one_le_cos (2 * (ω * t))
  have h2 := Real.cos_le_one (2 * (ω * t))
  have h3 := mul_nonneg hκ.le (by linarith : 0 ≤ 1 + Real.cos (2 * (ω * t)))
  have h4 := mul_nonneg hβ.le (by linarith : 0 ≤ 1 - Real.cos (2 * (ω * t)))
  rcases le_total 0 (Real.cos (2 * (ω * t))) with hC | hC
  · nlinarith [mul_nonneg hκ.le hC]
  · nlinarith [mul_nonneg hβ.le (neg_nonneg.mpr hC)]

private lemma squeezeB_ne (hκ : 0 < κ) (hβ : 0 < β) (t : ℝ) : squeezeB κ β ω t ≠ 0 := by
  intro h
  have := squeezeB_re_pos ω hκ hβ t
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

private lemma squeezeB_slit (hκ : 0 < κ) (hβ : 0 < β) (t : ℝ) :
    squeezeB κ β ω t ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (squeezeB_re_pos ω hκ hβ t))

variable (κ β)

/-- `α(t) = κ M(t)/B(t)`. -/
private noncomputable def sqA (t : ℝ) : ℂ := (κ : ℂ) * squeezeM κ β ω t / squeezeB κ β ω t

/-- `B'(t) = (κ - β)/2 · E'(t)`. -/
private noncomputable def sqB' (t : ℝ) : ℂ :=
  (((κ - β) / 2 : ℝ) : ℂ) * (-(2 * Complex.I * ω) * squeezeE ω t)

/-- `α' = iωκ (B - M)(B + M)/B²` (`= iωκ(κ² - β²)E/B²`). -/
private noncomputable def sqA' (t : ℝ) : ℂ :=
  (κ : ℂ) * Complex.I * ω * (squeezeB κ β ω t - squeezeM κ β ω t) *
    (squeezeB κ β ω t + squeezeM κ β ω t) / squeezeB κ β ω t ^ 2

private noncomputable def sqA'' (t : ℝ) : ℂ :=
  (κ : ℂ) * Complex.I * ω * (squeezeB κ β ω t + squeezeM κ β ω t) * (2 * sqB' κ β ω t) *
    squeezeM κ β ω t / squeezeB κ β ω t ^ 3

variable {κ β}

private lemma sqA_hasDerivAt (hκ : 0 < κ) (hβ : 0 < β) (t : ℝ) :
    HasDerivAt (sqA κ β ω) (sqA' κ β ω t) t := by
  have hB := squeezeB_ne ω hκ hβ t
  have h := ((squeezeM_hasDerivAt κ β ω t).div (squeezeB_hasDerivAt κ β ω t) hB).const_mul (κ : ℂ)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp only [sqA']
    field_simp
    simp only [squeezeM, squeezeB]
    push_cast
    ring
  · simp only [sqA, Pi.div_apply]; ring

private lemma sqA'_hasDerivAt (hκ : 0 < κ) (hβ : 0 < β) (t : ℝ) :
    HasDerivAt (sqA' κ β ω) (sqA'' κ β ω t) t := by
  have hB := squeezeB_ne ω hκ hβ t
  have hb := squeezeB_hasDerivAt κ β ω t
  have hm := squeezeM_hasDerivAt κ β ω t
  have h := ((((hb.sub hm).const_mul ((κ : ℂ) * Complex.I * ω)).mul (hb.add hm)).div (hb.pow 2)
    (pow_ne_zero 2 hB))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp only [sqA'', sqB', Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    field_simp
    ring
  · simp only [sqA', Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.add_apply]

private lemma sqA''_continuous (hκ : 0 < κ) (hβ : 0 < β) : Continuous (sqA'' κ β ω) := by
  have hE := squeezeE_continuous ω
  have hB : Continuous (squeezeB κ β ω) := by unfold squeezeB; fun_prop
  have hM : Continuous (squeezeM κ β ω) := by unfold squeezeM; fun_prop
  have hB' : Continuous (sqB' κ β ω) := by unfold sqB'; fun_prop
  have h1 : Continuous fun t => (κ : ℂ) * Complex.I * ω * (squeezeB κ β ω t + squeezeM κ β ω t) :=
    continuous_const.mul (hB.add hM)
  have h2 : Continuous fun t => 2 * sqB' κ β ω t := continuous_const.mul hB'
  have h3 : Continuous fun t => squeezeB κ β ω t ^ 3 := hB.pow 3
  have h4 : Continuous fun t => (κ : ℂ) * Complex.I * ω * (squeezeB κ β ω t + squeezeM κ β ω t) *
      (2 * sqB' κ β ω t) * squeezeM κ β ω t := (h1.mul h2).mul hM
  exact h4.div h3 fun t => pow_ne_zero 3 (squeezeB_ne ω hκ hβ t)

private lemma sqA_re (t : ℝ) :
    (sqA κ β ω t).re = κ * (κ * β) / Complex.normSq (squeezeB κ β ω t) := by
  have hnum : (squeezeM κ β ω t).re * (squeezeB κ β ω t).re +
      (squeezeM κ β ω t).im * (squeezeB κ β ω t).im = κ * β := by
    rw [squeezeM_re, squeezeB_re, squeezeM_im, squeezeB_im]
    linear_combination (-(κ - β) ^ 2 / 4) * Real.sin_sq_add_cos_sq (2 * (ω * t))
  rw [sqA, mul_div_assoc, Complex.re_ofReal_mul, Complex.div_re, ← add_div, hnum]
  ring

private lemma sqA_im (t : ℝ) :
    (sqA κ β ω t).im =
      κ * ((κ ^ 2 - β ^ 2) / 2 * Real.sin (2 * (ω * t))) / Complex.normSq (squeezeB κ β ω t) := by
  have hnum : (squeezeM κ β ω t).im * (squeezeB κ β ω t).re -
      (squeezeM κ β ω t).re * (squeezeB κ β ω t).im =
      (κ ^ 2 - β ^ 2) / 2 * Real.sin (2 * (ω * t)) := by
    rw [squeezeM_re, squeezeB_re, squeezeM_im, squeezeB_im]
    ring
  rw [sqA, mul_div_assoc, Complex.im_ofReal_mul, Complex.div_im, ← sub_div, hnum]
  ring

private lemma sqA_re_pos (hκ : 0 < κ) (hβ : 0 < β) (t : ℝ) : 0 < (sqA κ β ω t).re := by
  rw [sqA_re ω t]
  have := Complex.normSq_pos.mpr (squeezeB_ne ω hκ hβ t)
  positivity

variable (κ β)

/-- The prefactor `λ(t) = N₀ e^{-iωt/2} B(t)^{-1/2}`. -/
private noncomputable def sqLam (N : ℝ) (t : ℝ) : ℂ :=
  (N : ℂ) * Complex.exp (-(Complex.I * ((ω * t / 2 : ℝ) : ℂ))) * squeezeB κ β ω t ^ (-(1 / 2 : ℂ))

variable {κ β}

private lemma sqLam_hasDerivAt (hκ : 0 < κ) (hβ : 0 < β) (N t : ℝ) :
    HasDerivAt (sqLam κ β ω N)
      (sqLam κ β ω N t * (-(Complex.I * ω * squeezeM κ β ω t) / (2 * squeezeB κ β ω t))) t := by
  have hB := squeezeB_ne ω hκ hβ t
  have hph : HasDerivAt (fun s : ℝ => -(Complex.I * ((ω * s / 2 : ℝ) : ℂ))) (-(Complex.I * (ω / 2 : ℝ)))
      t := ((((hasDerivAt_id t).const_mul ω).div_const 2).ofReal_comp.const_mul Complex.I).neg.congr_deriv
        (by simp)
  have hcp := (Complex.hasStrictDerivAt_cpow_const (c := -(1 / 2 : ℂ))
    (squeezeB_slit ω hκ hβ t)).hasDerivAt.comp t (squeezeB_hasDerivAt κ β ω t)
  have h := ((hph.cexp).const_mul (N : ℂ)).mul hcp
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp only [Function.comp_apply]
    rw [Complex.cpow_sub _ _ hB, Complex.cpow_one, sqLam]
    field_simp
    simp only [squeezeM, squeezeB]
    push_cast
    ring
  · simp only [sqLam, Pi.mul_apply, Function.comp_apply]

private lemma norm_sqLam_sq (hκ : 0 < κ) (hβ : 0 < β) (N t : ℝ) :
    ‖sqLam κ β ω N t‖ ^ 2 = N ^ 2 / ‖squeezeB κ β ω t‖ := by
  have hB := squeezeB_ne ω hκ hβ t
  have hBn : 0 < ‖squeezeB κ β ω t‖ := norm_pos_iff.mpr hB
  rw [sqLam, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_of_ne_zero hB, Complex.norm_exp]
  have hre : (-(Complex.I * ((ω * t / 2 : ℝ) : ℂ))).re = 0 := by simp
  have h1 : (-(1 / 2 : ℂ)).re = -(1 / 2) := by norm_num
  have h2 : (-(1 / 2 : ℂ)).im = 0 := by norm_num
  have hpow : (‖squeezeB κ β ω t‖ ^ (-(1 / 2) : ℝ)) ^ 2 = ‖squeezeB κ β ω t‖⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBn.le,
      show (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [hre, h1, h2, Real.exp_zero, mul_zero, Real.exp_zero, div_one, mul_one, mul_pow, sq_abs, hpow,
    div_eq_mul_inv]

end Coefficients

/-- **The Riccati equation of the squeezed state.** `α(t) = κ M(t)/B(t)` solves
`α' = -(iω/κ)(α² - κ²)` (that is, `α' = -(2iħ/m)(α² - κ²)` for `κ = mω/2ħ`) with `α(0) = β`. -/
theorem squeeze_riccati {κ β : ℝ} (ω : ℝ) (hκ : 0 < κ) (hβ : 0 < β) (t : ℝ) :
    HasDerivAt (fun s => (κ : ℂ) * squeezeM κ β ω s / squeezeB κ β ω s)
      (-(Complex.I * ω / κ) *
        (((κ : ℂ) * squeezeM κ β ω t / squeezeB κ β ω t) ^ 2 - (κ : ℂ) ^ 2)) t ∧
    (κ : ℂ) * squeezeM κ β ω 0 / squeezeB κ β ω 0 = β := by
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hB := squeezeB_ne ω hκ hβ t
  refine ⟨(sqA_hasDerivAt ω hκ hβ t).congr_deriv ?_, ?_⟩
  · simp only [sqA']
    field_simp
    ring
  · simp only [squeezeM, squeezeB, squeezeE, mul_zero, Complex.ofReal_zero, neg_zero,
      Complex.exp_zero, mul_one]
    push_cast
    field_simp
    ring_nf
    rw [mul_right_comm, mul_inv_cancel₀ hκ0, one_mul]

/-! ### The squeezed state solves the Schrödinger equation -/

section Squeezed

variable {ħ m ω β : ℝ}

private lemma kappa_pos (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) : 0 < m * ω / (2 * ħ) := by
  positivity

private lemma squeezedWave_eq (ħ m ω β t x : ℝ) :
    squeezedWave ħ m ω β t x =
      sqLam (m * ω / (2 * ħ)) β ω ((2 * β / Real.pi) ^ (1 / 4 : ℝ) * Real.sqrt (m * ω / (2 * ħ))) t *
        Complex.exp (-sqA (m * ω / (2 * ħ)) β ω t * (x : ℂ) ^ 2 + 0 * x) := by
  rw [squeezedWave, sqLam, sqA, zero_mul, add_zero]

/-- **The squeezed state is a path of Schwartz functions.** -/
theorem exists_squeezed_path (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hβ : 0 < β) :
    ∃ ψ : ℝ → 𝓢(ℝ, ℂ), ∀ t x, ψ t x = squeezedWave ħ m ω β t x := by
  choose ψ hψ using fun t : ℝ =>
    exists_schwartz_poly_gaussian
      (C (sqLam (m * ω / (2 * ħ)) β ω
        ((2 * β / Real.pi) ^ (1 / 4 : ℝ) * Real.sqrt (m * ω / (2 * ħ))) t))
      (sqA (m * ω / (2 * ħ)) β ω t) 0 (sqA_re_pos ω (kappa_pos hħ hm hω) hβ t)
  refine ⟨ψ, fun t x => ?_⟩
  rw [hψ, squeezedWave_eq, eval_C]

/-- **The squeezed state solves the Schrödinger equation.** For `ħ, m, ω, β > 0` and
`V = mω²x²/2`, the squeezed state is differentiable in the Schwartz topology at every `t`, and its
derivative `ψ'` satisfies `iħ ψ' = Ĥ ψ_t`. -/
theorem squeezed_solves_schrodinger (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hβ : 0 < β)
    (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = squeezedWave ħ m ω β t x) (t : ℝ) :
    ∃ ψ' : 𝓢(ℝ, ℂ), Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
      (Complex.I * ħ) • ψ' = schrodingerHam ħ m (C (m * ω ^ 2 / 2) * X ^ 2) (ψ t) := by
  have hκ := kappa_pos hħ hm hω
  set κ := m * ω / (2 * ħ) with hκdef
  set N := (2 * β / Real.pi) ^ (1 / 4 : ℝ) * Real.sqrt κ with hN
  have hm0 : m ≠ 0 := hm.ne'
  have hω0 : ω ≠ 0 := hω.ne'
  have hħ0 : ħ ≠ 0 := hħ.ne'
  have hB := squeezeB_ne ω hκ hβ t
  obtain ⟨ψ', hψ'⟩ := exists_schwartz_poly_gaussian
    (C (sqLam κ β ω N t * (-(Complex.I * ω * squeezeM κ β ω t) / (2 * squeezeB κ β ω t))) +
      C (sqLam κ β ω N t * -sqA' κ β ω t) * X ^ 2)
    (sqA κ β ω t) 0 (sqA_re_pos ω hκ hβ t)
  have hform : ∀ s (x : ℝ), ψ s x = sqLam κ β ω N s *
      Complex.exp (-sqA κ β ω s * (x : ℂ) ^ 2 + 0 * x) := fun s x => by
    rw [hψ, squeezedWave_eq]
  refine ⟨ψ', ?_, ?_⟩
  · refine gaussian_path_hasDeriv (sqA κ β ω) (sqA' κ β ω) (sqA'' κ β ω) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (sqLam κ β ω N) (fun s => sqA_hasDerivAt ω hκ hβ s)
      (fun s => sqA'_hasDerivAt ω hκ hβ s) (sqA''_continuous ω hκ hβ)
      (fun s => hasDerivAt_const s _) (fun s => hasDerivAt_const s _) continuous_const
      (fun s => sqA_re_pos ω hκ hβ s) t _ (sqLam_hasDerivAt ω hκ hβ N t) ψ hform ψ'
      (fun x => ?_)
    rw [hψ']
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  · ext z
    rw [smul_apply, smul_eq_mul,
      schrodingerHam_quad_gauss ħ m (m * ω ^ 2 / 2) (ψ t) _ _ _ (hform t) z, hψ', hform]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    have key : Complex.I * ħ * (-(Complex.I * ω * squeezeM κ β ω t) / (2 * squeezeB κ β ω t) -
        sqA' κ β ω t * (z : ℂ) ^ 2) =
        ((2 * m : ℝ) : ℂ)⁻¹ * (ħ : ℂ) ^ 2 * (2 * sqA κ β ω t - (0 - 2 * sqA κ β ω t * z) ^ 2) +
          ((m * ω ^ 2 / 2 : ℝ) : ℂ) * (z : ℂ) ^ 2 := by
      simp only [sqA', sqA]
      generalize squeezeB κ β ω t = b at hB ⊢
      generalize squeezeM κ β ω t = mm
      rw [hκdef]
      have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ0
      have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    linear_combination (sqLam κ β ω N t * Complex.exp (-sqA κ β ω t * (z : ℂ) ^ 2 + 0 * z)) * key

private lemma N_sq_sq (hβ : 0 < β) (κ : ℝ) (hκ : 0 < κ) :
    ((2 * β / Real.pi) ^ (1 / 4 : ℝ) * Real.sqrt κ) ^ 4 = (2 * β / Real.pi) * κ ^ 2 := by
  have hr : 0 < 2 * β / Real.pi := by positivity
  have h1 : ((2 * β / Real.pi) ^ (1 / 4 : ℝ)) ^ 4 = 2 * β / Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  have h2 : Real.sqrt κ ^ 4 = κ ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hκ.le]
  rw [mul_pow, h1, h2]

/-- **Wigner function of the squeezed state.** `W_t(x,p) = (πħ)⁻¹ exp(-2β X² - P²/(2βħ²))` with
`X = x cos ωt - p sin ωt/(mω)` and `P = p cos ωt + mωx sin ωt`: the initial squeezed Gaussian
carried by the classical flow. -/
theorem wigner_squeezed (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hβ : 0 < β)
    (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = squeezedWave ħ m ω β t x) (t x p : ℝ) :
    wigner ħ (ψ t) x p =
      ((Real.exp (-2 * β * (x * Real.cos (ω * t) - p * Real.sin (ω * t) / (m * ω)) ^ 2 -
        (p * Real.cos (ω * t) + m * ω * x * Real.sin (ω * t)) ^ 2 / (2 * β * ħ ^ 2)) /
          (Real.pi * ħ) : ℝ) : ℂ) := by
  have hκ := kappa_pos hħ hm hω
  set κ := m * ω / (2 * ħ) with hκdef
  set N := (2 * β / Real.pi) ^ (1 / 4 : ℝ) * Real.sqrt κ with hN
  have hm0 : m ≠ 0 := hm.ne'
  have hω0 : ω ≠ 0 := hω.ne'
  have hħ0 : ħ ≠ 0 := hħ.ne'
  have hmω : m * ω = 2 * κ * ħ := by rw [hκdef]; field_simp
  have hform : ∀ y : ℝ, ψ t y = sqLam κ β ω N t *
      Complex.exp (-sqA κ β ω t * (y : ℂ) ^ 2 + 0 * y) := fun y => by rw [hψ, squeezedWave_eq]
  rw [wigner_gaussian_state ħ _ _ _ (sqA_re_pos ω hκ hβ t) (ψ t) hform x p, norm_sqLam_sq ω hκ hβ,
    sqA_re, sqA_im]
  simp only [Complex.zero_re, Complex.zero_im, mul_zero, zero_mul, add_zero, sub_zero]
  have hB := squeezeB_ne ω hκ hβ t
  have hQpos : 0 < Complex.normSq (squeezeB κ β ω t) := Complex.normSq_pos.mpr hB
  have hBn : ‖squeezeB κ β ω t‖ ^ 2 = Complex.normSq (squeezeB κ β ω t) :=
    (Complex.normSq_eq_norm_sq _).symm
  have hBpos : 0 < ‖squeezeB κ β ω t‖ := norm_pos_iff.mpr hB
  -- the prefactor
  have hpref : N ^ 2 / ‖squeezeB κ β ω t‖ *
      Real.sqrt (2 * Real.pi / (κ * (κ * β) / Complex.normSq (squeezeB κ β ω t))) = 2 := by
    set X := N ^ 2 / ‖squeezeB κ β ω t‖ *
      Real.sqrt (2 * Real.pi / (κ * (κ * β) / Complex.normSq (squeezeB κ β ω t))) with hX
    have hX0 : 0 ≤ X := by positivity
    have hX2 : X ^ 2 = 4 := by
      rw [hX, mul_pow, div_pow, Real.sq_sqrt (by positivity), hBn, ← pow_mul,
        show 2 * 2 = 4 by norm_num, hN, N_sq_sq hβ κ hκ]
      field_simp
      ring
    nlinarith
  -- the exponent
  set c := Real.cos (ω * t) with hc
  set s := Real.sin (ω * t) with hs
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (ω * t)
  have hC : Real.cos (2 * (ω * t)) = 2 * c ^ 2 - 1 := Real.cos_two_mul _
  have hS : Real.sin (2 * (ω * t)) = 2 * s * c := Real.sin_two_mul _
  have hQ : Complex.normSq (squeezeB κ β ω t) = κ ^ 2 * c ^ 2 + β ^ 2 * s ^ 2 := by
    rw [Complex.normSq_apply, squeezeB_re, squeezeB_im, hC, hS]
    linear_combination ((κ - β) ^ 2 * c ^ 2 - β ^ 2) * hcs
  rw [hQ] at hpref ⊢
  have hQ0 : 0 < κ ^ 2 * c ^ 2 + β ^ 2 * s ^ 2 := hQ ▸ hQpos
  rw [hS, hmω]
  clear_value κ N c s
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hβ0 : β ≠ 0 := hβ.ne'
  have hQ0' : κ ^ 2 * c ^ 2 + β ^ 2 * s ^ 2 ≠ 0 := hQ0.ne'
  have key : (-2 * (κ * (κ * β) / (κ ^ 2 * c ^ 2 + β ^ 2 * s ^ 2)) * x ^ 2 -
      (p / ħ + 2 * (κ * ((κ ^ 2 - β ^ 2) / 2 * (2 * s * c)) / (κ ^ 2 * c ^ 2 + β ^ 2 * s ^ 2)) * x) ^ 2 /
        (2 * (κ * (κ * β) / (κ ^ 2 * c ^ 2 + β ^ 2 * s ^ 2)))) -
      (-2 * β * (x * c - p * s / (2 * κ * ħ)) ^ 2 - (p * c + 2 * κ * ħ * x * s) ^ 2 / (2 * β * ħ ^ 2)) =
      (s ^ 2 + c ^ 2 - 1) *
        (2 * β * κ ^ 2 * x ^ 2 * (c ^ 2 + s ^ 2 + 1) / (κ ^ 2 * c ^ 2 + β ^ 2 * s ^ 2)) := by
    field_simp
    ring
  have hE : -2 * (κ * (κ * β) / (κ ^ 2 * c ^ 2 + β ^ 2 * s ^ 2)) * x ^ 2 -
      (p / ħ + 2 * (κ * ((κ ^ 2 - β ^ 2) / 2 * (2 * s * c)) / (κ ^ 2 * c ^ 2 + β ^ 2 * s ^ 2)) * x) ^ 2 /
        (2 * (κ * (κ * β) / (κ ^ 2 * c ^ 2 + β ^ 2 * s ^ 2))) =
      -2 * β * (x * c - p * s / (2 * κ * ħ)) ^ 2 - (p * c + 2 * κ * ħ * x * s) ^ 2 / (2 * β * ħ ^ 2) := by
    linear_combination key +
      (2 * β * κ ^ 2 * x ^ 2 * (c ^ 2 + s ^ 2 + 1) / (κ ^ 2 * c ^ 2 + β ^ 2 * s ^ 2)) * hcs
  rw [hE]
  have hpref' : N ^ 2 / ‖squeezeB κ β ω t‖ / (2 * Real.pi * ħ) *
      Real.sqrt (2 * Real.pi / (κ * (κ * β) / (κ ^ 2 * c ^ 2 + β ^ 2 * s ^ 2))) = 1 / (Real.pi * ħ) := by
    rw [div_mul_eq_mul_div, hpref]
    field_simp
  rw [hpref']
  congr 1
  ring

/-- **Moyal evolution of the squeezed state.** On the squeezed-state path the Moyal
evolution theorem (`V = mω²x²/2`) gives the Liouville equation
`∂ₜW = -(p/m) ∂ₓW + mω²x ∂ₚW`. -/
theorem squeezed_moyal (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hβ : 0 < β) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = squeezedWave ħ m ω β t x) (t x p : ℝ) :
    HasDerivAt (fun s => wigner ħ (ψ s) x p)
      (-((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ (ψ t) x' p) x +
        ((m * ω ^ 2 * x : ℝ) : ℂ) * deriv (fun p' => wigner ħ (ψ t) x p') p) t := by
  obtain ⟨ψ', hD, hS⟩ := squeezed_solves_schrodinger hħ hm hω hβ ψ hψ t
  have h := moyal_evolution_wigner ħ m hħ hm.ne' (C (m * ω ^ 2 / 2) * X ^ 2) ψ (fun _ => ψ') t
    hD hS x p
  have hk : m * ω ^ 2 / 2 ≠ 0 := by positivity
  have hV : (C (m * ω ^ 2 / 2) * X ^ 2 : ℝ[X]) = monomial 2 (m * ω ^ 2 / 2) :=
    C_mul_X_pow_eq_monomial
  rw [hV, natDegree_monomial_eq 2 hk] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_monomial] at h
  norm_num [Nat.choose] at h
  refine h.congr_deriv ?_
  push_cast
  ring

end Squeezed

end Coelestis.QuantumDynamics
