import Coelestis.QuantumDynamics.WignerGaussian
import Coelestis.QuantumDynamics.WignerGaussianPath

/-!
# Coherent states, the free packet and the first excited state: Wigner dynamics (QD-13)

Theory. Closed-form solutions of the Schrödinger equation show the Moyal evolution equation at
work beyond stationary states. With `ħ = m = 1`:
* the harmonic-oscillator coherent state
  `ψ_t(x) = π^{-1/4} exp(-(x - a cos t)²/2 - i a sin t · x + i(a² sin 2t/4 - t/2))` solves
  `i ∂ₜψ = (p̂² + x̂²)/2 ψ`; its Wigner function `π⁻¹ exp(-(x - a cos t)² - (p + a sin t)²)`
  rotates rigidly in phase space, following the classical orbit, and is not stationary for
  `a ≠ 0`;
* the free Gaussian packet `ψ_t(x) = π^{-1/4} (1 + it)^{-1/2} exp(-x²/(2(1 + it)))` solves
  `i ∂ₜψ = p̂²/2 ψ`; its Wigner function `π⁻¹ exp(-(x - pt)² - p²)` is transported along free
  classical trajectories, `W_t(x,p) = W_0(x - pt, p)`;
* the first excited oscillator state `x e^{-x²/2}` has eigenvalue `3/2`, and its Wigner function is
  negative at the origin.

Version (one degree of freedom). States in `𝓢(ℝ, ℂ)`; `Ĥ` is `schrodingerHam 1 1 V` with
`V = x²/2` or `V = 0`; differentiability of the paths is in the Schwartz topology, as required by
`moyal_evolution_wigner`; `(1 + it)^{-1/2}` is the principal branch. The excited state is not
normalised.

Results.
* `exists_coherent_path`, `coherent_solves_schrodinger`: the coherent state is a path in
  `𝓢(ℝ, ℂ)`, differentiable in the Schwartz topology, solving the Schrödinger equation.
* `wigner_coherent`, `wigner_coherent_rotation`: the closed-form Wigner function and its rigid
  rotation `W_t(x,p) = W_0(x cos t - p sin t, x sin t + p cos t)`.
* `wigner_coherent_hasDerivAt`, `wigner_coherent_not_stationary`: `∂ₜW` in closed form, and
  `∂ₜW = -2a e⁻¹/π ≠ 0` at one phase-space point when `a ≠ 0`.
* `wigner_coherent_moyal`: the Moyal evolution theorem on this path gives `∂ₜW = -p ∂ₓW + x ∂ₚW`.
* `exists_free_path`, `free_solves_schrodinger`, `wigner_free`, `wigner_free_transport`,
  `wigner_free_moyal`: the same for the free packet, with `∂ₜW = -p ∂ₓW`.
* `exists_schwartz_excited`, `schrodingerHam_excited`, `wigner_excited_origin_neg`,
  `wigner_excited_moyal_stationary`: the first excited state, `W(0,0) < 0`, and its vanishing
  Moyal bracket.

Proof sketch. Both paths are written as `λ(t) e^{-α(t)x² + w(t)x}` (`α = 1/2`, `w = a e^{-it}` for
the coherent state; `α = 1/(2(1 + it))`, `w = 0` for the free packet), so `gaussian_path_hasDeriv`
gives Schwartz-topology differentiability; the Schrödinger equation is checked pointwise from
`(e^{-αx² + wx})'' = ((w - 2αx)² - 2α) e^{-αx² + wx}`, using `w' = -iw` and `α' = -2iα²`. The
coherent-state correlation is that of the ground state shifted by `a cos t` and modulated by
`a sin t`, so `wigner_gaussian` gives its Wigner function. For the free packet the correlation is a
complex Gaussian in `y`, and Mathlib's Gaussian Fourier integral gives the closed form; the prefactor
`|(1 + it)^{-1/2}|² = (1 + t²)^{-1/2}` cancels. At the origin the excited-state integrand is
`-(y²/4) e^{-y²/4}`, whose integral is negative.

Not covered: coherent states of general frequency, mass or `ħ`, squeezed states, higher excited
states, and existence of Schrödinger dynamics for general initial data.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap ComplexConjugate Filter Topology Polynomial

/-! ### Gaussian functions and the Schrödinger operator -/

private lemma gauss_hasDerivAt (c α w : ℂ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y))
      ((w - 2 * α * y) * (c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y))) y := by
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (y : ℂ)) y := by
    simpa using (hasDerivAt_pow 2 (y : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := (hasDerivAt_id (y : ℂ)).comp_ofReal
  have hin := (h1.const_mul (-α)).add (h2.const_mul w)
  exact (hin.cexp.const_mul c).congr_deriv (by simp only [Pi.add_apply]; ring)

private lemma gauss_deriv2 (c α w : ℂ) (z : ℝ) :
    deriv (deriv (fun y : ℝ => c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y))) z =
      ((w - 2 * α * z) ^ 2 - 2 * α) * (c * Complex.exp (-α * (z : ℂ) ^ 2 + w * z)) := by
  have hD : deriv (fun y : ℝ => c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y)) =
      fun y : ℝ => (w - 2 * α * y) * (c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y)) :=
    funext fun y => (gauss_hasDerivAt c α w y).deriv
  rw [hD]
  have hl : HasDerivAt (fun y : ℝ => w - 2 * α * (y : ℂ)) (-(2 * α)) z := by
    simpa using (((hasDerivAt_id (z : ℂ)).comp_ofReal).const_mul (2 * α)).const_sub w
  exact ((hl.mul (gauss_hasDerivAt c α w z)).deriv).trans (by ring)

private lemma momOpS_sq_apply (φ : 𝓢(ℝ, ℂ)) (z : ℝ) :
    (momOpS 1 ^ 2) φ z = -deriv (deriv (φ : ℝ → ℂ)) z := by
  rw [pow_two]
  change momOpS 1 (momOpS 1 φ) z = _
  have hfun : (momOpS 1 φ : ℝ → ℂ) = fun y => -(Complex.I * ((1 : ℝ) : ℂ)) * deriv (φ : ℝ → ℂ) y :=
    funext fun y => momOpS_apply 1 φ y
  rw [momOpS_apply, hfun, deriv_const_mul_field']
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma ham_osc_apply (φ : 𝓢(ℝ, ℂ)) (z : ℝ) :
    schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) φ z =
      (1 / 2 : ℂ) * (momOpS 1 ^ 2) φ z + (1 / 2 : ℂ) * ((z : ℂ) ^ 2 * φ z) := by
  have hV : Polynomial.aeval posOpS ((C (1 / 2 : ℝ) * X ^ 2).map (algebraMap ℝ ℂ)) =
      (1 / 2 : ℂ) • posOpS ^ 2 := by
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    congr 1
    simp
  have hX2 : (posOpS ^ 2) φ z = (z : ℂ) ^ 2 * φ z := by
    rw [pow_two]
    change posOpS (posOpS φ) z = _
    rw [posOpS_apply, posOpS_apply]; ring
  rw [schrodingerHam, hV, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply, hX2]
  simp only [smul_eq_mul]
  push_cast
  ring

private lemma ham_free_apply (φ : 𝓢(ℝ, ℂ)) (z : ℝ) :
    schrodingerHam 1 1 0 φ z = (1 / 2 : ℂ) * (momOpS 1 ^ 2) φ z := by
  rw [schrodingerHam, Polynomial.map_zero, map_zero, add_zero]
  simp only [smul_apply, smul_eq_mul]
  push_cast
  ring

/-- `Ĥψ` for a Gaussian `ψ = c e^{-αx² + wx}` in the oscillator potential. -/
private lemma ham_osc_gauss (φ : 𝓢(ℝ, ℂ)) (c α w : ℂ)
    (hφ : ∀ y : ℝ, φ y = c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y)) (z : ℝ) :
    schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) φ z =
      ((1 / 2 : ℂ) * (2 * α - (w - 2 * α * z) ^ 2 + (z : ℂ) ^ 2)) * φ z := by
  have hfun : (φ : ℝ → ℂ) = fun y : ℝ => c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y) := funext hφ
  rw [ham_osc_apply, momOpS_sq_apply, hfun, gauss_deriv2]
  ring

private lemma ham_free_gauss (φ : 𝓢(ℝ, ℂ)) (c α w : ℂ)
    (hφ : ∀ y : ℝ, φ y = c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y)) (z : ℝ) :
    schrodingerHam 1 1 0 φ z = ((1 / 2 : ℂ) * (2 * α - (w - 2 * α * z) ^ 2)) * φ z := by
  have hfun : (φ : ℝ → ℂ) = fun y : ℝ => c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y) := funext hφ
  rw [ham_free_apply, momOpS_sq_apply, hfun, gauss_deriv2]
  ring

private lemma pi_quarter_sq : (Real.pi ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, Real.sqrt_eq_rpow,
    ← Real.rpow_neg Real.pi_pos.le]
  norm_num

/-! ### The coherent state -/

/-- The harmonic-oscillator coherent state with `ħ = m = ω = 1`:
`ψ_t(x) = π^{-1/4} exp(-(x - a cos t)²/2 - i a sin t · x + i(a² sin 2t/4 - t/2))`. -/
noncomputable def coherentWave (a t x : ℝ) : ℂ :=
  ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
    Complex.exp (-(((x - a * Real.cos t) ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((a * Real.sin t * x : ℝ) : ℂ) +
      Complex.I * ((a ^ 2 * Real.sin (2 * t) / 4 - t / 2 : ℝ) : ℂ))

/-- `w(t) = a e^{-it}`. -/
private noncomputable def cohW (a t : ℝ) : ℂ :=
  ((a * Real.cos t : ℝ) : ℂ) - Complex.I * ((a * Real.sin t : ℝ) : ℂ)

private noncomputable def cohW' (a t : ℝ) : ℂ :=
  ((-(a * Real.sin t) : ℝ) : ℂ) - Complex.I * ((a * Real.cos t : ℝ) : ℂ)

private noncomputable def cohW'' (a t : ℝ) : ℂ :=
  ((-(a * Real.cos t) : ℝ) : ℂ) - Complex.I * ((-(a * Real.sin t) : ℝ) : ℂ)

/-- The exponent of the prefactor, `-(a cos t)²/2 + iθ(t)`. -/
private noncomputable def cohL (a t : ℝ) : ℂ :=
  -(((a * Real.cos t) ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((a ^ 2 * Real.sin (2 * t) / 4 - t / 2 : ℝ) : ℂ)

private noncomputable def cohL' (a t : ℝ) : ℂ :=
  ((a ^ 2 * Real.cos t * Real.sin t : ℝ) : ℂ) +
    Complex.I * ((a ^ 2 * Real.cos (2 * t) / 2 - 1 / 2 : ℝ) : ℂ)

private noncomputable def cohLam (a t : ℝ) : ℂ :=
  ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (cohL a t)

private lemma coherentWave_eq (a t x : ℝ) :
    coherentWave a t x = cohLam a t * Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2 + cohW a t * x) := by
  rw [coherentWave, cohLam, mul_assoc ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ), ← Complex.exp_add]
  congr 2
  simp only [cohL, cohW]
  push_cast
  ring

private lemma cohW_hasDerivAt (a t : ℝ) : HasDerivAt (cohW a) (cohW' a t) t := by
  have h1 := ((Real.hasDerivAt_cos t).const_mul a).ofReal_comp
  have h2 := (((Real.hasDerivAt_sin t).const_mul a).ofReal_comp).const_mul Complex.I
  exact (h1.sub h2).congr_deriv (by simp only [cohW']; push_cast; ring)

private lemma cohW'_hasDerivAt (a t : ℝ) : HasDerivAt (cohW' a) (cohW'' a t) t := by
  have h1 := (((Real.hasDerivAt_sin t).const_mul a).neg).ofReal_comp
  have h2 := (((Real.hasDerivAt_cos t).const_mul a).ofReal_comp).const_mul Complex.I
  exact (h1.sub h2).congr_deriv (by simp only [cohW'']; push_cast; ring)

private lemma cohW''_continuous (a : ℝ) : Continuous (cohW'' a) := by
  unfold cohW''; fun_prop

private lemma cohL_hasDerivAt (a t : ℝ) : HasDerivAt (cohL a) (cohL' a t) t := by
  have d1 : HasDerivAt (fun s => (a * Real.cos s) ^ 2 / 2) (-(a ^ 2 * Real.cos t * Real.sin t)) t :=
    ((((Real.hasDerivAt_cos t).const_mul a).pow 2).div_const 2).congr_deriv (by simp; ring)
  have d2 : HasDerivAt (fun s => a ^ 2 * Real.sin (2 * s) / 4 - s / 2)
      (a ^ 2 * Real.cos (2 * t) / 2 - 1 / 2) t :=
    (((((hasDerivAt_id t).const_mul 2).sin.const_mul (a ^ 2)).div_const 4).sub
      ((hasDerivAt_id t).div_const 2)).congr_deriv (by simp; ring)
  have h := (d1.ofReal_comp.neg).add (d2.ofReal_comp.const_mul Complex.I)
  exact h.congr_deriv (by simp only [cohL']; push_cast; ring)

private lemma cohLam_hasDerivAt (a t : ℝ) :
    HasDerivAt (cohLam a) (cohLam a t * cohL' a t) t :=
  (((cohL_hasDerivAt a t).cexp).const_mul _).congr_deriv (by simp only [cohLam]; ring)


private lemma conj_coherentWave (a t u : ℝ) :
    conj (coherentWave a t u) = ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (-(((u - a * Real.cos t) ^ 2 / 2 : ℝ) : ℂ) +
        Complex.I * ((a * Real.sin t * u : ℝ) : ℂ) -
        Complex.I * ((a ^ 2 * Real.sin (2 * t) / 4 - t / 2 : ℝ) : ℂ)) := by
  rw [coherentWave, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- **The coherent state is a path of Schwartz functions.** -/
theorem exists_coherent_path (a : ℝ) :
    ∃ ψ : ℝ → 𝓢(ℝ, ℂ), ∀ t x, ψ t x = coherentWave a t x := by
  choose ψ hψ using fun t : ℝ =>
    exists_schwartz_poly_gaussian (C (cohLam a t)) (1 / 2) (cohW a t) (by norm_num)
  refine ⟨ψ, fun t x => ?_⟩
  rw [hψ, coherentWave_eq, eval_C]

/-- **The coherent state solves the Schrödinger equation.** For `ħ = m = 1` and `V = x²/2`, the
coherent state is differentiable in the Schwartz topology at every `t`, and its derivative `ψ'`
satisfies `i ψ' = Ĥ ψ_t`. -/
theorem coherent_solves_schrodinger (a : ℝ) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentWave a t x) (t : ℝ) :
    ∃ ψ' : 𝓢(ℝ, ℂ), Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
      (Complex.I * ((1 : ℝ) : ℂ)) • ψ' = schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) (ψ t) := by
  obtain ⟨ψ', hψ'⟩ := exists_schwartz_poly_gaussian
    (C (cohLam a t * cohL' a t) + C (cohLam a t * cohW' a t) * X) (1 / 2) (cohW a t) (by norm_num)
  have hform : ∀ s (x : ℝ), ψ s x =
      cohLam a s * Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2 + cohW a s * x) := fun s x => by
    rw [hψ, coherentWave_eq]
  refine ⟨ψ', ?_, ?_⟩
  · refine gaussian_path_hasDeriv (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) (cohW a) (cohW' a)
      (cohW'' a) (cohLam a) (fun s => hasDerivAt_const s _) (fun s => hasDerivAt_const s _)
      continuous_const (fun s => cohW_hasDerivAt a s) (fun s => cohW'_hasDerivAt a s)
      (cohW''_continuous a) (fun _ => by norm_num) t _ (cohLam_hasDerivAt a t) ψ hform ψ'
      (fun x => ?_)
    rw [hψ']
    simp only [eval_add, eval_mul, eval_C, eval_X]
    ring
  · ext z
    have hc2 : Real.cos (2 * t) = Real.cos t ^ 2 - Real.sin t ^ 2 := by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq t]
    rw [smul_apply, smul_eq_mul, ham_osc_gauss (ψ t) (cohLam a t) (1 / 2) (cohW a t) (hform t) z,
      hψ', hform]
    simp only [eval_add, eval_mul, eval_C, eval_X, cohL', cohW', cohW, hc2]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

/-- **Wigner function of the coherent state.** With `ħ = 1`,
`W_t(x,p) = π⁻¹ exp(-(x - a cos t)² - (p + a sin t)²)`: a Gaussian centred on the classical
trajectory `(a cos t, -a sin t)`. -/
theorem wigner_coherent (a : ℝ) (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = coherentWave a t x)
    (t x p : ℝ) :
    wigner 1 (ψ t) x p =
      ((Real.exp (-(x - a * Real.cos t) ^ 2 - (p + a * Real.sin t) ^ 2) / Real.pi : ℝ) : ℂ) := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_gaussian
  have hPt : ∀ y : ℝ, wignerCorr (ψ t) x y * Complex.exp (((p * y / 1 : ℝ) : ℂ) * Complex.I) =
      (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (wignerCorr φ (x - a * Real.cos t) y *
        Complex.exp ((((p + a * Real.sin t) * y / 1 : ℝ) : ℂ) * Complex.I)) := by
    intro y
    have key : ∀ (q A B D A' B' D' : ℂ), A + B + D = A' + B' + D' →
        q * Complex.exp A * (q * Complex.exp B) * Complex.exp D =
          q ^ 2 * (Complex.exp A' * Complex.exp B' * Complex.exp D') := by
      intro q A B D A' B' D' h
      rw [show q * Complex.exp A * (q * Complex.exp B) * Complex.exp D =
          q ^ 2 * Complex.exp (A + B + D) by rw [Complex.exp_add, Complex.exp_add]; ring,
        show Complex.exp A' * Complex.exp B' * Complex.exp D' = Complex.exp (A' + B' + D') by
          rw [Complex.exp_add, Complex.exp_add], h]
    simp only [wignerCorr, hψ, hφ, conj_coherentWave, Complex.conj_ofReal]
    rw [coherentWave, ← pi_quarter_sq, Complex.ofReal_pow, Complex.ofReal_exp,
      Complex.ofReal_exp]
    refine key _ _ _ _ _ _ _ ?_
    push_cast
    ring
  have hW := wigner_gaussian φ hφ (x - a * Real.cos t) (p + a * Real.sin t)
  rw [wigner] at hW
  rw [wigner, integral_congr_ae (Filter.Eventually.of_forall hPt), integral_const_mul]
  calc ((2 * Real.pi * 1 : ℝ) : ℂ)⁻¹ * ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * _) =
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (((2 * Real.pi * 1 : ℝ) : ℂ)⁻¹ * ∫ y : ℝ,
          wignerCorr φ (x - a * Real.cos t) y *
            Complex.exp ((((p + a * Real.sin t) * y / 1 : ℝ) : ℂ) * Complex.I)) := by ring
    _ = _ := by
      rw [hW, ← Complex.ofReal_mul]
      congr 1
      have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hss : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      generalize Real.sqrt Real.pi = r at hs hss ⊢
      rw [← hss]
      field_simp


/-- **Rigid rotation in phase space.** The coherent-state Wigner function at time `t` is the one at
time `0` rotated by the angle `t`: `W_t(x,p) = W_0(x cos t - p sin t, x sin t + p cos t)`. -/
theorem wigner_coherent_rotation (a : ℝ) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentWave a t x) (t x p : ℝ) :
    wigner 1 (ψ t) x p =
      wigner 1 (ψ 0) (x * Real.cos t - p * Real.sin t) (x * Real.sin t + p * Real.cos t) := by
  rw [wigner_coherent a ψ hψ, wigner_coherent a ψ hψ, Real.cos_zero, Real.sin_zero]
  congr 3
  linear_combination (x ^ 2 + p ^ 2 - a ^ 2) * Real.sin_sq_add_cos_sq t

/-- The closed-form time derivative of the coherent-state Wigner function. -/
theorem wigner_coherent_hasDerivAt (a : ℝ) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentWave a t x) (t x p : ℝ) :
    HasDerivAt (fun s => wigner 1 (ψ s) x p)
      ((Real.exp (-(x - a * Real.cos t) ^ 2 - (p + a * Real.sin t) ^ 2) / Real.pi *
        (-2 * a * ((x - a * Real.cos t) * Real.sin t + (p + a * Real.sin t) * Real.cos t)) :
          ℝ) : ℂ) t := by
  have hfun : (fun s => wigner 1 (ψ s) x p) = fun s =>
      ((Real.exp (-(x - a * Real.cos s) ^ 2 - (p + a * Real.sin s) ^ 2) / Real.pi : ℝ) : ℂ) :=
    funext fun s => wigner_coherent a ψ hψ s x p
  rw [hfun]
  have hin : HasDerivAt (fun s => -(x - a * Real.cos s) ^ 2 - (p + a * Real.sin s) ^ 2)
      (-2 * a * ((x - a * Real.cos t) * Real.sin t + (p + a * Real.sin t) * Real.cos t)) t := by
    have h1 := ((((Real.hasDerivAt_cos t).const_mul a).const_sub x).pow 2).neg
    have h2 := (((Real.hasDerivAt_sin t).const_mul a).const_add p).pow 2
    exact (h1.sub h2).congr_deriv (by simp; ring)
  exact ((hin.exp.div_const Real.pi).ofReal_comp).congr_deriv (by push_cast; ring)

/-- **The coherent state is not stationary.** For `a ≠ 0` the Wigner function moves: at the
phase-space point `(a cos t + sin t, cos t - a sin t)` its time derivative is `-2a e⁻¹/π ≠ 0`. -/
theorem wigner_coherent_not_stationary (a : ℝ) (ha : a ≠ 0) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentWave a t x) (t : ℝ) :
    deriv (fun s => wigner 1 (ψ s) (a * Real.cos t + Real.sin t) (Real.cos t - a * Real.sin t)) t =
        ((-2 * a * Real.exp (-1) / Real.pi : ℝ) : ℂ) ∧
      deriv (fun s => wigner 1 (ψ s) (a * Real.cos t + Real.sin t)
        (Real.cos t - a * Real.sin t)) t ≠ 0 := by
  have hD := (wigner_coherent_hasDerivAt a ψ hψ t (a * Real.cos t + Real.sin t)
    (Real.cos t - a * Real.sin t)).deriv
  have hval : Real.exp (-(a * Real.cos t + Real.sin t - a * Real.cos t) ^ 2 -
      (Real.cos t - a * Real.sin t + a * Real.sin t) ^ 2) / Real.pi *
      (-2 * a * ((a * Real.cos t + Real.sin t - a * Real.cos t) * Real.sin t +
        (Real.cos t - a * Real.sin t + a * Real.sin t) * Real.cos t)) =
      -2 * a * Real.exp (-1) / Real.pi := by
    have h1 : -(a * Real.cos t + Real.sin t - a * Real.cos t) ^ 2 -
        (Real.cos t - a * Real.sin t + a * Real.sin t) ^ 2 = -1 := by
      linear_combination (-1 : ℝ) * Real.sin_sq_add_cos_sq t
    have h2 : (a * Real.cos t + Real.sin t - a * Real.cos t) * Real.sin t +
        (Real.cos t - a * Real.sin t + a * Real.sin t) * Real.cos t = 1 := by
      linear_combination Real.sin_sq_add_cos_sq t
    rw [h1, h2]
    ring
  rw [hval] at hD
  refine ⟨hD, ?_⟩
  rw [hD]
  have hne : -2 * a * Real.exp (-1) / Real.pi ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) (Real.exp_pos _).ne')
      Real.pi_pos.ne'
  exact_mod_cast hne

/-- **Moyal evolution of the coherent state is classical Liouville flow.** Instantiating the Moyal
evolution equation on the coherent-state path (`ħ = m = 1`, `V = x²/2`) gives
`∂ₜW = -p ∂ₓW + x ∂ₚW`: for a quadratic potential the Moyal bracket is the Poisson bracket. -/
theorem wigner_coherent_moyal (a : ℝ) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentWave a t x) (t x p : ℝ) :
    HasDerivAt (fun s => wigner 1 (ψ s) x p)
      (-(p : ℂ) * deriv (fun x' => wigner 1 (ψ t) x' p) x +
        (x : ℂ) * deriv (fun p' => wigner 1 (ψ t) x p') p) t := by
  obtain ⟨ψ', hD, hS⟩ := coherent_solves_schrodinger a ψ hψ t
  have h := moyal_evolution_wigner 1 1 one_pos one_ne_zero (C (1 / 2 : ℝ) * X ^ 2) ψ
    (fun _ => ψ') t hD hS x p
  have hV : (C (1 / 2 : ℝ) * X ^ 2 : ℝ[X]) = monomial 2 (1 / 2) := C_mul_X_pow_eq_monomial
  rw [hV, natDegree_monomial_eq 2 (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_monomial] at h
  norm_num [Nat.choose] at h
  simpa [iteratedDeriv_one] using h


/-! ### The free Gaussian wave packet -/

/-- The free Gaussian packet with `ħ = m = 1` and initial state `π^{-1/4} e^{-x²/2}`:
`ψ_t(x) = π^{-1/4} (1 + it)^{-1/2} exp(-x²/(2(1 + it)))` (principal branch). -/
noncomputable def freeWave (t x : ℝ) : ℂ :=
  ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (1 + Complex.I * t) ^ (-(1 / 2 : ℂ)) *
    Complex.exp (-(x : ℂ) ^ 2 / (2 * (1 + Complex.I * t)))

private lemma freeG_ne (t : ℝ) : (1 + Complex.I * t : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

private lemma freeG_slit (t : ℝ) : (1 + Complex.I * t : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))

private lemma freeG_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => (1 + Complex.I * s : ℂ)) Complex.I t := by
  simpa using ((hasDerivAt_id (t : ℂ)).comp_ofReal.const_mul Complex.I).const_add 1

private noncomputable def freeA (t : ℝ) : ℂ := (2 * (1 + Complex.I * t))⁻¹

private noncomputable def freeA' (t : ℝ) : ℂ := -(Complex.I / 2) * ((1 + Complex.I * t) ^ 2)⁻¹

private noncomputable def freeA'' (t : ℝ) : ℂ := -((1 + Complex.I * t) ^ 3)⁻¹

private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]; ring

private lemma freeA_hasDerivAt (t : ℝ) : HasDerivAt freeA (freeA' t) t := by
  have hg := freeG_ne t
  have h := ((freeG_hasDerivAt t).const_mul 2).inv (mul_ne_zero two_ne_zero hg)
  refine h.congr_deriv ?_
  simp only [freeA']
  field_simp

private lemma freeA'_hasDerivAt (t : ℝ) : HasDerivAt freeA' (freeA'' t) t := by
  have hg := freeG_ne t
  have h := (((freeG_hasDerivAt t).pow 2).inv (pow_ne_zero 2 hg)).const_mul (-(Complex.I / 2))
  refine h.congr_deriv ?_
  simp only [freeA'', Pi.pow_apply]
  field_simp
  ring_nf
  simp only [Complex.I_sq, I_pow_three]
  ring

private lemma freeA''_continuous : Continuous freeA'' := by
  unfold freeA''
  exact (Continuous.inv₀ (by fun_prop) fun t => pow_ne_zero 3 (freeG_ne t)).neg

private lemma freeA_re_pos (t : ℝ) : 0 < (freeA t).re := by
  rw [freeA, Complex.inv_re]
  have hn : 0 < Complex.normSq (2 * (1 + Complex.I * t)) :=
    Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero (freeG_ne t))
  apply div_pos _ hn
  simp

private noncomputable def freeLam (t : ℝ) : ℂ :=
  ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (1 + Complex.I * t) ^ (-(1 / 2 : ℂ))

private noncomputable def freeLam' (t : ℝ) : ℂ :=
  freeLam t * (-(1 / 2 : ℂ) * Complex.I / (1 + Complex.I * t))

private lemma freeLam_hasDerivAt (t : ℝ) : HasDerivAt freeLam (freeLam' t) t := by
  have h := ((Complex.hasStrictDerivAt_cpow_const (c := -(1 / 2 : ℂ)) (freeG_slit t)).hasDerivAt.comp
    t (freeG_hasDerivAt t)).const_mul ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)
  refine h.congr_deriv ?_
  rw [Complex.cpow_sub _ _ (freeG_ne t), Complex.cpow_one, freeLam', freeLam]
  field_simp

private lemma freeWave_eq (t x : ℝ) :
    freeWave t x = freeLam t * Complex.exp (-freeA t * (x : ℂ) ^ 2 + 0 * x) := by
  rw [freeWave, freeLam, freeA]
  congr 2
  field_simp
  ring

/-- **The free packet is a path of Schwartz functions.** -/
theorem exists_free_path : ∃ ψ : ℝ → 𝓢(ℝ, ℂ), ∀ t x, ψ t x = freeWave t x := by
  choose ψ hψ using fun t : ℝ =>
    exists_schwartz_poly_gaussian (C (freeLam t)) (freeA t) 0 (freeA_re_pos t)
  refine ⟨ψ, fun t x => ?_⟩
  rw [hψ, freeWave_eq, eval_C]

/-- **The free packet solves the free Schrödinger equation.** For `ħ = m = 1` and `V = 0`, the
packet is differentiable in the Schwartz topology and `i ψ' = Ĥ ψ_t = -ψ_t''/2`. -/
theorem free_solves_schrodinger (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = freeWave t x) (t : ℝ) :
    ∃ ψ' : 𝓢(ℝ, ℂ), Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
      (Complex.I * ((1 : ℝ) : ℂ)) • ψ' = schrodingerHam 1 1 0 (ψ t) := by
  obtain ⟨ψ', hψ'⟩ := exists_schwartz_poly_gaussian
    (C (freeLam' t) + C (freeLam t * -freeA' t) * X ^ 2) (freeA t) 0 (freeA_re_pos t)
  have hform : ∀ s (x : ℝ), ψ s x = freeLam s * Complex.exp (-freeA s * (x : ℂ) ^ 2 + 0 * x) :=
    fun s x => by rw [hψ, freeWave_eq]
  refine ⟨ψ', ?_, ?_⟩
  · refine gaussian_path_hasDeriv freeA freeA' freeA'' (fun _ => 0) (fun _ => 0) (fun _ => 0)
      freeLam freeA_hasDerivAt freeA'_hasDerivAt freeA''_continuous
      (fun s => hasDerivAt_const s _) (fun s => hasDerivAt_const s _) continuous_const
      freeA_re_pos t _ (freeLam_hasDerivAt t) ψ hform ψ' (fun x => ?_)
    rw [hψ']
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  · ext z
    rw [smul_apply, smul_eq_mul, ham_free_gauss (ψ t) (freeLam t) (freeA t) 0 (hform t) z,
      hψ', hform]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, freeLam', freeA', freeA]
    have hg := freeG_ne t
    field_simp
    ring_nf
    simp only [Complex.I_sq, I_pow_three, Complex.ofReal_one]
    ring


private lemma norm_freeG (t : ℝ) : ‖(1 + Complex.I * t : ℂ)‖ = Real.sqrt (1 + t ^ 2) := by
  rw [show (1 + Complex.I * t : ℂ) = ((1 : ℝ) : ℂ) + (t : ℝ) * Complex.I by push_cast; ring,
    Complex.norm_add_mul_I]
  norm_num

private lemma conj_mul_cpow_half (t : ℝ) :
    conj ((1 + Complex.I * t : ℂ) ^ (-(1 / 2 : ℂ))) * (1 + Complex.I * t : ℂ) ^ (-(1 / 2 : ℂ)) =
      (((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj', Complex.norm_cpow_of_ne_zero (freeG_ne t), norm_freeG]
  have hpos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hre : (-(1 / 2 : ℂ)).re = -(1 / 2) := by norm_num
  have him : (-(1 / 2 : ℂ)).im = 0 := by norm_num
  rw [hre, him, mul_zero, Real.exp_zero, div_one, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hpos.le]
  norm_num [Real.rpow_neg_one]

/-- **Wigner function of the free packet.** With `ħ = 1`,
`W_t(x,p) = π⁻¹ exp(-(x - pt)² - p²)`. -/
theorem wigner_free (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = freeWave t x) (t x p : ℝ) :
    wigner 1 (ψ t) x p = ((Real.exp (-(x - p * t) ^ 2 - p ^ 2) / Real.pi : ℝ) : ℂ) := by
  have hs : (0 : ℝ) < 1 + t ^ 2 := by positivity
  set A : ℝ := (Real.sqrt Real.pi)⁻¹ with hA
  set B : ℝ := (Real.sqrt (1 + t ^ 2))⁻¹ with hB
  set c0 : ℝ := -(x ^ 2) / (1 + t ^ 2) with hc0
  set T : ℝ := p - t * x / (1 + t ^ 2) with hT
  set b : ℝ := (4 * (1 + t ^ 2))⁻¹ with hb
  have key : ∀ (q Lc L A1 A2 D r1 r2 e0 X Y : ℂ), q * q = r1 → Lc * L = r2 →
      A1 + A2 + D = e0 + (X + Y) →
      q * Lc * Complex.exp A1 * (q * L * Complex.exp A2) * Complex.exp D =
        r1 * r2 * Complex.exp e0 * (Complex.exp X * Complex.exp Y) := by
    intro q Lc L A1 A2 D r1 r2 e0 X Y h1 h2 h3
    rw [← h1, ← h2, ← Complex.exp_add X Y, mul_assoc (q * q * (Lc * L)), ← Complex.exp_add, ← h3,
      Complex.exp_add, Complex.exp_add]
    ring
  have hPt : ∀ y : ℝ, wignerCorr (ψ t) x y * Complex.exp (((p * y / 1 : ℝ) : ℂ) * Complex.I) =
      (A : ℂ) * (B : ℂ) * Complex.exp (c0 : ℂ) *
        (Complex.exp (Complex.I * (T : ℂ) * y) * Complex.exp (-(b : ℂ) * (y : ℂ) ^ 2)) := by
    intro y
    simp only [wignerCorr, hψ, freeWave, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    refine key _ _ _ _ _ _ _ _ _ _ _ ?_ (conj_mul_cpow_half t) ?_
    · rw [← Complex.ofReal_mul, ← pow_two, pi_quarter_sq]
    · have hs' : (1 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hs.ne'
      have hinv : (2 * (1 + Complex.I * t) : ℂ)⁻¹ = (1 - Complex.I * t) / (2 * (1 + (t : ℂ) ^ 2)) := by
        rw [eq_div_iff (mul_ne_zero two_ne_zero hs'), inv_mul_eq_iff_eq_mul₀
          (mul_ne_zero two_ne_zero (freeG_ne t))]
        ring_nf; rw [Complex.I_sq]; ring
      simp only [div_eq_mul_inv, hinv, map_mul, map_inv₀, map_add, map_sub, map_neg, map_pow,
        map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      rw [hc0, hT, hb]
      push_cast
      field_simp
      ring
  have hbpos : 0 < ((b : ℝ) : ℂ).re := by rw [Complex.ofReal_re, hb]; positivity
  rw [wigner, integral_congr_ae (Filter.Eventually.of_forall hPt), integral_const_mul,
    fourierIntegral_gaussian hbpos (T : ℂ)]
  have hSqrt : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) =
      ((2 * Real.sqrt Real.pi * Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) / (b : ℂ) = ((4 * Real.pi * (1 + t ^ 2) : ℝ) : ℂ) by
        rw [hb]; push_cast; field_simp,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hExp : Complex.exp (-(T : ℂ) ^ 2 / (4 * (b : ℂ))) =
      ((Real.exp (-((1 + t ^ 2) * T ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    rw [hb]
    push_cast
    field_simp
  have hreal : (2 * Real.pi * 1)⁻¹ * (A * B * Real.exp c0 *
      ((2 * Real.sqrt Real.pi * Real.sqrt (1 + t ^ 2)) * Real.exp (-((1 + t ^ 2) * T ^ 2)))) =
      Real.exp (-(x - p * t) ^ 2 - p ^ 2) / Real.pi := by
    have hE : Real.exp (-(x - p * t) ^ 2 - p ^ 2) =
        Real.exp c0 * Real.exp (-((1 + t ^ 2) * T ^ 2)) := by
      rw [← Real.exp_add, hc0, hT]
      congr 1
      field_simp
      ring
    rw [hE, hA, hB]
    have h1 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have h2 : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hs
    field_simp
  rw [hSqrt, hExp, ← hreal]
  push_cast
  ring

/-- **Free transport of the Wigner function.** The free-packet Wigner function is transported
along straight classical trajectories: `W_t(x,p) = W_0(x - pt, p)`. -/
theorem wigner_free_transport (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = freeWave t x)
    (t x p : ℝ) : wigner 1 (ψ t) x p = wigner 1 (ψ 0) (x - p * t) p := by
  rw [wigner_free ψ hψ, wigner_free ψ hψ, mul_zero, sub_zero]

/-- **Moyal evolution of the free packet.** Instantiating the Moyal evolution equation on the free
packet (`ħ = m = 1`, `V = 0`) gives the free Liouville equation `∂ₜW = -p ∂ₓW`. -/
theorem wigner_free_moyal (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = freeWave t x) (t x p : ℝ) :
    HasDerivAt (fun s => wigner 1 (ψ s) x p)
      (-(p : ℂ) * deriv (fun x' => wigner 1 (ψ t) x' p) x) t := by
  obtain ⟨ψ', hD, hS⟩ := free_solves_schrodinger ψ hψ t
  have h := moyal_evolution_wigner 1 1 one_pos one_ne_zero 0 ψ (fun _ => ψ') t hD hS x p
  simpa using h


/-! ### The first excited oscillator state -/

private lemma excited_form (x : ℝ) :
    (((x * Real.exp (-(x ^ 2) / 2)) : ℝ) : ℂ) =
      (x : ℂ) * (1 * Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2 + 0 * x)) := by
  push_cast
  congr 1
  rw [one_mul]
  congr 1
  ring

/-- **The first excited state is a Schwartz function.** -/
theorem exists_schwartz_excited :
    ∃ φ : 𝓢(ℝ, ℂ), ∀ x : ℝ, φ x = ((x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ) := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_poly_gaussian X (1 / 2) 0 (by norm_num)
  refine ⟨φ, fun x => ?_⟩
  rw [hφ, excited_form, eval_X, one_mul]

/-- **First excited oscillator state.** With `ħ = m = 1` and `V = x²/2`, `x e^{-x²/2}` is an
eigenfunction of `Ĥ` with eigenvalue `3/2`. -/
theorem schrodingerHam_excited (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) :
    schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) φ = (3 / 2 : ℂ) • φ := by
  set G : ℝ → ℂ := fun y => 1 * Complex.exp (-(1 / 2 : ℂ) * (y : ℂ) ^ 2 + 0 * y) with hGdef
  have hfun : (φ : ℝ → ℂ) = fun y : ℝ => (y : ℂ) * G y :=
    funext fun y => by rw [hφ, excited_form]
  have hG : ∀ y : ℝ, HasDerivAt G ((0 - 2 * (1 / 2 : ℂ) * y) * G y) y :=
    fun y => gauss_hasDerivAt 1 (1 / 2) 0 y
  have hId : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y :=
    fun y => (hasDerivAt_id (y : ℂ)).comp_ofReal
  have hD1 : deriv (fun y : ℝ => (y : ℂ) * G y) = fun y : ℝ => (1 - (y : ℂ) ^ 2) * G y :=
    funext fun y => (((hId y).mul (hG y)).congr_deriv (by ring)).deriv
  have hSq : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 1 - (y : ℂ) ^ 2) (-(2 * (y : ℂ))) y := fun y => by
    simpa using ((hasDerivAt_pow 2 (y : ℂ)).comp_ofReal).const_sub 1
  ext z
  have hD2 : HasDerivAt (fun y : ℝ => (1 - (y : ℂ) ^ 2) * G y)
      (-(2 * (z : ℂ)) * G z + (1 - (z : ℂ) ^ 2) * ((0 - 2 * (1 / 2 : ℂ) * z) * G z)) z :=
    (hSq z).mul (hG z)
  rw [smul_apply, smul_eq_mul, ham_osc_apply, momOpS_sq_apply, hfun, hD1, hD2.deriv]
  ring

/-- **Negativity of the excited-state Wigner function.** For `φ(x) = x e^{-x²/2}` and `ħ = 1`,
`W(0,0)` is real and negative, so the Wigner function is not a probability density
(the standard non-classicality witness). -/
theorem wigner_excited_origin_neg (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) :
    (wigner 1 φ 0 0).re < 0 ∧ (wigner 1 φ 0 0).im = 0 := by
  have hint : Integrable (fun y : ℝ => y ^ 2 * Real.exp (-(1 / 4) * y ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (-1 : ℝ) < 2)
    simpa only [Real.rpow_two] using h
  have hpos : 0 < ∫ y : ℝ, y ^ 2 * Real.exp (-(1 / 4) * y ^ 2) := by
    refine (integral_pos_iff_support_of_nonneg (fun y => by positivity) hint).mpr ?_
    have hsub : Set.Ioi (0 : ℝ) ⊆
        Function.support (fun y : ℝ => y ^ 2 * Real.exp (-(1 / 4) * y ^ 2)) := by
      intro y hy
      have hy' : (0 : ℝ) < y := hy
      exact (mul_pos (pow_pos hy' 2) (Real.exp_pos _)).ne'
    exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono hsub)
  have hPt : ∀ y : ℝ, wignerCorr φ 0 y * Complex.exp (((0 * y / 1 : ℝ) : ℂ) * Complex.I) =
      ((-(1 / 4) * (y ^ 2 * Real.exp (-(1 / 4) * y ^ 2)) : ℝ) : ℂ) := by
    intro y
    rw [wignerCorr, hφ, hφ, Complex.conj_ofReal, ← Complex.ofReal_mul,
      show (0 : ℝ) * y / 1 = 0 by ring, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    congr 1
    rw [mul_mul_mul_comm, ← Real.exp_add]
    ring_nf
  have hval : wigner 1 φ 0 0 = (((2 * Real.pi * 1)⁻¹ *
      (-(1 / 4) * ∫ y : ℝ, y ^ 2 * Real.exp (-(1 / 4) * y ^ 2)) : ℝ) : ℂ) := by
    rw [wigner, integral_congr_ae (Filter.Eventually.of_forall hPt), integral_complex_ofReal,
      integral_const_mul]
    push_cast
    ring
  rw [hval, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have : 0 < (2 * Real.pi * 1)⁻¹ := by positivity
  nlinarith

/-- **Moyal stationarity of the first excited state.** `-p ∂ₓW + x ∂ₚW = 0` for
`φ(x) = x e^{-x²/2}`, `ħ = m = 1`, `V = x²/2`. -/
theorem wigner_excited_moyal_stationary (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) (x p : ℝ) :
    -(p : ℂ) * deriv (fun x' => wigner 1 φ x' p) x +
        (x : ℂ) * deriv (fun p' => wigner 1 φ x p') p = 0 := by
  have h := moyal_bracket_eq_zero_of_eigen 1 1 one_pos one_ne_zero (C (1 / 2 : ℝ) * X ^ 2)
    (3 / 2) φ (by rw [schrodingerHam_excited φ hφ]; push_cast; rfl) x p
  have hV : (C (1 / 2 : ℝ) * X ^ 2 : ℝ[X]) = monomial 2 (1 / 2) := C_mul_X_pow_eq_monomial
  rw [hV, natDegree_monomial_eq 2 (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_monomial] at h
  norm_num [Nat.choose] at h
  simpa [iteratedDeriv_one] using h

end Coelestis.QuantumDynamics
