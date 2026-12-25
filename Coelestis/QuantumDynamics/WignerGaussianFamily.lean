import Coelestis.QuantumDynamics.WignerGaussian
import Coelestis.QuantumDynamics.WignerGaussianPath

/-!
# Gaussian states and coherent states of general mass, frequency and `ħ`: Wigner functions (QD-13)

Theory. Every Gaussian state `φ(x) = λ e^{-αx² + wx}` (`Re α > 0`) has a Gaussian Wigner function,
obtained in closed form from the Fourier transform of a Gaussian. For the harmonic oscillator
`Ĥ = p̂²/2m + mω²x̂²/2`, the coherent state centred on the classical trajectory
`x_c(t) = x₀ cos ωt + p₀/(mω) sin ωt`, `p_c(t) = p₀ cos ωt - mωx₀ sin ωt`,
`ψ_t(x) = (mω/πħ)^{1/4} exp(-(mω/2ħ)(x - x_c)² + i p_c (x - x_c/2)/ħ - iωt/2)`,
solves the Schrödinger equation, and its Wigner function
`W_t(x,p) = (πħ)⁻¹ exp(-(mω/ħ)(x - x_c)² - (p - p_c)²/(mωħ))` is carried rigidly along the
classical phase-space flow.

Version (one degree of freedom). States in `𝓢(ℝ, ℂ)`; `ħ, m, ω > 0` and `x₀, p₀` real;
`Ĥ = schrodingerHam ħ m (mω²/2 · x²)`; differentiability of the path is in the Schwartz topology,
as required by `moyal_evolution_wigner`.

Results.
* `schrodingerHam_quad_gauss`: `Ĥ` applied to a Gaussian, for the potential `k x²`.
* `wigner_gaussian_state`: for `φ = λ e^{-αx² + wx}` with `a = Re α > 0`,
  `W(x,p) = |λ|²/(2πħ) · √(2π/a) · exp(-2a x² + 2 Re w · x - (p/ħ + 2 Im α · x - Im w)²/(2a))`.
* `exists_coherentState_path`, `coherentState_solves_schrodinger`: the coherent state is a path in
  `𝓢(ℝ, ℂ)`, differentiable in the Schwartz topology, solving `iħ ∂ₜψ = Ĥψ`.
* `wigner_coherentState`: the closed-form Wigner function above.
* `wigner_coherentState_flow`: `W_t(x,p) = W_0(x cos ωt - p sin ωt/(mω), p cos ωt + mωx sin ωt)`,
  the Wigner function transported by the classical flow.
* `coherentState_moyal`: the Moyal evolution theorem on this path gives the Liouville equation
  `∂ₜW = -(p/m) ∂ₓW + mω²x ∂ₚW`.

Proof sketch. The Wigner correlation of a Gaussian is `|λ|² e^{-2ax² + 2 Re w x}` times
`e^{iTy - ay²/2}` with `T = p/ħ + 2 Im α x - Im w`; Mathlib's `fourierIntegral_gaussian` evaluates
the `y`-integral. The coherent state is `λ(t) e^{-κx² + w(t)x}` with `κ = mω/2ħ`,
`w = 2κx_c + i p_c/ħ`, so `gaussian_path_hasDeriv` gives Schwartz-topology differentiability; the
Schrödinger equation is checked pointwise from `x_c' = p_c/m`, `p_c' = -mω²x_c` and
`(e^{-κx² + wx})'' = ((w - 2κx)² - 2κ) e^{-κx² + wx}`.

Not covered: squeezed states (see `WignerSqueezed`), general initial data (no
Schrödinger flow on all of `𝓢(ℝ, ℂ)` is constructed), and several degrees of freedom.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap ComplexConjugate Filter Topology Polynomial

/-! ### The Wigner function of a general Gaussian -/

/-- **Wigner function of a Gaussian state.** For `φ(x) = λ e^{-αx² + wx}` with `a = Re α > 0` and
`ħ > 0`, `W(x,p) = |λ|²/(2πħ) √(2π/a) exp(-2ax² + 2 Re w x - (p/ħ + 2 Im α x - Im w)²/(2a))`. (The
identity holds for every real `ħ`, with Lean's `ħ⁻¹ = 0` at `ħ = 0`.) -/
theorem wigner_gaussian_state (ħ : ℝ) (lam α w : ℂ) (hα : 0 < α.re)
    (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x : ℝ, φ x = lam * Complex.exp (-α * (x : ℂ) ^ 2 + w * x))
    (x p : ℝ) :
    wigner ħ φ x p =
      ((‖lam‖ ^ 2 / (2 * Real.pi * ħ) * Real.sqrt (2 * Real.pi / α.re) *
        Real.exp (-2 * α.re * x ^ 2 + 2 * w.re * x -
          (p / ħ + 2 * α.im * x - w.im) ^ 2 / (2 * α.re)) : ℝ) : ℂ) := by
  set a := α.re with ha
  set b := α.im with hb
  set u := w.re with hu
  set v := w.im with hv
  have eα : α = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im α).symm
  have ew : w = (u : ℂ) + (v : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have ecα : conj α = (a : ℂ) - (b : ℂ) * Complex.I := by
    rw [eα]; simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have ecw : conj w = (u : ℂ) - (v : ℂ) * Complex.I := by
    rw [ew]; simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  set T : ℝ := p / ħ + 2 * b * x - v with hT
  set c0 : ℝ := -2 * a * x ^ 2 + 2 * u * x with hc0
  have hPt : ∀ y : ℝ, wignerCorr φ x y * Complex.exp (((p * y / ħ : ℝ) : ℂ) * Complex.I) =
      ((‖lam‖ ^ 2 * Real.exp c0 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (T : ℂ) * y) * Complex.exp (-((a / 2 : ℝ) : ℂ) * (y : ℂ) ^ 2)) := by
    intro y
    simp only [wignerCorr, hφ, map_mul, ← Complex.exp_conj, map_add, map_neg, map_pow,
      Complex.conj_ofReal, ecα, ecw]
    have e1 : ∀ (A B a1 b1 c1 : ℂ), A * Complex.exp a1 * (B * Complex.exp b1) * Complex.exp c1 =
        A * B * Complex.exp (a1 + b1 + c1) := by
      intro A B a1 b1 c1; rw [Complex.exp_add, Complex.exp_add]; ring
    rw [e1, Complex.conj_mul', ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_exp,
      mul_assoc, ← Complex.exp_add, Complex.ofReal_pow]
    congr 2
    rw [eα, ew, hT, hc0]
    push_cast
    ring
  have hbpos : 0 < ((a / 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; linarith
  rw [wigner, integral_congr_ae (Filter.Eventually.of_forall hPt), integral_const_mul,
    fourierIntegral_gaussian hbpos (T : ℂ)]
  have hSqrt : ((Real.pi : ℂ) / ((a / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) / ((a / 2 : ℝ) : ℂ) = ((2 * Real.pi / a : ℝ) : ℂ) by
        push_cast; field_simp,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  have hExp : Complex.exp (-(T : ℂ) ^ 2 / (4 * ((a / 2 : ℝ) : ℂ))) =
      ((Real.exp (-(T ^ 2 / (2 * a))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp
    ring
  rw [hSqrt, hExp]
  have hReal : (2 * Real.pi * ħ)⁻¹ * (‖lam‖ ^ 2 * Real.exp c0 *
      (Real.sqrt (2 * Real.pi / a) * Real.exp (-(T ^ 2 / (2 * a))))) =
      ‖lam‖ ^ 2 / (2 * Real.pi * ħ) * Real.sqrt (2 * Real.pi / a) *
        Real.exp (-2 * a * x ^ 2 + 2 * u * x - (p / ħ + 2 * b * x - v) ^ 2 / (2 * a)) := by
    rw [show -2 * a * x ^ 2 + 2 * u * x - (p / ħ + 2 * b * x - v) ^ 2 / (2 * a) =
      c0 + -(T ^ 2 / (2 * a)) by rw [hc0, hT]; ring, Real.exp_add c0]
    ring
  rw [← hReal]
  push_cast
  ring

/-! ### The Schrödinger operator on Gaussians, general `ħ`, `m` -/

private lemma gaussF_hasDerivAt (c α w : ℂ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y))
      ((w - 2 * α * y) * (c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y))) y := by
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (y : ℂ)) y := by
    simpa using (hasDerivAt_pow 2 (y : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := (hasDerivAt_id (y : ℂ)).comp_ofReal
  have hin := (h1.const_mul (-α)).add (h2.const_mul w)
  exact (hin.cexp.const_mul c).congr_deriv (by simp only [Pi.add_apply]; ring)

private lemma gaussF_deriv2 (c α w : ℂ) (z : ℝ) :
    deriv (deriv (fun y : ℝ => c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y))) z =
      ((w - 2 * α * z) ^ 2 - 2 * α) * (c * Complex.exp (-α * (z : ℂ) ^ 2 + w * z)) := by
  have hD : deriv (fun y : ℝ => c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y)) =
      fun y : ℝ => (w - 2 * α * y) * (c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y)) :=
    funext fun y => (gaussF_hasDerivAt c α w y).deriv
  rw [hD]
  have hl : HasDerivAt (fun y : ℝ => w - 2 * α * (y : ℂ)) (-(2 * α)) z := by
    simpa using (((hasDerivAt_id (z : ℂ)).comp_ofReal).const_mul (2 * α)).const_sub w
  exact ((hl.mul (gaussF_hasDerivAt c α w z)).deriv).trans (by ring)

private lemma momOpS_sq_apply' (ħ : ℝ) (φ : 𝓢(ℝ, ℂ)) (z : ℝ) :
    (momOpS ħ ^ 2) φ z = -(ħ : ℂ) ^ 2 * deriv (deriv (φ : ℝ → ℂ)) z := by
  rw [pow_two]
  change momOpS ħ (momOpS ħ φ) z = _
  have hfun : (momOpS ħ φ : ℝ → ℂ) = fun y => -(Complex.I * (ħ : ℂ)) * deriv (φ : ℝ → ℂ) y :=
    funext fun y => momOpS_apply ħ φ y
  rw [momOpS_apply, hfun, deriv_const_mul_field']
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma ham_quad_apply (ħ m k : ℝ) (φ : 𝓢(ℝ, ℂ)) (z : ℝ) :
    schrodingerHam ħ m (C k * X ^ 2) φ z =
      ((2 * m : ℝ) : ℂ)⁻¹ * (momOpS ħ ^ 2) φ z + (k : ℂ) * ((z : ℂ) ^ 2 * φ z) := by
  have hV : Polynomial.aeval posOpS ((C k * X ^ 2).map (algebraMap ℝ ℂ)) =
      (k : ℂ) • posOpS ^ 2 := by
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

/-- **The Schrödinger operator on Gaussians.** For `ψ = c e^{-αx² + wx}` and the potential `k x²`,
`Ĥψ = (ħ²(2α - (w - 2αx)²)/(2m) + k x²) ψ`. -/
theorem schrodingerHam_quad_gauss (ħ m k : ℝ) (φ : 𝓢(ℝ, ℂ)) (c α w : ℂ)
    (hφ : ∀ y : ℝ, φ y = c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y)) (z : ℝ) :
    schrodingerHam ħ m (C k * X ^ 2) φ z =
      (((2 * m : ℝ) : ℂ)⁻¹ * (ħ : ℂ) ^ 2 * (2 * α - (w - 2 * α * z) ^ 2) + (k : ℂ) * (z : ℂ) ^ 2) *
        φ z := by
  have hfun : (φ : ℝ → ℂ) = fun y : ℝ => c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y) := funext hφ
  rw [ham_quad_apply, momOpS_sq_apply', hfun, gaussF_deriv2]
  ring

/-! ### Coherent states of the oscillator `p²/2m + mω²x²/2` -/

/-- Classical position `x_c(t) = x₀ cos ωt + p₀/(mω) sin ωt`. -/
noncomputable def classicalX (m ω x₀ p₀ t : ℝ) : ℝ :=
  x₀ * Real.cos (ω * t) + p₀ / (m * ω) * Real.sin (ω * t)

/-- Classical momentum `p_c(t) = p₀ cos ωt - mωx₀ sin ωt`. -/
noncomputable def classicalP (m ω x₀ p₀ t : ℝ) : ℝ :=
  p₀ * Real.cos (ω * t) - m * ω * x₀ * Real.sin (ω * t)

/-- The oscillator coherent state
`ψ_t(x) = (mω/πħ)^{1/4} exp(-(mω/2ħ)(x - x_c)² + i p_c (x - x_c/2)/ħ - iωt/2)`. -/
noncomputable def coherentStateWave (ħ m ω x₀ p₀ t x : ℝ) : ℂ :=
  (((m * ω / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    Complex.exp (-((m * ω / (2 * ħ) * (x - classicalX m ω x₀ p₀ t) ^ 2 : ℝ) : ℂ) +
      Complex.I * ((classicalP m ω x₀ p₀ t * (x - classicalX m ω x₀ p₀ t / 2) / ħ -
        ω * t / 2 : ℝ) : ℂ))

section Coherent

variable (ħ m ω x₀ p₀ : ℝ)

private lemma classicalX_hasDerivAt (hm : m ≠ 0) (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (classicalX m ω x₀ p₀) (classicalP m ω x₀ p₀ t / m) t := by
  have hc := ((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul x₀
  have hs := ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul
    (p₀ / (m * ω))
  refine (hc.add hs).congr_deriv ?_
  simp only [classicalP]
  field_simp
  ring

private lemma classicalP_hasDerivAt (hm : m ≠ 0) (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (classicalP m ω x₀ p₀) (-(m * ω ^ 2) * classicalX m ω x₀ p₀ t) t := by
  have hc := ((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul p₀
  have hs := ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul
    (m * ω * x₀)
  refine (hc.sub hs).congr_deriv ?_
  simp only [classicalX]
  field_simp
  ring

/-- `w(t) = 2κ x_c + i p_c/ħ`. -/
private noncomputable def csW (t : ℝ) : ℂ :=
  ((m * ω / ħ * classicalX m ω x₀ p₀ t : ℝ) : ℂ) +
    Complex.I * ((classicalP m ω x₀ p₀ t / ħ : ℝ) : ℂ)

private noncomputable def csW' (t : ℝ) : ℂ :=
  ((m * ω / ħ * (classicalP m ω x₀ p₀ t / m) : ℝ) : ℂ) +
    Complex.I * ((-(m * ω ^ 2) * classicalX m ω x₀ p₀ t / ħ : ℝ) : ℂ)

private noncomputable def csW'' (t : ℝ) : ℂ :=
  ((m * ω / ħ * (-(m * ω ^ 2) * classicalX m ω x₀ p₀ t / m) : ℝ) : ℂ) +
    Complex.I * ((-(m * ω ^ 2) * (classicalP m ω x₀ p₀ t / m) / ħ : ℝ) : ℂ)

/-- Exponent of the prefactor, `-κx_c² - i(p_c x_c/(2ħ) + ωt/2)`. -/
private noncomputable def csL (t : ℝ) : ℂ :=
  -((m * ω / (2 * ħ) * classicalX m ω x₀ p₀ t ^ 2 : ℝ) : ℂ) -
    Complex.I * ((classicalP m ω x₀ p₀ t * classicalX m ω x₀ p₀ t / (2 * ħ) + ω * t / 2 : ℝ) : ℂ)

private noncomputable def csL' (t : ℝ) : ℂ :=
  -((m * ω / (2 * ħ) * (2 * classicalX m ω x₀ p₀ t * (classicalP m ω x₀ p₀ t / m)) : ℝ) : ℂ) -
    Complex.I * (((-(m * ω ^ 2) * classicalX m ω x₀ p₀ t * classicalX m ω x₀ p₀ t +
      classicalP m ω x₀ p₀ t * (classicalP m ω x₀ p₀ t / m)) / (2 * ħ) + ω / 2 : ℝ) : ℂ)

private noncomputable def csLam (t : ℝ) : ℂ :=
  (((m * ω / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (csL ħ m ω x₀ p₀ t)

private noncomputable def csKappa : ℂ := ((m * ω / (2 * ħ) : ℝ) : ℂ)

private lemma coherentStateWave_eq (t x : ℝ) :
    coherentStateWave ħ m ω x₀ p₀ t x = csLam ħ m ω x₀ p₀ t *
      Complex.exp (-csKappa ħ m ω * (x : ℂ) ^ 2 + csW ħ m ω x₀ p₀ t * x) := by
  rw [coherentStateWave, csLam, mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [csL, csKappa, csW]
  push_cast
  ring

variable {ħ m ω}

private lemma csW_hasDerivAt (hm : m ≠ 0) (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (csW ħ m ω x₀ p₀) (csW' ħ m ω x₀ p₀ t) t := by
  have h1 := (((classicalX_hasDerivAt m ω x₀ p₀ hm hω t).const_mul (m * ω / ħ))).ofReal_comp
  have h2 := (((classicalP_hasDerivAt m ω x₀ p₀ hm hω t).div_const ħ).ofReal_comp).const_mul
    Complex.I
  exact (h1.add h2).congr_deriv (by simp only [csW'])

private lemma csW'_hasDerivAt (hm : m ≠ 0) (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (csW' ħ m ω x₀ p₀) (csW'' ħ m ω x₀ p₀ t) t := by
  have h1 := ((((classicalP_hasDerivAt m ω x₀ p₀ hm hω t).div_const m).const_mul
    (m * ω / ħ))).ofReal_comp
  have h2 := ((((classicalX_hasDerivAt m ω x₀ p₀ hm hω t).const_mul (-(m * ω ^ 2))).div_const
    ħ).ofReal_comp).const_mul Complex.I
  exact (h1.add h2).congr_deriv (by simp only [csW''])

private lemma csW''_continuous (hm : m ≠ 0) (hω : ω ≠ 0) : Continuous (csW'' ħ m ω x₀ p₀) := by
  have hX : Continuous (classicalX m ω x₀ p₀) :=
    continuous_iff_continuousAt.mpr fun t => (classicalX_hasDerivAt m ω x₀ p₀ hm hω t).continuousAt
  have hP : Continuous (classicalP m ω x₀ p₀) :=
    continuous_iff_continuousAt.mpr fun t => (classicalP_hasDerivAt m ω x₀ p₀ hm hω t).continuousAt
  unfold csW''
  fun_prop

private lemma csL_hasDerivAt (hm : m ≠ 0) (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (csL ħ m ω x₀ p₀) (csL' ħ m ω x₀ p₀ t) t := by
  have hX := classicalX_hasDerivAt m ω x₀ p₀ hm hω t
  have hP := classicalP_hasDerivAt m ω x₀ p₀ hm hω t
  have d1 := ((hX.pow 2).const_mul (m * ω / (2 * ħ))).ofReal_comp.neg
  have d2 := ((((hP.mul hX).div_const (2 * ħ)).add ((hasDerivAt_id t).const_mul ω |>.div_const 2))
    |>.ofReal_comp).const_mul Complex.I
  refine (d1.sub d2).congr_deriv ?_
  simp only [csL']
  push_cast
  ring

private lemma csLam_hasDerivAt (hm : m ≠ 0) (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (csLam ħ m ω x₀ p₀) (csLam ħ m ω x₀ p₀ t * csL' ħ m ω x₀ p₀ t) t :=
  (((csL_hasDerivAt x₀ p₀ hm hω t).cexp).const_mul _).congr_deriv (by simp only [csLam]; ring)

private lemma csKappa_re (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) : 0 < (csKappa ħ m ω).re := by
  rw [csKappa, Complex.ofReal_re]; positivity

/-- **The coherent state is a path of Schwartz functions.** -/
theorem exists_coherentState_path (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    ∃ ψ : ℝ → 𝓢(ℝ, ℂ), ∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x := by
  choose ψ hψ using fun t : ℝ =>
    exists_schwartz_poly_gaussian (C (csLam ħ m ω x₀ p₀ t)) (csKappa ħ m ω)
      (csW ħ m ω x₀ p₀ t) (csKappa_re hħ hm hω)
  refine ⟨ψ, fun t x => ?_⟩
  rw [hψ, coherentStateWave_eq, eval_C]

/-- **The coherent state solves the Schrödinger equation.** For `ħ, m, ω > 0` and
`V = mω²x²/2`, the coherent state is differentiable in the Schwartz topology at every `t`, and its
derivative `ψ'` satisfies `iħ ψ' = Ĥ ψ_t`. -/
theorem coherentState_solves_schrodinger (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x) (t : ℝ) :
    ∃ ψ' : 𝓢(ℝ, ℂ), Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
      (Complex.I * ħ) • ψ' = schrodingerHam ħ m (C (m * ω ^ 2 / 2) * X ^ 2) (ψ t) := by
  have hm0 : m ≠ 0 := hm.ne'
  have hω0 : ω ≠ 0 := hω.ne'
  have hħ0 : ħ ≠ 0 := hħ.ne'
  obtain ⟨ψ', hψ'⟩ := exists_schwartz_poly_gaussian
    (C (csLam ħ m ω x₀ p₀ t * csL' ħ m ω x₀ p₀ t) + C (csLam ħ m ω x₀ p₀ t * csW' ħ m ω x₀ p₀ t) * X)
    (csKappa ħ m ω) (csW ħ m ω x₀ p₀ t) (csKappa_re hħ hm hω)
  have hform : ∀ s (x : ℝ), ψ s x = csLam ħ m ω x₀ p₀ s *
      Complex.exp (-csKappa ħ m ω * (x : ℂ) ^ 2 + csW ħ m ω x₀ p₀ s * x) := fun s x => by
    rw [hψ, coherentStateWave_eq]
  refine ⟨ψ', ?_, ?_⟩
  · refine gaussian_path_hasDeriv (fun _ => csKappa ħ m ω) (fun _ => 0) (fun _ => 0)
      (csW ħ m ω x₀ p₀) (csW' ħ m ω x₀ p₀) (csW'' ħ m ω x₀ p₀) (csLam ħ m ω x₀ p₀)
      (fun s => hasDerivAt_const s _) (fun s => hasDerivAt_const s _) continuous_const
      (fun s => csW_hasDerivAt x₀ p₀ hm0 hω0 s) (fun s => csW'_hasDerivAt x₀ p₀ hm0 hω0 s)
      (csW''_continuous x₀ p₀ hm0 hω0) (fun _ => csKappa_re hħ hm hω) t _
      (csLam_hasDerivAt x₀ p₀ hm0 hω0 t) ψ hform ψ' (fun x => ?_)
    rw [hψ']
    simp only [eval_add, eval_mul, eval_C, eval_X]
    ring
  · ext z
    rw [smul_apply, smul_eq_mul,
      schrodingerHam_quad_gauss ħ m (m * ω ^ 2 / 2) (ψ t) _ _ _ (hform t) z, hψ', hform]
    simp only [eval_add, eval_mul, eval_C, eval_X, csL', csW', csW, csKappa]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

private lemma norm_csLam_sq (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (t : ℝ) :
    ‖csLam ħ m ω x₀ p₀ t‖ ^ 2 = Real.sqrt (m * ω / (Real.pi * ħ)) *
      Real.exp (-2 * (m * ω / (2 * ħ)) * classicalX m ω x₀ p₀ t ^ 2) := by
  have hr : 0 < m * ω / (Real.pi * ħ) := by positivity
  rw [csLam, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hr.le _), mul_pow, ← Real.exp_natCast_mul]
  congr 1
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, Real.sqrt_eq_rpow]; norm_num
  · congr 1
    simp only [csL, Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]
    push_cast
    ring

/-- **Wigner function of the coherent state.**
`W_t(x,p) = (πħ)⁻¹ exp(-(mω/ħ)(x - x_c(t))² - (p - p_c(t))²/(mωħ))`, a Gaussian centred on the
classical trajectory. -/
theorem wigner_coherentState (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x) (t x p : ℝ) :
    wigner ħ (ψ t) x p =
      ((Real.exp (-(m * ω / ħ) * (x - classicalX m ω x₀ p₀ t) ^ 2 -
        (p - classicalP m ω x₀ p₀ t) ^ 2 / (m * ω * ħ)) / (Real.pi * ħ) : ℝ) : ℂ) := by
  have hform : ∀ y : ℝ, ψ t y = csLam ħ m ω x₀ p₀ t *
      Complex.exp (-csKappa ħ m ω * (y : ℂ) ^ 2 + csW ħ m ω x₀ p₀ t * y) := fun y => by
    rw [hψ, coherentStateWave_eq]
  rw [wigner_gaussian_state ħ _ _ _ (csKappa_re hħ hm hω) (ψ t) hform x p,
    norm_csLam_sq x₀ p₀ hħ hm hω t]
  congr 1
  have hre : (csKappa ħ m ω).re = m * ω / (2 * ħ) := by rw [csKappa, Complex.ofReal_re]
  have him : (csKappa ħ m ω).im = 0 := by rw [csKappa, Complex.ofReal_im]
  have hwre : (csW ħ m ω x₀ p₀ t).re = m * ω / ħ * classicalX m ω x₀ p₀ t := by simp [csW]
  have hwim : (csW ħ m ω x₀ p₀ t).im = classicalP m ω x₀ p₀ t / ħ := by simp [csW]
  rw [hre, him, hwre, hwim]
  set X0 := classicalX m ω x₀ p₀ t
  set P0 := classicalP m ω x₀ p₀ t
  have hr : 0 < m * ω / (Real.pi * ħ) := by positivity
  have hsq : Real.sqrt (m * ω / (Real.pi * ħ)) * Real.sqrt (2 * Real.pi / (m * ω / (2 * ħ))) = 2 := by
    rw [← Real.sqrt_mul hr.le, show m * ω / (Real.pi * ħ) * (2 * Real.pi / (m * ω / (2 * ħ))) =
      2 ^ 2 by field_simp, Real.sqrt_sq (by norm_num)]
  have hE : Real.exp (-2 * (m * ω / (2 * ħ)) * X0 ^ 2) * Real.exp (-2 * (m * ω / (2 * ħ)) * x ^ 2 +
      2 * (m * ω / ħ * X0) * x - (p / ħ + 2 * 0 * x - P0 / ħ) ^ 2 / (2 * (m * ω / (2 * ħ)))) =
      Real.exp (-(m * ω / ħ) * (x - X0) ^ 2 - (p - P0) ^ 2 / (m * ω * ħ)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc Real.sqrt (m * ω / (Real.pi * ħ)) * Real.exp (-2 * (m * ω / (2 * ħ)) * X0 ^ 2) /
        (2 * Real.pi * ħ) * Real.sqrt (2 * Real.pi / (m * ω / (2 * ħ))) *
        Real.exp (-2 * (m * ω / (2 * ħ)) * x ^ 2 + 2 * (m * ω / ħ * X0) * x -
          (p / ħ + 2 * 0 * x - P0 / ħ) ^ 2 / (2 * (m * ω / (2 * ħ)))) =
      (Real.sqrt (m * ω / (Real.pi * ħ)) * Real.sqrt (2 * Real.pi / (m * ω / (2 * ħ)))) /
        (2 * Real.pi * ħ) * (Real.exp (-2 * (m * ω / (2 * ħ)) * X0 ^ 2) *
          Real.exp (-2 * (m * ω / (2 * ħ)) * x ^ 2 + 2 * (m * ω / ħ * X0) * x -
            (p / ħ + 2 * 0 * x - P0 / ħ) ^ 2 / (2 * (m * ω / (2 * ħ))))) := by ring
    _ = _ := by
      rw [hsq, hE]
      field_simp

/-- **Classical transport of the coherent-state Wigner function.** The Wigner function at time `t`
is the initial one composed with the inverse classical flow:
`W_t(x,p) = W_0(x cos ωt - p sin ωt/(mω), p cos ωt + mωx sin ωt)`. -/
theorem wigner_coherentState_flow (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x) (t x p : ℝ) :
    wigner ħ (ψ t) x p = wigner ħ (ψ 0)
      (x * Real.cos (ω * t) - p * Real.sin (ω * t) / (m * ω))
      (p * Real.cos (ω * t) + m * ω * x * Real.sin (ω * t)) := by
  rw [wigner_coherentState x₀ p₀ hħ hm hω ψ hψ, wigner_coherentState x₀ p₀ hħ hm hω ψ hψ]
  have hm0 : m ≠ 0 := hm.ne'
  have hω0 : ω ≠ 0 := hω.ne'
  have hħ0 : ħ ≠ 0 := hħ.ne'
  have hcs := Real.sin_sq_add_cos_sq (ω * t)
  have key : -(m * ω / ħ) * (x - classicalX m ω x₀ p₀ t) ^ 2 -
      (p - classicalP m ω x₀ p₀ t) ^ 2 / (m * ω * ħ) =
      -(m * ω / ħ) * (x * Real.cos (ω * t) - p * Real.sin (ω * t) / (m * ω) -
        classicalX m ω x₀ p₀ 0) ^ 2 -
      (p * Real.cos (ω * t) + m * ω * x * Real.sin (ω * t) - classicalP m ω x₀ p₀ 0) ^ 2 /
        (m * ω * ħ) := by
    simp only [classicalX, classicalP, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero,
      sub_zero]
    set c := Real.cos (ω * t)
    set s := Real.sin (ω * t)
    field_simp
    linear_combination (m ^ 2 * ω ^ 2 * x ^ 2 - m ^ 2 * ω ^ 2 * x₀ ^ 2 - p₀ ^ 2 + p ^ 2) * hcs
  rw [key]

/-- **Moyal evolution of the coherent state is the classical Liouville flow.** On the coherent-state
path the Moyal evolution theorem (`V = mω²x²/2`) gives `∂ₜW = -(p/m) ∂ₓW + mω²x ∂ₚW`. -/
theorem coherentState_moyal (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x) (t x p : ℝ) :
    HasDerivAt (fun s => wigner ħ (ψ s) x p)
      (-((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ (ψ t) x' p) x +
        ((m * ω ^ 2 * x : ℝ) : ℂ) * deriv (fun p' => wigner ħ (ψ t) x p') p) t := by
  obtain ⟨ψ', hD, hS⟩ := coherentState_solves_schrodinger x₀ p₀ hħ hm hω ψ hψ t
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

end Coherent

end Coelestis.QuantumDynamics
