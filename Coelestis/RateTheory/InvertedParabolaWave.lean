import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Coelestis.RateTheory.WignerBell

/-!
# RT-12 · The inverted-parabola transmission law from scattering, and Bell's factor

Derives the transmission probability of the ideal inverted parabolic barrier from the
Schrödinger equation, and with it Bell's tunnelling factor and Wigner's correction without the
`hTransmission` hypothesis of `Coelestis.RateTheory.WignerBell`.

Setting. The full inverted parabola `V(x) = -m ω² x²/2` on the whole line, `m, ħ, ω > 0`, energy
`E ∈ ℝ` measured from the barrier top. In `ξ = x/ℓ`, `ℓ = √(ħ/(2mω))`, the equation
`-(ħ²/2m) ψ'' + V ψ = E ψ` becomes `ψ'' + (ξ²/4 + ε) ψ = 0` with `ε = E/(ħω)`
(`invertedParabolaWave_schrodinger`).

Definition of the transmission probability (`IsIHOScattering`, `ihoTransmission`). With the
phase `θ(ξ) = ξ²/4 + ε log|ξ|`, a scattering solution with amplitudes `τ, ρ` is a solution
with `√|ξ| ψ(ξ) - (e^{-iθ} + ρ e^{iθ}) → 0` as `ξ → -∞` (unit incident wave moving right,
reflected wave moving left) and `√|ξ| ψ(ξ) - τ e^{iθ} → 0` as `ξ → +∞` (transmitted wave). The
waves `|ξ|^{-1/2} e^{±iθ}` carry equal asymptotic current, so `T = |τ|²` is the ratio of
transmitted to incident current. The scattering solution exists and is unique
(`isIHOScattering_existsUnique`), and `T(ε) = 1/(1 + e^{-2πε})` (`ihoTransmission_eq`).
The physical `invertedParabolaTransmission ħ ω E` is `ihoTransmission (E/(ħω))`.

Results: `thermalTunnellingCorrection_invertedParabola` (Bell's `x/sin x` above crossover) and
`thermalTunnellingCorrection_invertedParabola_sub_wigner_bounds` (Wigner's term with the
quartic remainder), both for the derived transmission.

Proof sketch.
1. Exact solution: with `κ = (1-i)/√2` (`κ² = -i`) and `β = -1/2 - iε`,
   `ψ(ξ) = e^{iξ²/4} ∫_0^∞ t^β e^{-κξt - t²/2} dt` (parabolic-cylinder function, DLMF 12.5.1);
   differentiation under the integral and an integration by parts give the equation.
2. `ξ → +∞`: rescaling `t = s/ξ` and dominated convergence give
   `√ξ ψ(ξ) - C e^{iθ(ξ)} → 0`, `C = ∫_0^∞ s^β e^{-κs} ds`.
3. `ξ → -∞`: `ψ(-ξ)` and `ψ̄(ξ)` solve the same equation; uniqueness for the initial-value
   problem gives `ψ(-ξ) = A ψ(ξ) + B ψ̄(ξ)` with `A, B` from `a = ψ(0)`, `b = ψ'(0)`.
4. `a, b` are Mellin integrals `2^{p} Γ(p)/2`; Euler's reflection formula gives
   `b = c ((cosh u - sinh u) - (cosh u + sinh u) i) a`, `u = πε/2`, `c ∈ ℝ \ {0}`, hence
   `|B|² = 1 + e^{-2πε}`. The constant current `Im(ψ̄ψ')` tends to `|C|²/2`, so `C ≠ 0`.
5. Asymptotic independence of `e^{±iθ}` (intermediate value theorem) fixes `τ = C/(B C̄)`
   for every scattering solution, so `T = 1/|B|²`.

Not covered: truncated or anharmonic barriers and Wigner's `ħ²` correction for a general smooth
barrier. Catalogue id: RT-12.
-/

namespace Coelestis.RateTheory

open MeasureTheory Set Filter Topology Complex

/-- The rotation `κ = e^{-iπ/4} = (1 - i)/√2`; it satisfies `κ² = -i`. -/
noncomputable def ihoRotation : ℂ := ((Real.sqrt 2)⁻¹ : ℝ) * (1 - I)

/-- The power `β = -1/2 - i ε` in the Laplace integral, for dimensionless energy `ε`. -/
noncomputable def ihoExponent (ε : ℝ) : ℂ := -(1 / 2 : ℂ) - ε * I

/-- The Laplace-type integral `∫_0^∞ t^β e^{-κ ξ t - t²/2} dt`. -/
noncomputable def ihoLaplace (β : ℂ) (ξ : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ β * cexp (-(ihoRotation * ξ * t) - (t : ℂ) ^ 2 / 2)

/-- The dimensionless inverted-parabola wave function `e^{i ξ²/4} ∫_0^∞ t^β e^{-κ ξ t - t²/2} dt`,
a solution of `ψ'' + (ξ²/4 + ε) ψ = 0`. -/
noncomputable def ihoWave (ε ξ : ℝ) : ℂ :=
  cexp (I * (ξ : ℂ) ^ 2 / 4) * ihoLaplace (ihoExponent ε) ξ

/-- The inverted-parabola wave function in physical units: `ψ(x) = ihoWave (E/(ħω)) (x/ℓ)` with
`ℓ = √(ħ / (2 m ω))`. -/
noncomputable def invertedParabolaWave (m hbar ω E x : ℝ) : ℂ :=
  ihoWave (E / (hbar * ω)) (x / Real.sqrt (hbar / (2 * m * ω)))

/-- The derivative of the dimensionless wave function. -/
noncomputable def ihoWaveDeriv (ε ξ : ℝ) : ℂ :=
  cexp (I * (ξ : ℂ) ^ 2 / 4) * (I * ξ / 2 * ihoLaplace (ihoExponent ε) ξ -
    ihoRotation * ihoLaplace (ihoExponent ε + 1) ξ)

/-- The phase `θ(ξ) = ξ²/4 + ε log|ξ|` of the asymptotic waves `|ξ|^{-1/2} e^{±iθ(ξ)}` of the
dimensionless inverted parabola (energy `ε`). -/
noncomputable def ihoPhase (ε ξ : ℝ) : ℝ := ξ ^ 2 / 4 + ε * Real.log |ξ|

/-- The coefficient `∫_0^∞ s^β e^{-κ s} ds`, `β = -1/2 - iε`, of the transmitted wave of `ihoWave`. -/
noncomputable def ihoTransmittedCoeff (ε : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ ihoExponent ε * cexp (-(ihoRotation * s))

/-- **The scattering problem.** `ψ` is a scattering solution of the dimensionless inverted
parabola `ψ'' + (ξ²/4 + ε) ψ = 0` with transmitted amplitude `τ` and reflected amplitude `ρ`:
it is twice differentiable and solves the equation; as `ξ → -∞`,
`√|ξ| ψ(ξ) - (e^{-iθ(ξ)} + ρ e^{iθ(ξ)}) → 0` (unit incident wave moving right and reflected
wave moving left); as `ξ → +∞`, `√|ξ| ψ(ξ) - τ e^{iθ(ξ)} → 0` (transmitted wave moving right),
with `θ(ξ) = ξ²/4 + ε log|ξ|`. The three waves `|ξ|^{-1/2} e^{±iθ}` carry the same
asymptotic probability current, so `|τ|²` is the ratio of transmitted to incident current. -/
def IsIHOScattering (ε : ℝ) (ψ : ℝ → ℂ) (τ ρ : ℂ) : Prop :=
  (∃ ψ' : ℝ → ℂ, ∀ ξ : ℝ, HasDerivAt ψ (ψ' ξ) ξ ∧
      HasDerivAt ψ' (-((ξ : ℂ) ^ 2 / 4 + ε) * ψ ξ) ξ) ∧
    Tendsto (fun ξ : ℝ => ((Real.sqrt |ξ| : ℝ) : ℂ) * ψ ξ -
      (cexp (-(I * (ihoPhase ε ξ : ℂ))) + ρ * cexp (I * (ihoPhase ε ξ : ℂ)))) atBot (𝓝 0) ∧
    Tendsto (fun ξ : ℝ => ((Real.sqrt |ξ| : ℝ) : ℂ) * ψ ξ -
      τ * cexp (I * (ihoPhase ε ξ : ℂ))) atTop (𝓝 0)

/-- The transmission probability `|τ|²` of the dimensionless inverted parabola at energy `ε`,
where `τ` is the transmitted amplitude of a scattering solution (`IsIHOScattering`). The
amplitude exists and is unique (`isIHOScattering_existsUnique`), so the choice is immaterial. -/
noncomputable def ihoTransmission (ε : ℝ) : ℝ :=
  ‖Classical.epsilon (fun τ : ℂ => ∃ ψ : ℝ → ℂ, ∃ ρ : ℂ, IsIHOScattering ε ψ τ ρ)‖ ^ 2

/-- The transmission probability of the inverted parabolic barrier
`V(x) = -m ω² x² / 2` at energy `E` (measured from the barrier top). In the variable
`ξ = x/ℓ`, `ℓ = √(ħ/(2mω))`, the Schrödinger equation `-(ħ²/2m) ψ'' + V ψ = E ψ` is
`ψ'' + (ξ²/4 + ε) ψ = 0` with `ε = E/(ħω)` (the chain rule of
`invertedParabolaWave_schrodinger`); the transmission probability is a ratio of currents and
does not depend on `m` or on the unit of length. -/
noncomputable def invertedParabolaTransmission (hbar ω E : ℝ) : ℝ :=
  ihoTransmission (E / (hbar * ω))

/-! ### Euler's modulus identity -/

/-- `|Γ(1/2 + i y)|² = π / cosh(π y)`, from Euler's reflection formula. -/
theorem norm_Gamma_half_add_mul_I_sq (y : ℝ) :
    ‖Complex.Gamma (1 / 2 + y * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * y) := by
  have hconj : (1 : ℂ) - (1 / 2 + y * I) = (starRingEnd ℂ) (1 / 2 + y * I) := by
    apply Complex.ext <;> norm_num
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + y * I)
  rw [hconj, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hrefl
  have hsin : Complex.sin (Real.pi * (1 / 2 + y * I)) = (Real.cosh (Real.pi * y) : ℂ) := by
    rw [show (Real.pi : ℂ) * (1 / 2 + y * I) = Real.pi / 2 + ((Real.pi * y : ℝ) : ℂ) * I by
      push_cast; ring, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      Complex.cos_mul_I, Complex.ofReal_cosh]
    ring
  rw [hsin] at hrefl
  exact_mod_cast hrefl

/-! ### The Laplace integral -/

private lemma ihoRotation_re : ihoRotation.re = (Real.sqrt 2)⁻¹ := by
  rw [ihoRotation]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.one_re, Complex.I_re, Complex.sub_im, Complex.one_im, Complex.I_im]
  ring

private lemma ihoRotation_sq : ihoRotation ^ 2 = -I := by
  have h2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2c : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, h2]; norm_num
  rw [ihoRotation, mul_pow, h2c]
  linear_combination (1 / 2 : ℂ) * Complex.I_sq

private lemma ihoRotation_re_le_one : |ihoRotation.re| ≤ 1 := by
  rw [ihoRotation_re, abs_of_pos (by positivity)]
  rw [inv_le_one₀ (by positivity)]
  exact Real.one_lt_sqrt_two.le

/-- The real part of the exponent. -/
private lemma phase_re (ξ t : ℝ) :
    (-(ihoRotation * ξ * t) - (t : ℂ) ^ 2 / 2).re = -(ihoRotation.re * ξ * t) - t ^ 2 / 2 := by
  simp [Complex.mul_re, pow_two]

/-- Gaussian-times-linear exponent bounded by a decaying exponential. -/
private lemma phase_re_le {ξ R t : ℝ} (hξ : |ξ| ≤ R) (ht : 0 ≤ t) :
    -(ihoRotation.re * ξ * t) - t ^ 2 / 2 ≤ (R + 1) ^ 2 / 2 - t := by
  have h1 : -(ihoRotation.re * ξ * t) ≤ R * t := by
    have : |ihoRotation.re * ξ| ≤ R := by
      rw [abs_mul]
      calc |ihoRotation.re| * |ξ| ≤ 1 * |ξ| := by
            gcongr; exact ihoRotation_re_le_one
        _ ≤ R := by linarith
    have := neg_abs_le (ihoRotation.re * ξ)
    nlinarith
  nlinarith [sq_nonneg (t - (R + 1))]

/-- The integrand `t^β e^{-κ ξ t - t²/2}`. -/
private noncomputable def ihoIntegrand (β : ℂ) (ξ t : ℝ) : ℂ :=
  (t : ℂ) ^ β * cexp (-(ihoRotation * ξ * t) - (t : ℂ) ^ 2 / 2)

private lemma norm_ihoIntegrand_le {β : ℂ} {ξ R t : ℝ} (hξ : |ξ| ≤ R) (ht : 0 < t) :
    ‖ihoIntegrand β ξ t‖ ≤ Real.exp ((R + 1) ^ 2 / 2) * (Real.exp (-t) * t ^ β.re) := by
  rw [ihoIntegrand, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp,
    phase_re]
  have hexp : Real.exp (-(ihoRotation.re * ξ * t) - t ^ 2 / 2) ≤
      Real.exp ((R + 1) ^ 2 / 2) * Real.exp (-t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [phase_re_le hξ ht.le])
  have hpow : 0 ≤ t ^ β.re := Real.rpow_nonneg ht.le _
  calc t ^ β.re * Real.exp (-(ihoRotation.re * ξ * t) - t ^ 2 / 2)
      ≤ t ^ β.re * (Real.exp ((R + 1) ^ 2 / 2) * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left hexp hpow
    _ = _ := by ring

private lemma continuousOn_ihoIntegrand (β : ℂ) (ξ : ℝ) :
    ContinuousOn (ihoIntegrand β ξ) (Ioi 0) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  unfold ihoIntegrand
  apply ContinuousAt.mul
  · exact (Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
      (Complex.ofReal_mem_slitPlane.2 ht)
  · fun_prop

private lemma integrableOn_ihoIntegrand {β : ℂ} (hβ : -1 < β.re) (ξ : ℝ) :
    IntegrableOn (ihoIntegrand β ξ) (Ioi 0) := by
  have hG : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ β.re) (Ioi 0) := by
    have := Real.GammaIntegral_convergent (s := β.re + 1) (by linarith)
    simpa using this
  refine (hG.const_mul (Real.exp ((|ξ| + 1) ^ 2 / 2))).mono'
    ((continuousOn_ihoIntegrand β ξ).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  exact norm_ihoIntegrand_le le_rfl ht

private lemma cpow_add_one_of_pos {β : ℂ} {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (β + 1) = (t : ℂ) ^ β * t := by
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 ht.ne'), Complex.cpow_one]

/-- Differentiation under the integral: `d/dξ ∫ t^β e^{-κξt - t²/2} = -κ ∫ t^{β+1} e^{…}`. -/
private lemma hasDerivAt_ihoLaplace {β : ℂ} (hβ : -1 < β.re) (ξ₀ : ℝ) :
    HasDerivAt (ihoLaplace β) (-ihoRotation * ihoLaplace (β + 1) ξ₀) ξ₀ := by
  have hβ1 : -1 < (β + 1).re := by simp; linarith
  set R := |ξ₀| + 1
  have hball : ∀ ξ ∈ Metric.ball ξ₀ 1, |ξ| ≤ R := by
    intro ξ hξ
    rw [Metric.mem_ball, Real.dist_eq] at hξ
    have := abs_sub_abs_le_abs_sub ξ ξ₀
    simp only [R]; linarith
  have hG : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (β + 1).re) (Ioi 0) := by
    have := Real.GammaIntegral_convergent (s := (β + 1).re + 1) (by linarith)
    simpa using this
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun ξ t => ihoIntegrand β ξ t)
    (F' := fun ξ t => -ihoRotation * ihoIntegrand (β + 1) ξ t)
    (bound := fun t => ‖ihoRotation‖ * (Real.exp ((R + 1) ^ 2 / 2) *
      (Real.exp (-t) * t ^ (β + 1).re)))
    (x₀ := ξ₀) (Metric.ball_mem_nhds ξ₀ one_pos)
    (Eventually.of_forall fun ξ =>
      (continuousOn_ihoIntegrand β ξ).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_ihoIntegrand hβ ξ₀)
    (((continuousOn_ihoIntegrand (β + 1) ξ₀).aestronglyMeasurable
      measurableSet_Ioi).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ξ hξ => by
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left (norm_ihoIntegrand_le (hball ξ hξ) ht) (norm_nonneg _)))
    ((hG.const_mul _).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ξ _ => by
      have hlin : HasDerivAt (fun w : ℂ => -(ihoRotation * w * t) - (t : ℂ) ^ 2 / 2)
          (-(ihoRotation * t)) (ξ : ℂ) :=
        ((((hasDerivAt_id (ξ : ℂ)).const_mul ihoRotation).mul_const (t : ℂ)).neg.sub_const
          ((t : ℂ) ^ 2 / 2)).congr_deriv (by ring)
      have := (hlin.cexp.comp_ofReal).const_mul ((t : ℂ) ^ β)
      exact this.congr_deriv (by simp only [ihoIntegrand, cpow_add_one_of_pos ht]; ring)))
  have hval : (∫ t in Ioi (0 : ℝ), -ihoRotation * ihoIntegrand (β + 1) ξ₀ t) =
      -ihoRotation * ihoLaplace (β + 1) ξ₀ := by
    rw [integral_const_mul]; rfl
  rw [← hval]
  exact key.2

/-- The three-term recurrence from integrating `d/dt [t^{β+1} e^{-κξt - t²/2}]` over `(0, ∞)`. -/
private lemma ihoLaplace_recurrence {β : ℂ} (hβ : -1 < β.re) (ξ : ℝ) :
    ihoLaplace (β + 1 + 1) ξ = (β + 1) * ihoLaplace β ξ -
      ihoRotation * ξ * ihoLaplace (β + 1) ξ := by
  have hβ1 : -1 < (β + 1).re := by simp; linarith
  have hβ2 : -1 < (β + 1 + 1).re := by simp; linarith
  have hβne : β + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hβne' : β ≠ -1 := by intro h; exact hβne (by rw [h]; ring)
  set f : ℝ → ℂ := fun t => (t : ℂ) ^ (β + 1) *
    cexp (-(ihoRotation * ξ * t) - (t : ℂ) ^ 2 / 2) with hf
  set f' : ℝ → ℂ := fun t => (β + 1) * ihoIntegrand β ξ t -
    ihoRotation * ξ * ihoIntegrand (β + 1) ξ t - ihoIntegrand (β + 1 + 1) ξ t with hf'
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have hpow : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (β + 1)) ((β + 1) * (t : ℂ) ^ β) t := by
      have := (hasDerivAt_ofReal_cpow_const' (ne_of_gt ht) hβne').const_mul (β + 1)
      convert this using 1
      funext y
      field_simp
    have hlin : HasDerivAt (fun w : ℂ => -(ihoRotation * ξ * w) - w ^ 2 / 2)
        (-(ihoRotation * ξ) - t) (t : ℂ) := by
      have h1 := ((hasDerivAt_id (t : ℂ)).const_mul (ihoRotation * ξ)).neg
      have h2 := ((hasDerivAt_id (t : ℂ)).pow 2).div_const 2
      exact (h1.sub h2).congr_deriv (by simp only [id]; norm_num)
    have := hpow.mul hlin.cexp.comp_ofReal
    exact this.congr_deriv (by simp only [hf', ihoIntegrand, cpow_add_one_of_pos ht]; ring)
  have hint : IntegrableOn f' (Ioi 0) := by
    refine (((integrableOn_ihoIntegrand hβ ξ).const_mul _).sub
      ((integrableOn_ihoIntegrand hβ1 ξ).const_mul _)).sub (integrableOn_ihoIntegrand hβ2 ξ)
  have hpos : 0 < (β + 1).re := by simp; linarith
  have hnorm : ∀ t : ℝ, 0 < t →
      ‖f t‖ ≤ Real.exp ((|ξ| + 1) ^ 2 / 2) * (Real.exp (-t) * t ^ (β + 1).re) := by
    intro t ht
    exact norm_ihoIntegrand_le (β := β + 1) (le_refl |ξ|) ht
  have hf0 : f 0 = 0 := by
    simp only [hf, Complex.ofReal_zero]
    rw [Complex.zero_cpow hβne, zero_mul]
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    rw [ContinuousWithinAt, hf0]
    have hlim : Tendsto (fun t : ℝ => Real.exp ((|ξ| + 1) ^ 2 / 2) * t ^ (β + 1).re)
        (𝓝[Ici 0] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => Real.exp ((|ξ| + 1) ^ 2 / 2) * t ^ (β + 1).re) :=
        continuous_const.mul (Real.continuous_rpow_const hpos.le)
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ici 0))
      simp only [Real.zero_rpow hpos.ne', mul_zero] at this
      exact this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    rcases (mem_Ici.1 ht).eq_or_lt with h | h
    · rw [← h, hf0, norm_zero, Real.zero_rpow hpos.ne', mul_zero]
    · calc ‖f t‖ ≤ Real.exp ((|ξ| + 1) ^ 2 / 2) * (Real.exp (-t) * t ^ (β + 1).re) :=
            hnorm t h
        _ ≤ Real.exp ((|ξ| + 1) ^ 2 / 2) * t ^ (β + 1).re := by
            gcongr
            calc Real.exp (-t) * t ^ (β + 1).re ≤ 1 * t ^ (β + 1).re := by
                  gcongr
                  exact Real.exp_le_one_iff.2 (by linarith)
              _ = _ := one_mul _
  have htop : Tendsto f atTop (𝓝 0) := by
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β + 1).re 1 one_pos).const_mul
      (Real.exp ((|ξ| + 1) ^ 2 / 2))
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with t ht
    calc ‖f t‖ ≤ _ := hnorm t ht
      _ = _ := by ring_nf
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop
  rw [hf0, sub_zero] at hFTC
  have hsplit : ∫ t in Ioi (0 : ℝ), f' t = (β + 1) * ihoLaplace β ξ -
      ihoRotation * ξ * ihoLaplace (β + 1) ξ - ihoLaplace (β + 1 + 1) ξ := by
    simp only [hf', ihoLaplace]
    rw [integral_sub, integral_sub, integral_const_mul, integral_const_mul]
    · rfl
    · exact (integrableOn_ihoIntegrand hβ ξ).const_mul _
    · exact (integrableOn_ihoIntegrand hβ1 ξ).const_mul _
    · exact ((integrableOn_ihoIntegrand hβ ξ).const_mul _).sub
        ((integrableOn_ihoIntegrand hβ1 ξ).const_mul _)
    · exact integrableOn_ihoIntegrand hβ2 ξ
  rw [hsplit] at hFTC
  linear_combination -hFTC

private lemma ihoExponent_re (ε : ℝ) : (ihoExponent ε).re = -1 / 2 := by
  simp [ihoExponent]; norm_num

private lemma hasDerivAt_gauge (ξ : ℝ) :
    HasDerivAt (fun y : ℝ => cexp (I * (y : ℂ) ^ 2 / 4))
      (cexp (I * (ξ : ℂ) ^ 2 / 4) * (I * ξ / 2)) ξ := by
  have hlin : HasDerivAt (fun w : ℂ => I * w ^ 2 / 4) (I * ξ / 2) (ξ : ℂ) :=
    ((((hasDerivAt_id (ξ : ℂ)).pow 2).const_mul I).div_const 4).congr_deriv
      (by simp only [id]; norm_num; ring)
  exact hlin.cexp.comp_ofReal

/-- `ihoWaveDeriv` is the derivative of `ihoWave`. -/
theorem ihoWave_hasDerivAt (ε ξ : ℝ) : HasDerivAt (ihoWave ε) (ihoWaveDeriv ε ξ) ξ := by
  have hβ : -1 < (ihoExponent ε).re := by rw [ihoExponent_re]; norm_num
  exact ((hasDerivAt_gauge ξ).mul (hasDerivAt_ihoLaplace hβ ξ)).congr_deriv
    (by rw [ihoWaveDeriv]; ring)

/-- The dimensionless inverted-parabola equation `ψ'' = -(ξ²/4 + ε) ψ`. -/
theorem ihoWaveDeriv_hasDerivAt (ε ξ : ℝ) :
    HasDerivAt (ihoWaveDeriv ε) (-((ξ : ℂ) ^ 2 / 4 + ε) * ihoWave ε ξ) ξ := by
  have hβ : -1 < (ihoExponent ε).re := by rw [ihoExponent_re]; norm_num
  have hβ1 : -1 < (ihoExponent ε + 1).re := by rw [Complex.add_re, ihoExponent_re]; norm_num
  have hL0 := hasDerivAt_ihoLaplace hβ ξ
  have hL1 := hasDerivAt_ihoLaplace hβ1 ξ
  have hlinξ : HasDerivAt (fun y : ℝ => I * (y : ℂ) / 2) (I / 2) ξ :=
    (((hasDerivAt_id (ξ : ℂ)).const_mul I).div_const 2).comp_ofReal.congr_deriv (by ring)
  have := (hasDerivAt_gauge ξ).mul ((hlinξ.mul hL0).sub (hL1.const_mul ihoRotation))
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [ihoLaplace_recurrence hβ ξ, ihoWave]
  have hβdef : ihoExponent ε = -(1 / 2 : ℂ) - ε * I := rfl
  linear_combination (cexp (I * (ξ : ℂ) ^ 2 / 4) *
      ((ihoExponent ε + 1) * ihoLaplace (ihoExponent ε) ξ -
        ihoRotation * ξ * ihoLaplace (ihoExponent ε + 1) ξ)) * ihoRotation_sq +
    (((ξ : ℂ) ^ 2 / 4 + ε) * cexp (I * (ξ : ℂ) ^ 2 / 4) * ihoLaplace (ihoExponent ε) ξ) *
      Complex.I_sq -
    (cexp (I * (ξ : ℂ) ^ 2 / 4) * I * ihoLaplace (ihoExponent ε) ξ) * hβdef

/-- The wave function does not vanish at the barrier top, so it is a nontrivial solution. -/
theorem ihoWave_zero_ne_zero (ε : ℝ) : ihoWave ε 0 ≠ 0 := by
  rw [ihoWave, Complex.ofReal_zero, mul_ne_zero_iff]
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  set β := ihoExponent ε with hβdef
  have hs : 0 < ((β + 1) / 2).re := by
    rw [hβdef]; norm_num [ihoExponent]
  set g : ℝ → ℂ := fun u => cexp (-(((1 / 2 : ℝ) : ℂ) * u)) with hg
  have hmel : ihoLaplace β 0 = mellin (fun t => g (t ^ (2 : ℝ))) (β + 1) := by
    simp only [ihoLaplace, mellin, hg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [smul_eq_mul, add_sub_cancel_right, Complex.ofReal_zero, mul_zero, zero_mul,
      neg_zero, zero_sub]
    rw [Real.rpow_two]
    push_cast
    ring_nf
  have hg' : mellin g ((β + 1) / 2) = (1 / ((1 / 2 : ℝ) : ℂ)) ^ ((β + 1) / 2) *
      Complex.Gamma ((β + 1) / 2) := by
    simp only [mellin, hg, smul_eq_mul]
    exact integral_cpow_mul_exp_neg_mul_Ioi hs (by norm_num)
  rw [hmel, mellin_comp_rpow, show ((2 : ℝ) : ℂ) = (2 : ℂ) from by norm_num, hg']
  refine smul_ne_zero (by norm_num) (mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos hs))
  rw [Ne, Complex.cpow_eq_zero_iff]
  push Not
  intro h; norm_num at h

/-- **Exact inverted-parabola wave function.** For `m, ħ, ω > 0` and every real energy `E`, the
function `invertedParabolaWave m ħ ω E` is twice differentiable on `ℝ` and solves
`-(ħ²/2m) ψ'' - (m ω² x²/2) ψ = E ψ`. -/
theorem invertedParabolaWave_schrodinger {m hbar ω E : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hω : 0 < ω) :
    ∃ ψ' ψ'' : ℝ → ℂ, ∀ x : ℝ,
      HasDerivAt (invertedParabolaWave m hbar ω E) (ψ' x) x ∧ HasDerivAt ψ' (ψ'' x) x ∧
      -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ'' x -
          ((m * ω ^ 2 * x ^ 2 / 2 : ℝ) : ℂ) * invertedParabolaWave m hbar ω E x =
        (E : ℂ) * invertedParabolaWave m hbar ω E x := by
  set ℓ := Real.sqrt (hbar / (2 * m * ω)) with hℓdef
  have hℓ : 0 < ℓ := Real.sqrt_pos.2 (by positivity)
  have hℓsq : ℓ ^ 2 = hbar / (2 * m * ω) := Real.sq_sqrt (by positivity)
  set ε := E / (hbar * ω) with hεdef
  have hscale : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y / ℓ) (1 / ℓ) x := fun x => by
    simpa using (hasDerivAt_id x).div_const ℓ
  refine ⟨fun x => ((1 / ℓ : ℝ) : ℂ) * ihoWaveDeriv ε (x / ℓ),
    fun x => ((1 / ℓ : ℝ) : ℂ) * (((1 / ℓ : ℝ) : ℂ) *
      (-(((x / ℓ : ℝ) : ℂ) ^ 2 / 4 + ε) * ihoWave ε (x / ℓ))), fun x => ⟨?_, ?_, ?_⟩⟩
  · have := (ihoWave_hasDerivAt ε (x / ℓ)).scomp x (hscale x)
    exact this.congr_deriv (by rw [Complex.real_smul])
  · have := ((ihoWaveDeriv_hasDerivAt ε (x / ℓ)).scomp x (hscale x)).const_mul
      ((1 / ℓ : ℝ) : ℂ)
    exact this.congr_deriv (by rw [Complex.real_smul])
  · have hW : invertedParabolaWave m hbar ω E x = ihoWave ε (x / ℓ) := rfl
    rw [hW]
    set W := ihoWave ε (x / ℓ)
    have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hh0 : (hbar : ℂ) ≠ 0 := by exact_mod_cast hhbar.ne'
    have hω0 : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
    have hℓc : (ℓ : ℂ) ^ 2 = hbar / (2 * m * ω) := by exact_mod_cast hℓsq
    have hk : (1 / (ℓ : ℂ)) ^ 2 = 2 * m * ω / hbar := by
      rw [div_pow, hℓc]; field_simp
    have hA : (hbar : ℂ) ^ 2 / (2 * m) * (1 / (ℓ : ℂ)) ^ 2 = hbar * ω := by
      rw [hk]; field_simp
    have hB : (hbar : ℂ) * ω * ε = E := by
      rw [hεdef]; push_cast; field_simp
    have hC : (hbar : ℂ) * ω * (1 / (ℓ : ℂ)) ^ 2 / 4 = m * ω ^ 2 / 2 := by
      rw [hk]; field_simp; ring
    push_cast
    linear_combination (((x : ℂ) * (1 / ℓ)) ^ 2 / 4 + ε) * W * hA +
      (x : ℂ) ^ 2 * W * hC + W * hB
/-! ### Step 1: the transmitted wave as `ξ → +∞` -/

private lemma integrableOn_rpow_mul_exp_neg_rot {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun s : ℝ => s ^ a * Real.exp (-(ihoRotation.re * s))) (Ioi 0) := by
  have hc : 0 < ihoRotation.re := by rw [ihoRotation_re]; positivity
  have := integrableOn_rpow_mul_exp_neg_mul_rpow ha one_pos hc
  refine this.congr_fun (fun s hs => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

/-- The rescaled integrand `s^β e^{-κ s - s²/(2ξ²)}`. -/
private noncomputable def ihoScaled (β : ℂ) (ξ s : ℝ) : ℂ :=
  (s : ℂ) ^ β * cexp (-(ihoRotation * s) - ((s ^ 2 / (2 * ξ ^ 2) : ℝ) : ℂ))

private lemma ihoLaplace_scale (β : ℂ) {ξ : ℝ} (hξ : 0 < ξ) :
    (ξ : ℂ) ^ (β + 1) * ihoLaplace β ξ = ∫ s in Ioi (0 : ℝ), ihoScaled β ξ s := by
  have h := integral_comp_mul_left_Ioi (ihoScaled β ξ) 0 hξ
  rw [mul_zero] at h
  have h2 : ∫ x in Ioi (0 : ℝ), ihoScaled β ξ (ξ * x) = (ξ : ℂ) ^ β * ihoLaplace β ξ := by
    rw [ihoLaplace, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [ihoScaled]
    have hsq : ((ξ * x) ^ 2 / (2 * ξ ^ 2) : ℝ) = x ^ 2 / 2 := by
      field_simp
    rw [hsq, Complex.ofReal_mul, Complex.ofReal_mul_cpow hξ.le]
    push_cast
    ring_nf
  rw [h2] at h
  have hξc : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ.ne'
  rw [cpow_add_one_of_pos hξ]
  calc (ξ : ℂ) ^ β * ξ * ihoLaplace β ξ = ξ * ((ξ : ℂ) ^ β * ihoLaplace β ξ) := by ring
    _ = ξ * (ξ⁻¹ • ∫ s in Ioi (0 : ℝ), ihoScaled β ξ s) := by rw [h]
    _ = ∫ s in Ioi (0 : ℝ), ihoScaled β ξ s := by
      rw [Complex.real_smul]; push_cast; field_simp

private lemma tendsto_cpow_mul_ihoLaplace {β : ℂ} (hβ : -1 < β.re) :
    Tendsto (fun ξ : ℝ => (ξ : ℂ) ^ (β + 1) * ihoLaplace β ξ) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ β * cexp (-(ihoRotation * s)))) := by
  have heq : (fun ξ => ∫ s in Ioi (0 : ℝ), ihoScaled β ξ s) =ᶠ[atTop]
      fun ξ : ℝ => (ξ : ℂ) ^ (β + 1) * ihoLaplace β ξ := by
    filter_upwards [eventually_gt_atTop 0] with ξ hξ using (ihoLaplace_scale β hξ).symm
  refine Tendsto.congr' heq ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => s ^ β.re * Real.exp (-(ihoRotation.re * s))) ?_ ?_
    (integrableOn_rpow_mul_exp_neg_rot hβ) ?_
  · refine Eventually.of_forall fun ξ => ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    apply ContinuousAt.continuousWithinAt
    unfold ihoScaled
    apply ContinuousAt.mul
    · exact (Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.2 ht)
    · fun_prop
  · refine Eventually.of_forall fun ξ => ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    rw [ihoScaled, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (le_of_lt hs) _)
    have hnn : 0 ≤ s ^ 2 / (2 * ξ ^ 2) := by positivity
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    linarith
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have h0 : Tendsto (fun ξ : ℝ => s ^ 2 / (2 * ξ ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop two_pos)
    have h1 := ((Complex.continuous_ofReal.tendsto 0).comp h0)
    have h2 := ((Complex.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds (x := -(ihoRotation * s))).sub h1)).const_mul ((s : ℂ) ^ β)
    simpa [ihoScaled, Function.comp_def] using h2

private lemma sqrt_mul_gauge {ε ξ : ℝ} (hξ : 0 < ξ) :
    ((Real.sqrt ξ : ℝ) : ℂ) * cexp (I * (ξ : ℂ) ^ 2 / 4) =
      cexp (I * (ihoPhase ε ξ : ℂ)) * (ξ : ℂ) ^ (ihoExponent ε + 1) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hξ, Complex.ofReal_exp,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hξ.ne'),
    ← Complex.ofReal_log hξ.le, ← Complex.exp_add, ← Complex.exp_add, ihoPhase,
    abs_of_pos hξ, ihoExponent]
  congr 1
  push_cast
  ring

/-- **Transmitted wave.** As `ξ → +∞`, `√ξ · ψ(ξ) - C e^{iθ(ξ)} → 0`, with
`C = ihoTransmittedCoeff ε`: `ihoWave` is purely outgoing to the right. -/
theorem ihoWave_tendsto_atTop (ε : ℝ) :
    Tendsto (fun ξ : ℝ => ((Real.sqrt ξ : ℝ) : ℂ) * ihoWave ε ξ -
      ihoTransmittedCoeff ε * cexp (I * (ihoPhase ε ξ : ℂ))) atTop (𝓝 0) := by
  have hβ : -1 < (ihoExponent ε).re := by rw [ihoExponent_re]; norm_num
  have hlim := tendsto_cpow_mul_ihoLaplace hβ
  have hdiff : Tendsto (fun ξ : ℝ => (ξ : ℂ) ^ (ihoExponent ε + 1) *
      ihoLaplace (ihoExponent ε) ξ - ihoTransmittedCoeff ε) atTop (𝓝 0) := by
    have hC : (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ ihoExponent ε * cexp (-(ihoRotation * s))) =
        ihoTransmittedCoeff ε := rfl
    have := hlim.sub_const (ihoTransmittedCoeff ε)
    rwa [hC, sub_self] at this
  refine squeeze_zero_norm' ?_ (tendsto_norm_zero.comp hdiff)
  filter_upwards [eventually_gt_atTop 0] with ξ hξ
  have hrw : ((Real.sqrt ξ : ℝ) : ℂ) * ihoWave ε ξ -
      ihoTransmittedCoeff ε * cexp (I * (ihoPhase ε ξ : ℂ)) =
      cexp (I * (ihoPhase ε ξ : ℂ)) * ((ξ : ℂ) ^ (ihoExponent ε + 1) *
        ihoLaplace (ihoExponent ε) ξ - ihoTransmittedCoeff ε) := by
    rw [ihoWave, ← mul_assoc, sqrt_mul_gauge (ε := ε) hξ]
    ring
  rw [hrw, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  rfl

/-! ### Step 2: the solution space and the connection formula -/

/-- `u` solves `u'' = -(ξ²/4 + ε) u` with derivative `u'`. -/
private def IsIHOSol (ε : ℝ) (u u' : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt u (u' t) t ∧ HasDerivAt u' (-((t : ℂ) ^ 2 / 4 + ε) * u t) t

private lemma isIHOSol_wave (ε : ℝ) : IsIHOSol ε (ihoWave ε) (ihoWaveDeriv ε) :=
  fun t => ⟨ihoWave_hasDerivAt ε t, ihoWaveDeriv_hasDerivAt ε t⟩

private lemma IsIHOSol.conj {ε : ℝ} {u u' : ℝ → ℂ} (h : IsIHOSol ε u u') :
    IsIHOSol ε (fun t => star (u t)) (fun t => star (u' t)) := by
  intro t
  refine ⟨(h t).1.star, (h t).2.star.congr_deriv ?_⟩
  simp

private lemma IsIHOSol.neg {ε : ℝ} {u u' : ℝ → ℂ} (h : IsIHOSol ε u u') :
    IsIHOSol ε (fun t => u (-t)) (fun t => -u' (-t)) := by
  intro t
  refine ⟨((h (-t)).1.scomp t (hasDerivAt_neg t)).congr_deriv (by simp), ?_⟩
  have := (((h (-t)).2.scomp t (hasDerivAt_neg t))).neg
  refine this.congr_deriv ?_
  simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one]
  ring

private lemma IsIHOSol.lin {ε : ℝ} {u u' v v' : ℝ → ℂ} (hu : IsIHOSol ε u u')
    (hv : IsIHOSol ε v v') (A B : ℂ) :
    IsIHOSol ε (fun t => A * u t + B * v t) (fun t => A * u' t + B * v' t) := by
  intro t
  refine ⟨((hu t).1.const_mul A).add ((hv t).1.const_mul B),
    (((hu t).2.const_mul A).add ((hv t).2.const_mul B)).congr_deriv (by ring)⟩

/-- Uniqueness for the initial-value problem at `0`. -/
private lemma IsIHOSol.unique {ε : ℝ} {u u' v v' : ℝ → ℂ} (hu : IsIHOSol ε u u')
    (hv : IsIHOSol ε v v') (h0 : u 0 = v 0) (h0' : u' 0 = v' 0) (t : ℝ) : u t = v t := by
  set b := |t| + 1
  set V : ℝ → ℂ × ℂ → ℂ × ℂ := fun s y => (y.2, -(((s ^ 2 / 4 + ε : ℝ)) : ℂ) * y.1)
  set K : NNReal := ⟨1 + b ^ 2 / 4 + |ε|, by positivity⟩
  have hKdef : (K : ℝ) = 1 + b ^ 2 / 4 + |ε| := rfl
  have hLip : ∀ s ∈ Ioo (-b) b, LipschitzOnWith K (V s) univ := by
    intro s hs
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun y z => ?_)
    have hsb : |s| ≤ b := abs_le.2 ⟨hs.1.le, hs.2.le⟩
    have hc : ‖(((s ^ 2 / 4 + ε : ℝ)) : ℂ)‖ ≤ (K : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have : s ^ 2 ≤ b ^ 2 := by
        rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) hsb 2
      calc |s ^ 2 / 4 + ε| ≤ |s ^ 2 / 4| + |ε| := abs_add_le _ _
        _ ≤ b ^ 2 / 4 + |ε| := by
          rw [abs_of_nonneg (by positivity)]; linarith
        _ ≤ (K : ℝ) := by rw [hKdef]; linarith
    have hK1 : (1 : ℝ) ≤ K := by
      rw [hKdef]; nlinarith [abs_nonneg ε, sq_nonneg b]
    rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def]
    simp only [V, Prod.fst_sub, Prod.snd_sub]
    refine max_le ?_ ?_
    · calc ‖y.2 - z.2‖ ≤ 1 * max ‖y.1 - z.1‖ ‖y.2 - z.2‖ := by
            rw [one_mul]; exact le_max_right _ _
        _ ≤ K * max ‖y.1 - z.1‖ ‖y.2 - z.2‖ := by gcongr
    · rw [show -(((s ^ 2 / 4 + ε : ℝ)) : ℂ) * y.1 - -(((s ^ 2 / 4 + ε : ℝ)) : ℂ) * z.1 =
          -(((s ^ 2 / 4 + ε : ℝ)) : ℂ) * (y.1 - z.1) by ring, norm_mul]
      calc _ ≤ (K : ℝ) * ‖y.1 - z.1‖ := by
            rw [norm_neg]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
        _ ≤ K * max ‖y.1 - z.1‖ ‖y.2 - z.2‖ := by gcongr; exact le_max_left _ _
  have hode : ∀ {w w' : ℝ → ℂ}, IsIHOSol ε w w' → ∀ s ∈ Ioo (-b) b,
      HasDerivAt (fun r => (w r, w' r)) (V s (w s, w' s)) s ∧ (w s, w' s) ∈ (univ : Set (ℂ × ℂ)) := by
    intro w w' hw s _
    refine ⟨((hw s).1.prodMk (hw s).2).congr_deriv ?_, mem_univ _⟩
    simp only [V]; push_cast; rfl
  have h0b : (0 : ℝ) ∈ Ioo (-b) b := ⟨by simp only [b]; linarith [abs_nonneg t],
    by simp only [b]; linarith [abs_nonneg t]⟩
  have htb : t ∈ Ioo (-b) b := ⟨by simp only [b]; linarith [neg_abs_le t],
    by simp only [b]; linarith [le_abs_self t]⟩
  have := ODE_solution_unique_of_mem_Ioo hLip h0b (hode hu) (hode hv)
    (by rw [h0, h0']) htb
  exact congrArg Prod.fst this

/-- The determinant `a b̄ - ā b` of the initial data `a = ψ(0)`, `b = ψ'(0)`. -/
private noncomputable def ihoDet (ε : ℝ) : ℂ :=
  ihoWave ε 0 * star (ihoWaveDeriv ε 0) - star (ihoWave ε 0) * ihoWaveDeriv ε 0

/-- Reflection coefficient of the connection formula `ψ(-ξ) = A ψ(ξ) + B ψ̄(ξ)`. -/
private noncomputable def ihoConnA (ε : ℝ) : ℂ :=
  (ihoWave ε 0 * star (ihoWaveDeriv ε 0) + star (ihoWave ε 0) * ihoWaveDeriv ε 0) / ihoDet ε

/-- Incidence coefficient of the connection formula `ψ(-ξ) = A ψ(ξ) + B ψ̄(ξ)`. -/
private noncomputable def ihoConnB (ε : ℝ) : ℂ :=
  -2 * ihoWave ε 0 * ihoWaveDeriv ε 0 / ihoDet ε

/-- The connection formula `ψ(-ξ) = A ψ(ξ) + B ψ̄(ξ)`, valid when the initial data are
independent. -/
private lemma ihoWave_neg_eq {ε : ℝ} (hD : ihoDet ε ≠ 0) (ξ : ℝ) :
    ihoWave ε (-ξ) = ihoConnA ε * ihoWave ε ξ + ihoConnB ε * star (ihoWave ε ξ) := by
  have hu := (isIHOSol_wave ε).neg
  have hv := (isIHOSol_wave ε).lin (isIHOSol_wave ε).conj (ihoConnA ε) (ihoConnB ε)
  refine hu.unique hv ?_ ?_ ξ
  · simp only [neg_zero, ihoConnA, ihoConnB]
    field_simp
    simp only [ihoDet]
    ring
  · simp only [neg_zero, ihoConnA, ihoConnB]
    field_simp
    simp only [ihoDet]
    ring

private lemma ihoPhase_neg (ε ξ : ℝ) : ihoPhase ε (-ξ) = ihoPhase ε ξ := by
  simp [ihoPhase]

private lemma star_cexp_I_mul (θ : ℝ) : star (cexp (I * (θ : ℂ))) = cexp (-(I * (θ : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

/-- **Incident and reflected waves.** If the initial data are independent, then as `ξ → -∞`,
`√|ξ| ψ(ξ) - (B C̄ e^{-iθ(ξ)} + A C e^{iθ(ξ)}) → 0`. -/
private lemma ihoWave_tendsto_atBot {ε : ℝ} (hD : ihoDet ε ≠ 0) :
    Tendsto (fun ξ : ℝ => ((Real.sqrt |ξ| : ℝ) : ℂ) * ihoWave ε ξ -
      (ihoConnB ε * star (ihoTransmittedCoeff ε) * cexp (-(I * (ihoPhase ε ξ : ℂ))) +
        ihoConnA ε * ihoTransmittedCoeff ε * cexp (I * (ihoPhase ε ξ : ℂ)))) atBot (𝓝 0) := by
  set C := ihoTransmittedCoeff ε
  set Ep : ℝ → ℂ := fun η => ((Real.sqrt η : ℝ) : ℂ) * ihoWave ε η -
    C * cexp (I * (ihoPhase ε η : ℂ))
  have hEp : Tendsto Ep atTop (𝓝 0) := ihoWave_tendsto_atTop ε
  have hF : Tendsto (fun η => ihoConnA ε * Ep η + ihoConnB ε * star (Ep η)) atTop (𝓝 0) := by
    have := (hEp.const_mul (ihoConnA ε)).add ((hEp.star).const_mul (ihoConnB ε))
    simpa using this
  have := hF.comp tendsto_neg_atBot_atTop
  refine this.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with ξ hξ
  have habs : |ξ| = -ξ := abs_of_neg hξ
  simp only [Function.comp_def, Ep]
  rw [← ihoPhase_neg ε ξ, habs]
  have hrefl := ihoWave_neg_eq hD (-ξ)
  rw [neg_neg] at hrefl
  rw [hrefl, star_sub, star_mul', star_mul', star_cexp_I_mul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

/-! ### Step 4: the initial data through the Gamma function -/

private lemma ihoLaplace_zero {γ : ℂ} (hγ : -1 < γ.re) :
    ihoLaplace γ 0 = (2 : ℂ) ^ ((γ + 1) / 2) * Complex.Gamma ((γ + 1) / 2) / 2 := by
  have hs : 0 < ((γ + 1) / 2).re := by simp; linarith
  set g : ℝ → ℂ := fun u => cexp (-(((1 / 2 : ℝ) : ℂ) * u)) with hg
  have hmel : ihoLaplace γ 0 = mellin (fun t => g (t ^ (2 : ℝ))) (γ + 1) := by
    simp only [ihoLaplace, mellin, hg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [smul_eq_mul, add_sub_cancel_right, Complex.ofReal_zero, mul_zero, zero_mul,
      neg_zero, zero_sub]
    rw [Real.rpow_two]
    push_cast
    ring_nf
  have hg' : mellin g ((γ + 1) / 2) = (1 / ((1 / 2 : ℝ) : ℂ)) ^ ((γ + 1) / 2) *
      Complex.Gamma ((γ + 1) / 2) := by
    simp only [mellin, hg, smul_eq_mul]
    exact integral_cpow_mul_exp_neg_mul_Ioi hs (by norm_num)
  have h2 : (1 / ((1 / 2 : ℝ) : ℂ)) = 2 := by push_cast; norm_num
  rw [hmel, mellin_comp_rpow, show ((2 : ℝ) : ℂ) = (2 : ℂ) from by norm_num, hg', h2,
    Complex.real_smul]
  simp only [Complex.ofReal_inv, abs_two, Complex.ofReal_ofNat]
  ring

/-- The Gamma-function relation between the initial data: with `p = 1/4 - iε/2`,
`G = Γ(p)` and `S = sin(π p̄)`, one has `ψ'(0) · S · |G|² = -√2 π κ ψ(0)`. -/
private lemma ihoInitial_relation (ε : ℝ) :
    ihoWaveDeriv ε 0 * Complex.sin (Real.pi * star ((ihoExponent ε + 1) / 2)) *
        ((‖Complex.Gamma ((ihoExponent ε + 1) / 2)‖ : ℂ) ^ 2) =
      -((Real.sqrt 2 * Real.pi : ℝ) : ℂ) * ihoRotation * ihoWave ε 0 := by
  set p := (ihoExponent ε + 1) / 2 with hpdef
  have hβ : -1 < (ihoExponent ε).re := by rw [ihoExponent_re]; norm_num
  have hβ1 : -1 < (ihoExponent ε + 1).re := by rw [Complex.add_re, ihoExponent_re]; norm_num
  have ha : ihoWave ε 0 = (2 : ℂ) ^ p * Complex.Gamma p / 2 := by
    rw [ihoWave, ihoLaplace_zero hβ]; simp [p]
  have hb : ihoWaveDeriv ε 0 = -ihoRotation * ((2 : ℂ) ^ (p + 1 / 2) *
      Complex.Gamma (p + 1 / 2) / 2) := by
    rw [ihoWaveDeriv, ihoLaplace_zero hβ1]
    have : (ihoExponent ε + 1 + 1) / 2 = p + 1 / 2 := by rw [hpdef]; ring
    rw [this]; simp
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (star p)
  have h1 : 1 - star p = p + 1 / 2 := by
    rw [hpdef]; apply Complex.ext <;> simp [ihoExponent] <;> ring
  have hconjG : Complex.Gamma (star p) = star (Complex.Gamma p) := Complex.Gamma_conj p
  rw [h1, hconjG] at hrefl
  have hSne : Complex.sin (Real.pi * star p) ≠ 0 := by
    intro h0; rw [h0, div_zero] at hrefl
    exact (mul_ne_zero (star_ne_zero.2
      (Complex.Gamma_ne_zero_of_re_pos (by rw [hpdef]; simp [ihoExponent]; norm_num)))
      (Complex.Gamma_ne_zero_of_re_pos (by rw [hpdef]; simp [ihoExponent]; norm_num))) hrefl
  have hnorm : ((‖Complex.Gamma p‖ : ℂ) ^ 2) = Complex.Gamma p * star (Complex.Gamma p) := by
    rw [Complex.star_def, Complex.mul_conj']
  have hpow : (2 : ℂ) ^ (p + 1 / 2) = (2 : ℂ) ^ p * ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.cpow_add _ _ (by norm_num), Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (by norm_num)]
    push_cast; ring_nf
  rw [ha, hb, hnorm, hpow]
  have key : star (Complex.Gamma p) * Complex.Gamma (p + 1 / 2) *
      Complex.sin (Real.pi * star p) = Real.pi := by
    rw [hrefl]; field_simp
  push_cast
  linear_combination (-(ihoRotation * (2 : ℂ) ^ p * Real.sqrt 2 * Complex.Gamma p / 2)) * key

/-- The sine at the reflected point: `sin(π p̄) = (√2/2)(cosh u + i sinh u)`, `u = π ε / 2`. -/
private lemma ihoSin_eq (ε : ℝ) :
    Complex.sin (Real.pi * star ((ihoExponent ε + 1) / 2)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (Real.cosh (Real.pi * ε / 2) +
        Real.sinh (Real.pi * ε / 2) * I) := by
  have harg : (Real.pi : ℂ) * star ((ihoExponent ε + 1) / 2) =
      ((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * ε / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [ihoExponent] <;> ring
  rw [harg, Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, Real.sin_pi_div_four, Real.cos_pi_div_four,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  ring

/-- The ratio of the initial data: `ψ'(0) = c ((cosh u - sinh u) - (cosh u + sinh u) i) ψ(0)` with
a nonzero real `c`, `u = π ε / 2`. -/
private lemma ihoInitial_ratio (ε : ℝ) : ∃ c : ℝ, c ≠ 0 ∧
    ihoWaveDeriv ε 0 = (c : ℂ) * (((Real.cosh (Real.pi * ε / 2) : ℂ) -
      Real.sinh (Real.pi * ε / 2)) - ((Real.cosh (Real.pi * ε / 2) : ℂ) +
        Real.sinh (Real.pi * ε / 2)) * I) * ihoWave ε 0 := by
  have hrel := ihoInitial_relation ε
  rw [ihoSin_eq] at hrel
  have hG : ‖Complex.Gamma ((ihoExponent ε + 1) / 2)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact Complex.Gamma_ne_zero_of_re_pos (by simp [ihoExponent]; norm_num)
  have hch := Real.cosh_pos (Real.pi * ε / 2)
  generalize ‖Complex.Gamma ((ihoExponent ε + 1) / 2)‖ = G at hrel hG
  generalize Real.cosh (Real.pi * ε / 2) = ch at hrel hch ⊢
  generalize Real.sinh (Real.pi * ε / 2) = sh at hrel ⊢
  generalize ihoWave ε 0 = a at hrel ⊢
  generalize ihoWaveDeriv ε 0 = b at hrel ⊢
  have hq : 0 < ch ^ 2 + sh ^ 2 := by positivity
  have hG2 : 0 < G ^ 2 := by positivity
  refine ⟨-(Real.sqrt 2 * Real.pi) / (G ^ 2 * (ch ^ 2 + sh ^ 2)), ?_, ?_⟩
  · have : 0 < Real.sqrt 2 * Real.pi := by positivity
    exact div_ne_zero (by linarith) (by positivity)
  have hcR : -(Real.sqrt 2 * Real.pi) / (G ^ 2 * (ch ^ 2 + sh ^ 2)) *
      (G ^ 2 * (ch ^ 2 + sh ^ 2)) = -(Real.sqrt 2 * Real.pi) :=
    div_mul_cancel₀ _ (by positivity)
  generalize -(Real.sqrt 2 * Real.pi) / (G ^ 2 * (ch ^ 2 + sh ^ 2)) = c at hcR ⊢
  have hc : (c : ℂ) * ((G : ℂ) ^ 2 * ((ch : ℂ) ^ 2 + (sh : ℂ) ^ 2)) =
      -((Real.sqrt 2 : ℂ) * (Real.pi : ℂ)) := by exact_mod_cast hcR
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hk : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Real.sqrt 2 : ℂ) = 1 :=
    inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne')
  have hSne : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((ch : ℂ) + sh * I) * (G : ℂ) ^ 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (by exact_mod_cast hG2.ne')
    · have : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
      exact_mod_cast this.ne'
    · intro h0
      have := congrArg Complex.re h0
      simp at this; linarith
  apply mul_left_cancel₀ hSne
  rw [show ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((ch : ℂ) + sh * I) * (G : ℂ) ^ 2 * b =
      -((Real.sqrt 2 * Real.pi : ℝ) : ℂ) * ihoRotation * a by rw [← hrel]; ring]
  simp only [ihoRotation, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  linear_combination (-(Real.pi : ℂ) * (1 - I) * a) * hk +
    ((Real.pi : ℂ) / 2 * (1 - I) * a) * hs2 -
    ((Real.sqrt 2 : ℂ) / 2 * (1 - I) * a) * hc +
    ((Real.sqrt 2 : ℂ) / 2 * (G : ℂ) ^ 2 * c * a * ((ch : ℂ) * sh + (sh : ℂ) ^ 2)) *
      Complex.I_sq

private lemma conn_algebra {a b : ℂ} {x y : ℝ} (ha : a ≠ 0) (hy : y ≠ 0)
    (hb : b = ((x : ℂ) + y * I) * a) :
    a * star b - star a * b ≠ 0 ∧
      ‖-2 * a * b / (a * star b - star a * b)‖ ^ 2 = (x ^ 2 + y ^ 2) / y ^ 2 := by
  have hs : star b = ((x : ℂ) - y * I) * star a := by
    rw [hb, star_mul', Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  have hmc : a * star a = (‖a‖ : ℂ) ^ 2 := Complex.mul_conj' a
  have hD : a * star b - star a * b = -2 * (y : ℂ) * I * (‖a‖ : ℂ) ^ 2 := by
    rw [hs, hb]
    linear_combination (-2 * (y : ℂ) * I) * hmc
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  refine ⟨?_, ?_⟩
  · rw [hD]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hy))
      Complex.I_ne_zero) (pow_ne_zero _ (by exact_mod_cast hna.ne'))
  · have hxy : ‖(x : ℂ) + y * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]
    rw [hD, hb, norm_div]
    simp only [norm_mul, norm_neg, norm_pow, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_norm, Complex.norm_ofNat]
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hxy, mul_pow (2 : ℝ) |y|, sq_abs]
    have hy2 : 0 < y ^ 2 := by positivity
    field_simp

private lemma ihoDet_ne_zero_and_normB (ε : ℝ) :
    ihoDet ε ≠ 0 ∧ ‖ihoConnB ε‖ ^ 2 = 1 + Real.exp (-(2 * Real.pi * ε)) := by
  obtain ⟨c, hc, hb⟩ := ihoInitial_ratio ε
  set u := Real.pi * ε / 2 with hudef
  have hE : 0 < Real.exp u := Real.exp_pos u
  have hy : -(c * (Real.cosh u + Real.sinh u)) ≠ 0 := by
    rw [Real.cosh_add_sinh]; exact neg_ne_zero.2 (mul_ne_zero hc hE.ne')
  have hb' : ihoWaveDeriv ε 0 = (((c * (Real.cosh u - Real.sinh u) : ℝ) : ℂ) +
      ((-(c * (Real.cosh u + Real.sinh u)) : ℝ) : ℂ) * I) * ihoWave ε 0 := by
    rw [hb]; push_cast; ring
  obtain ⟨hD, hB⟩ := conn_algebra (ihoWave_zero_ne_zero ε) hy hb'
  refine ⟨hD, ?_⟩
  have h4 : Real.exp (-(2 * Real.pi * ε)) = (Real.exp u ^ 4)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_natCast_mul, hudef]; congr 2; push_cast; ring
  rw [ihoConnB, ihoDet, hB, Real.cosh_sub_sinh, Real.cosh_add_sinh, h4, Real.exp_neg u]
  field_simp
  ring

/-! ### Step 4: the probability current and the transmitted amplitude -/

/-- The probability current `Im(ψ̄ ψ')` of the wave function. -/
private noncomputable def ihoFlux (ε ξ : ℝ) : ℝ := (star (ihoWave ε ξ) * ihoWaveDeriv ε ξ).im

private lemma ihoFlux_const (ε ξ : ℝ) : ihoFlux ε ξ = ihoFlux ε 0 := by
  have hderiv : ∀ t, HasDerivAt (ihoFlux ε)
      ((star (ihoWaveDeriv ε t) * ihoWaveDeriv ε t +
        star (ihoWave ε t) * (-((t : ℂ) ^ 2 / 4 + ε) * ihoWave ε t)).im) t := by
    intro t
    have h := ((ihoWave_hasDerivAt ε t).star).mul (ihoWaveDeriv_hasDerivAt ε t)
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h).congr_deriv (by
      simp only [Complex.imCLM_apply])
  have hzero : ∀ t, (star (ihoWaveDeriv ε t) * ihoWaveDeriv ε t +
      star (ihoWave ε t) * (-((t : ℂ) ^ 2 / 4 + ε) * ihoWave ε t)).im = 0 := by
    intro t
    have h1 : star (ihoWaveDeriv ε t) * ihoWaveDeriv ε t = (‖ihoWaveDeriv ε t‖ : ℂ) ^ 2 :=
      Complex.conj_mul' _
    have h2 : star (ihoWave ε t) * ihoWave ε t = (‖ihoWave ε t‖ : ℂ) ^ 2 := Complex.conj_mul' _
    have : star (ihoWaveDeriv ε t) * ihoWaveDeriv ε t +
        star (ihoWave ε t) * (-((t : ℂ) ^ 2 / 4 + ε) * ihoWave ε t) =
        (((‖ihoWaveDeriv ε t‖ ^ 2 - (t ^ 2 / 4 + ε) * ‖ihoWave ε t‖ ^ 2 : ℝ)) : ℂ) := by
      push_cast
      linear_combination h1 - ((t : ℂ) ^ 2 / 4 + ε) * h2
    rw [this, Complex.ofReal_im]
  exact is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => by rw [(hderiv t).deriv, hzero t]) ξ 0

private lemma norm_cpow_sq {γ : ℂ} {ξ : ℝ} (hξ : 0 < ξ) :
    ‖(ξ : ℂ) ^ γ‖ = ξ ^ γ.re := Complex.norm_cpow_eq_rpow_re_of_pos hξ γ

/-- The current tends to `|C|²/2` as `ξ → +∞`. -/
private lemma ihoFlux_tendsto (ε : ℝ) :
    Tendsto (ihoFlux ε) atTop (𝓝 (‖ihoTransmittedCoeff ε‖ ^ 2 / 2)) := by
  set β := ihoExponent ε with hβdef
  have hβ : -1 < β.re := by rw [hβdef, ihoExponent_re]; norm_num
  have hβ1 : -1 < (β + 1).re := by rw [Complex.add_re, hβdef, ihoExponent_re]; norm_num
  have hre : (β + 1).re = 1 / 2 := by rw [Complex.add_re, hβdef, ihoExponent_re]; norm_num
  have hre2 : (β + 1 + 1).re = 3 / 2 := by
    rw [Complex.add_re, Complex.add_re, hβdef, ihoExponent_re]; norm_num
  set M0 : ℝ → ℂ := fun ξ => (ξ : ℂ) ^ (β + 1) * ihoLaplace β ξ
  set M1 : ℝ → ℂ := fun ξ => (ξ : ℂ) ^ (β + 1 + 1) * ihoLaplace (β + 1) ξ
  have hM0 : Tendsto M0 atTop (𝓝 (ihoTransmittedCoeff ε)) := tendsto_cpow_mul_ihoLaplace hβ
  have hM1 := tendsto_cpow_mul_ihoLaplace hβ1
  set R : ℝ → ℂ := fun ξ => ihoRotation * star (M0 ξ) * M1 ξ /
    (star ((ξ : ℂ) ^ (β + 1)) * (ξ : ℂ) ^ (β + 1 + 1))
  have hR : Tendsto R atTop (𝓝 0) := by
    have hnum := ((hM0.star).const_mul ihoRotation).mul hM1
    have hlim : Tendsto (fun ξ : ℝ => ‖ihoRotation * star (M0 ξ) * M1 ξ‖ * (ξ ^ 2)⁻¹) atTop
        (𝓝 (‖ihoRotation * star (ihoTransmittedCoeff ε) *
          (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (β + 1) * cexp (-(ihoRotation * s)))‖ * 0)) :=
      (hnum.norm).mul (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero))
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with ξ hξ
    simp only [R]
    rw [norm_div, norm_mul (star _), norm_star, norm_cpow_sq hξ, norm_cpow_sq hξ, hre, hre2,
      ← Real.rpow_add hξ, show (1 / 2 + 3 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
      div_eq_mul_inv]
  have hlim : Tendsto (fun ξ => (I / 2 * ((‖M0 ξ‖ : ℂ) ^ 2) - R ξ).im) atTop
      (𝓝 ((I / 2 * ((‖ihoTransmittedCoeff ε‖ : ℂ) ^ 2) - 0).im)) := by
    have := ((((Complex.continuous_ofReal.tendsto _).comp hM0.norm).pow 2).const_mul
      (I / 2)).sub hR
    exact (Complex.continuous_im.tendsto _).comp this
  have hval : (I / 2 * ((‖ihoTransmittedCoeff ε‖ : ℂ) ^ 2) - 0).im =
      ‖ihoTransmittedCoeff ε‖ ^ 2 / 2 := by
    have hc2 : I / 2 * ((‖ihoTransmittedCoeff ε‖ ^ 2 : ℝ) : ℂ) =
        ((‖ihoTransmittedCoeff ε‖ ^ 2 / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [sub_zero, ← Complex.ofReal_pow, hc2, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ξ hξ
  have hP : (ξ : ℂ) ^ (β + 1) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not
    intro h; exact absurd h (by exact_mod_cast hξ.ne')
  have hQ : (ξ : ℂ) ^ (β + 1 + 1) = (ξ : ℂ) ^ (β + 1) * ξ := cpow_add_one_of_pos hξ
  have hPP : star ((ξ : ℂ) ^ (β + 1)) * (ξ : ℂ) ^ (β + 1) = (ξ : ℂ) := by
    rw [show star ((ξ : ℂ) ^ (β + 1)) = (starRingEnd ℂ) ((ξ : ℂ) ^ (β + 1)) from rfl,
      Complex.conj_mul', norm_cpow_sq hξ, hre, ← Real.sqrt_eq_rpow]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hξ.le]
  have hξc : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ.ne'
  have hsP : star ((ξ : ℂ) ^ (β + 1)) ≠ 0 := star_ne_zero.2 hP
  have hn0 : (‖M0 ξ‖ : ℂ) ^ 2 = star (M0 ξ) * M0 ξ := (Complex.conj_mul' _).symm
  simp only [ihoFlux, ihoWave, ihoWaveDeriv, R, M0, M1] at hn0 ⊢
  rw [hn0, star_mul', star_mul', hQ]
  congr 1
  have hg : star (cexp (I * (ξ : ℂ) ^ 2 / 4)) * cexp (I * (ξ : ℂ) ^ 2 / 4) = 1 := by
    rw [show star (cexp (I * (ξ : ℂ) ^ 2 / 4)) = (starRingEnd ℂ) (cexp (I * (ξ : ℂ) ^ 2 / 4))
      from rfl, Complex.conj_mul', show I * (ξ : ℂ) ^ 2 / 4 = ((ξ ^ 2 / 4 : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hden : star ((ξ : ℂ) ^ (β + 1)) * ((ξ : ℂ) ^ (β + 1) * ξ) *
      (star ((ξ : ℂ) ^ (β + 1)) * ((ξ : ℂ) ^ (β + 1) * ξ))⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero hsP (mul_ne_zero hP hξc))
  linear_combination (-(star (ihoLaplace β ξ) * (I * ξ / 2 * ihoLaplace β ξ -
      ihoRotation * ihoLaplace (β + 1) ξ))) * hg +
    (I / 2 * star (ihoLaplace β ξ) * ihoLaplace β ξ) * hPP -
    (ihoRotation * star (ihoLaplace β ξ) * ihoLaplace (β + 1) ξ) * hden

/-- The transmitted amplitude does not vanish. -/
private lemma ihoTransmittedCoeff_ne_zero (ε : ℝ) : ihoTransmittedCoeff ε ≠ 0 := by
  obtain ⟨c, hc, hb⟩ := ihoInitial_ratio ε
  have hlim := ihoFlux_tendsto ε
  have hconst : Tendsto (ihoFlux ε) atTop (𝓝 (ihoFlux ε 0)) := by
    have : ihoFlux ε = fun _ => ihoFlux ε 0 := funext fun ξ => ihoFlux_const ε ξ
    rw [this]; exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim hconst
  intro hC
  rw [hC, norm_zero] at heq
  have hJ : ihoFlux ε 0 = -(c * (Real.cosh (Real.pi * ε / 2) + Real.sinh (Real.pi * ε / 2))) *
      ‖ihoWave ε 0‖ ^ 2 := by
    rw [ihoFlux, hb]
    have hmc : star (ihoWave ε 0) * ihoWave ε 0 = (‖ihoWave ε 0‖ : ℂ) ^ 2 := Complex.conj_mul' _
    have : star (ihoWave ε 0) * ((c : ℂ) * (((Real.cosh (Real.pi * ε / 2) : ℂ) -
        Real.sinh (Real.pi * ε / 2)) - ((Real.cosh (Real.pi * ε / 2) : ℂ) +
          Real.sinh (Real.pi * ε / 2)) * I) * ihoWave ε 0) =
        ((c * (Real.cosh (Real.pi * ε / 2) - Real.sinh (Real.pi * ε / 2)) *
          ‖ihoWave ε 0‖ ^ 2 : ℝ) : ℂ) +
        ((-(c * (Real.cosh (Real.pi * ε / 2) + Real.sinh (Real.pi * ε / 2))) *
          ‖ihoWave ε 0‖ ^ 2 : ℝ) : ℂ) * I := by
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg,
        Complex.ofReal_pow]
      linear_combination ((c : ℂ) * (((Real.cosh (Real.pi * ε / 2) : ℂ) -
        Real.sinh (Real.pi * ε / 2)) - ((Real.cosh (Real.pi * ε / 2) : ℂ) +
          Real.sinh (Real.pi * ε / 2)) * I)) * hmc
    rw [this, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hJ, Real.cosh_add_sinh] at heq
  have hna : 0 < ‖ihoWave ε 0‖ := norm_pos_iff.2 (ihoWave_zero_ne_zero ε)
  have : -(c * Real.exp (Real.pi * ε / 2)) * ‖ihoWave ε 0‖ ^ 2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (mul_ne_zero hc (Real.exp_pos _).ne')) (by positivity)
  exact this (by rw [← heq]; norm_num)

/-! ### Step 3: the scattering problem and its unique solution -/

private lemma ihoPhase_tendsto (ε : ℝ) : Tendsto (ihoPhase ε) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (4 * (|ε| + 1))] with ξ hξ
  have h1 : (1 : ℝ) ≤ ξ := by nlinarith [abs_nonneg ε]
  have hξ0 : 0 < ξ := by linarith
  have hlog0 : 0 ≤ Real.log ξ := Real.log_nonneg h1
  have hlog : Real.log ξ ≤ ξ := (Real.log_le_sub_one_of_pos hξ0).trans (by linarith)
  have hεlog : -(|ε| * ξ) ≤ ε * Real.log ξ := by
    have : -(|ε| * Real.log ξ) ≤ ε * Real.log ξ := by
      have := neg_abs_le ε
      nlinarith
    nlinarith [abs_nonneg ε]
  simp only [ihoPhase, id, abs_of_pos hξ0]
  nlinarith [abs_nonneg ε]

private lemma ihoPhase_continuousOn (ε : ℝ) : ContinuousOn (ihoPhase ε) (Ioi 0) := by
  intro ξ hξ
  apply ContinuousAt.continuousWithinAt
  have hne : |ξ| ≠ 0 := abs_ne_zero.2 (ne_of_gt hξ)
  unfold ihoPhase
  exact ((continuousAt_id.pow 2).div_const 4).add (continuousAt_const.mul
    ((Real.continuousAt_log hne).comp continuous_abs.continuousAt))

/-- The waves `e^{∓iθ}` are asymptotically independent as `ξ → +∞`. -/
private lemma ihoWaves_independent_atTop {ε : ℝ} {α γ : ℂ}
    (h : Tendsto (fun ξ => α * cexp (-(I * (ihoPhase ε ξ : ℂ))) +
      γ * cexp (I * (ihoPhase ε ξ : ℂ))) atTop (𝓝 0)) : α = 0 ∧ γ = 0 := by
  set w : ℝ → ℂ := fun ξ => cexp (I * (ihoPhase ε ξ : ℂ)) ^ 2
  have hG : Tendsto (fun ξ => α + γ * w ξ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_norm_zero.comp h)
    refine Eventually.of_forall fun ξ => le_of_eq ?_
    have hu : ‖cexp (I * (ihoPhase ε ξ : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    have hinv : cexp (-(I * (ihoPhase ε ξ : ℂ))) * cexp (I * (ihoPhase ε ξ : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc ‖α + γ * w ξ‖ = ‖(α * cexp (-(I * (ihoPhase ε ξ : ℂ))) +
          γ * cexp (I * (ihoPhase ε ξ : ℂ))) * cexp (I * (ihoPhase ε ξ : ℂ))‖ := by
          congr 1; simp only [w]; linear_combination (-α) * hinv
      _ = _ := by rw [norm_mul, hu, mul_one]; rfl
  have hγ : γ = 0 := by
    by_contra hγ
    have hw : Tendsto w atTop (𝓝 (-α / γ)) := by
      have := (hG.sub_const α).const_mul γ⁻¹
      have e1 : γ⁻¹ * (0 - α) = -α / γ := by ring
      rw [e1] at this
      refine this.congr fun ξ => ?_
      rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hγ, one_mul]
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hw) (1 / 2) (by norm_num)
    set N := max N0 1
    have hN : N ∈ Ioi (0 : ℝ) := show (0 : ℝ) < N from lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.1
      ((tendsto_atTop.1 (ihoPhase_tendsto ε)) (ihoPhase ε N + Real.pi / 2))
    set M := max M0 N
    have hNM : N ≤ M := le_max_right _ _
    have hcont : ContinuousOn (ihoPhase ε) (Icc N M) :=
      (ihoPhase_continuousOn ε).mono fun x hx =>
        show (0 : ℝ) < x from lt_of_lt_of_le (show (0 : ℝ) < N from hN) hx.1
    obtain ⟨ξ1, hξ1, hθ⟩ := intermediate_value_Icc hNM hcont
      ⟨by linarith [Real.pi_pos], hM0 M (le_max_left _ _)⟩
    have hw1 : w ξ1 = -w N := by
      simp only [w]
      rw [hθ, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
      push_cast
      rw [show (2 : ℂ) * (I * ((ihoPhase ε N : ℂ) + Real.pi / 2)) =
          2 * (I * ihoPhase ε N) + Real.pi * I by ring, Complex.exp_add,
        Complex.exp_pi_mul_I]
      ring
    have d1 := hN0 N (le_max_left _ _)
    have d2 := hN0 ξ1 (le_trans (le_max_left _ _) hξ1.1)
    rw [dist_eq_norm] at d1 d2
    rw [hw1] at d2
    have hwN : ‖w N‖ = 1 := by
      simp only [w, norm_pow, Complex.norm_exp_I_mul_ofReal, one_pow]
    have : ‖(2 : ℂ) * w N‖ < 1 := by
      calc ‖(2 : ℂ) * w N‖ = ‖(w N - -α / γ) - (-w N - -α / γ)‖ := by congr 1; ring
        _ ≤ ‖w N - -α / γ‖ + ‖-w N - -α / γ‖ := norm_sub_le _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add d1 d2
        _ = 1 := by norm_num
    rw [norm_mul, hwN] at this
    norm_num at this
  subst hγ
  refine ⟨?_, rfl⟩
  have : Tendsto (fun _ : ℝ => α) atTop (𝓝 0) := by simpa using hG
  exact tendsto_nhds_unique tendsto_const_nhds this

private lemma ihoWaves_independent_atBot {ε : ℝ} {α γ : ℂ}
    (h : Tendsto (fun ξ => α * cexp (-(I * (ihoPhase ε ξ : ℂ))) +
      γ * cexp (I * (ihoPhase ε ξ : ℂ))) atBot (𝓝 0)) : α = 0 ∧ γ = 0 := by
  have h2 : Tendsto (fun ξ => α * cexp (-(I * (ihoPhase ε ξ : ℂ))) +
      γ * cexp (I * (ihoPhase ε ξ : ℂ))) atTop (𝓝 0) :=
    (h.comp tendsto_neg_atTop_atBot).congr fun ξ => by
      simp only [Function.comp_def, ihoPhase_neg]
  exact ihoWaves_independent_atTop h2

/-- Every solution is a combination of `ψ` and `ψ̄`, with coefficients fixed by the data at `0`. -/
private lemma IsIHOSol.eq_comb {ε : ℝ} {u u' : ℝ → ℂ} (hu : IsIHOSol ε u u') (ξ : ℝ) :
    u ξ = (u 0 * star (ihoWaveDeriv ε 0) - u' 0 * star (ihoWave ε 0)) / ihoDet ε * ihoWave ε ξ +
      (ihoWave ε 0 * u' 0 - ihoWaveDeriv ε 0 * u 0) / ihoDet ε * star (ihoWave ε ξ) := by
  have hD := (ihoDet_ne_zero_and_normB ε).1
  have hv := (isIHOSol_wave ε).lin (isIHOSol_wave ε).conj
    ((u 0 * star (ihoWaveDeriv ε 0) - u' 0 * star (ihoWave ε 0)) / ihoDet ε)
    ((ihoWave ε 0 * u' 0 - ihoWaveDeriv ε 0 * u 0) / ihoDet ε)
  refine hu.unique hv ?_ ?_ ξ
  · field_simp
    simp only [ihoDet]
    ring
  · field_simp
    simp only [ihoDet]
    ring

private lemma star_sqrt_mul (r : ℝ) (z : ℂ) : star ((r : ℂ) * z) = (r : ℂ) * star z := by
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]

/-- The characterisation of scattering solutions: the amplitudes and the solution are fixed. -/
private lemma IsIHOScattering.eq {ε : ℝ} {ψ₁ : ℝ → ℂ} {τ ρ : ℂ}
    (h : IsIHOScattering ε ψ₁ τ ρ) :
    τ = ihoTransmittedCoeff ε / (ihoConnB ε * star (ihoTransmittedCoeff ε)) ∧
      ρ = ihoConnA ε * ihoTransmittedCoeff ε / (ihoConnB ε * star (ihoTransmittedCoeff ε)) ∧
      ψ₁ = fun ξ => (ihoConnB ε * star (ihoTransmittedCoeff ε))⁻¹ * ihoWave ε ξ := by
  obtain ⟨⟨ψ₁', hsol⟩, hbot, htop⟩ := h
  have hsol' : IsIHOSol ε ψ₁ ψ₁' := hsol
  have hD := (ihoDet_ne_zero_and_normB ε).1
  have hC := ihoTransmittedCoeff_ne_zero ε
  obtain ⟨p, q, hrep⟩ : ∃ p q : ℂ, ∀ ξ, ψ₁ ξ = p * ihoWave ε ξ + q * star (ihoWave ε ξ) :=
    ⟨_, _, fun ξ => hsol'.eq_comb ξ⟩
  have hsr : ∀ r : ℝ, star (r : ℂ) = r := fun r => Complex.conj_ofReal r
  have hstar_e : ∀ ξ, star (cexp (I * (ihoPhase ε ξ : ℂ))) = cexp (-(I * (ihoPhase ε ξ : ℂ))) :=
    fun ξ => star_cexp_I_mul _
  -- the end `ξ → +∞`
  have hFp := ihoWave_tendsto_atTop ε
  have hcomb : Tendsto (fun ξ => (q * star (ihoTransmittedCoeff ε)) *
      cexp (-(I * (ihoPhase ε ξ : ℂ))) + (p * ihoTransmittedCoeff ε - τ) *
        cexp (I * (ihoPhase ε ξ : ℂ))) atTop (𝓝 0) := by
    have := (htop.sub (hFp.const_mul p)).sub ((hFp.star).const_mul q)
    simp only [mul_zero, sub_zero, star_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ξ hξ
    simp only [abs_of_pos hξ, hrep ξ, star_sub, star_mul', hstar_e, hsr]
    ring
  have hq0 := ihoWaves_independent_atTop hcomb
  have hq : q = 0 := by
    rcases mul_eq_zero.1 hq0.1 with h | h
    · exact h
    · exact absurd (star_eq_zero.1 h) hC
  have hτ : τ = p * ihoTransmittedCoeff ε := (sub_eq_zero.1 hq0.2).symm
  -- the end `ξ → -∞`
  have hm := ihoWave_tendsto_atBot (ε := ε) hD
  have hcomb2 : Tendsto (fun ξ => (p * (ihoConnB ε * star (ihoTransmittedCoeff ε)) - 1) *
      cexp (-(I * (ihoPhase ε ξ : ℂ))) + (p * (ihoConnA ε * ihoTransmittedCoeff ε) - ρ) *
        cexp (I * (ihoPhase ε ξ : ℂ))) atBot (𝓝 0) := by
    have := hbot.sub (hm.const_mul p)
    simp only [mul_zero, sub_zero] at this
    refine this.congr' (Eventually.of_forall fun ξ => ?_)
    simp only [hrep ξ, hq, zero_mul, add_zero]
    ring
  have hpm := ihoWaves_independent_atBot hcomb2
  have hp : p * (ihoConnB ε * star (ihoTransmittedCoeff ε)) = 1 := sub_eq_zero.1 hpm.1
  have hpv : p = (ihoConnB ε * star (ihoTransmittedCoeff ε))⁻¹ := eq_inv_of_mul_eq_one_left hp
  refine ⟨by rw [hτ, hpv]; ring, by rw [← sub_eq_zero.1 hpm.2, hpv]; ring, ?_⟩
  funext ξ
  rw [hrep ξ, hq, zero_mul, add_zero, hpv]

/-- **Existence and uniqueness of the scattering solution.** For every energy `ε` there is a
scattering solution, and any two have the same transmitted and reflected amplitudes and agree. -/
theorem isIHOScattering_existsUnique (ε : ℝ) :
    (∃ ψ : ℝ → ℂ, ∃ τ ρ : ℂ, IsIHOScattering ε ψ τ ρ) ∧
      ∀ ψ₁ ψ₂ : ℝ → ℂ, ∀ τ₁ τ₂ ρ₁ ρ₂ : ℂ, IsIHOScattering ε ψ₁ τ₁ ρ₁ →
        IsIHOScattering ε ψ₂ τ₂ ρ₂ → τ₁ = τ₂ ∧ ρ₁ = ρ₂ ∧ ψ₁ = ψ₂ := by
  refine ⟨?_, fun ψ₁ ψ₂ τ₁ τ₂ ρ₁ ρ₂ h₁ h₂ => ?_⟩
  · have hD := (ihoDet_ne_zero_and_normB ε).1
    have hB2 := (ihoDet_ne_zero_and_normB ε).2
    have hC := ihoTransmittedCoeff_ne_zero ε
    have hB : ihoConnB ε ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hB2
      have := Real.exp_pos (-(2 * Real.pi * ε)); nlinarith
    obtain ⟨k, hk⟩ : ∃ k : ℂ, k * (ihoConnB ε * star (ihoTransmittedCoeff ε)) = 1 :=
      ⟨_, inv_mul_cancel₀ (mul_ne_zero hB (star_ne_zero.2 hC))⟩
    refine ⟨fun ξ => k * ihoWave ε ξ, k * ihoTransmittedCoeff ε,
      k * (ihoConnA ε * ihoTransmittedCoeff ε), ⟨fun ξ => k * ihoWaveDeriv ε ξ, fun ξ =>
        ⟨(ihoWave_hasDerivAt ε ξ).const_mul k,
          ((ihoWaveDeriv_hasDerivAt ε ξ).const_mul k).congr_deriv (by ring)⟩⟩, ?_, ?_⟩
    · have := (ihoWave_tendsto_atBot (ε := ε) hD).const_mul k
      rw [mul_zero] at this
      refine this.congr' (Eventually.of_forall fun ξ => ?_)
      linear_combination (-cexp (-(I * (ihoPhase ε ξ : ℂ)))) * hk
    · have := (ihoWave_tendsto_atTop ε).const_mul k
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with ξ hξ
      rw [abs_of_pos hξ]
      ring
  · obtain ⟨h1τ, h1ρ, h1ψ⟩ := h₁.eq
    obtain ⟨h2τ, h2ρ, h2ψ⟩ := h₂.eq
    exact ⟨h1τ.trans h2τ.symm, h1ρ.trans h2ρ.symm, h1ψ.trans h2ψ.symm⟩

/-- **The inverted-parabola transmission law (Kemble).** The transmission probability of the
dimensionless inverted parabola is logistic: `T(ε) = 1 / (1 + e^{-2πε})`. -/
theorem ihoTransmission_eq (ε : ℝ) :
    ihoTransmission ε = 1 / (1 + Real.exp (-(2 * Real.pi * ε))) := by
  obtain ⟨ψ, τ, ρ, h⟩ := (isIHOScattering_existsUnique ε).1
  have hspec : ∃ ψ ρ, IsIHOScattering ε ψ (Classical.epsilon
      (fun τ : ℂ => ∃ ψ ρ, IsIHOScattering ε ψ τ ρ)) ρ :=
    Classical.epsilon_spec (p := fun τ : ℂ => ∃ ψ : ℝ → ℂ, ∃ ρ : ℂ, IsIHOScattering ε ψ τ ρ)
      ⟨τ, ψ, ρ, h⟩
  obtain ⟨ψ', ρ', h'⟩ := hspec
  rw [ihoTransmission, h'.eq.1]
  have hC := ihoTransmittedCoeff_ne_zero ε
  have hB2 := (ihoDet_ne_zero_and_normB ε).2
  have hCn : 0 < ‖ihoTransmittedCoeff ε‖ := norm_pos_iff.2 hC
  rw [norm_div, norm_mul, norm_star, div_pow, mul_pow, hB2]
  have : 0 < 1 + Real.exp (-(2 * Real.pi * ε)) := by positivity
  field_simp

/-- The inverted-parabola transmission law in physical units:
`T(E) = 1 / (1 + e^{-2π E/(ħ ω)})`. -/
theorem invertedParabolaTransmission_eq (hbar ω E : ℝ) :
    invertedParabolaTransmission hbar ω E =
      1 / (1 + Real.exp (-(2 * Real.pi * E / (hbar * ω)))) := by
  rw [invertedParabolaTransmission, ihoTransmission_eq, mul_div_assoc]

/-- **Bell's factor from the derived transmission.** Above the crossover temperature, the
thermally averaged transmission of the inverted parabolic barrier, with the transmission
probability defined by the scattering problem, equals `x / sin x`, `x = β ħ ω_b / 2`. -/
theorem thermalTunnellingCorrection_invertedParabola {β hbar ωBarrier : ℝ} (hβ : 0 < β)
    (hhbar : 0 < hbar) (hBarrier : 0 < ωBarrier)
    (hCrossover : β * hbar * ωBarrier < 2 * Real.pi) :
    thermalTunnellingCorrection β (invertedParabolaTransmission hbar ωBarrier) =
      bellParabolicFactor (β * hbar * ωBarrier / 2) :=
  thermalTunnellingCorrection_parabolic hβ hhbar hBarrier
    (fun E => invertedParabolaTransmission_eq hbar ωBarrier E) hCrossover

/-- **Wigner's term for the derived transmission.** For `β ħ ω_b ≤ 2` the thermal correction of
the inverted parabolic barrier exceeds `1 + (β ħ ω_b)²/24` by a positive amount at most `x⁴/30`. -/
theorem thermalTunnellingCorrection_invertedParabola_sub_wigner_bounds {β hbar ωBarrier : ℝ}
    (hβ : 0 < β) (hhbar : 0 < hbar) (hBarrier : 0 < ωBarrier)
    (hHighTemperature : β * hbar * ωBarrier ≤ 2) :
    0 < thermalTunnellingCorrection β (invertedParabolaTransmission hbar ωBarrier) -
        wignerParabolicFactor (β * hbar * ωBarrier / 2) ∧
      thermalTunnellingCorrection β (invertedParabolaTransmission hbar ωBarrier) -
          wignerParabolicFactor (β * hbar * ωBarrier / 2) ≤
        (β * hbar * ωBarrier / 2) ^ 4 / 30 :=
  thermalTunnellingCorrection_sub_wigner_bounds hβ hhbar hBarrier
    (fun E => invertedParabolaTransmission_eq hbar ωBarrier E) hHighTemperature

/-- The physical wave function is nontrivial: it does not vanish at the barrier top. -/
theorem invertedParabolaWave_zero_ne_zero (m hbar ω E : ℝ) :
    invertedParabolaWave m hbar ω E 0 ≠ 0 := by
  rw [invertedParabolaWave, zero_div]
  exact ihoWave_zero_ne_zero _

end Coelestis.RateTheory
