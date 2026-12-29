import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.Completeness
import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.TISE
import Coelestis.VibrationRotation.FranckCondon
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# SP-06 · Exact finite-wave-number density response of the one-dimensional oscillator

For a native normalized one-dimensional harmonic oscillator, the positive-phase
density operator multiplies the ground-state wavefunction by exp(i q x).
Here q is a wave number, so the physical momentum transfer is ℏ q. The actual
Hermite matrix element follows by Fourier transformation of the Gaussian
derivatives. Squaring gives a Poisson distribution with mean
λ = (q ξ)²/2 and ξ² = ℏ/(mω).

The native Hermite states exhaust the one-dimensional Hilbert space. Their
density-response measure includes the elastic line at zero energy, and its
first energy moment is ℏ²q²/(2m). The normalized one-quantum channel also
recovers the long-wavelength dipole oscillator strength. The setting is a
single continuum oscillator in its ground state.

Catalogue id: SP-06. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open QuantumMechanics QuantumMechanics.OneDimension Constants MeasureTheory Filter Topology
open scoped ENNReal FourierTransform

namespace Coelestis.Spectroscopy

/-- Ground-state wavefunction after the positive-phase momentum transfer. -/
def harmonicKickWavefunction (Q : HarmonicOscillator) (q x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((q * x : ℝ) : ℂ)) * Q.eigenfunction 0 x

/-- Fourier matrix element against the actual normalized n-th Hermite eigenfunction. -/
def harmonicKickFormFactor (Q : HarmonicOscillator) (q : ℝ) (n : ℕ) : ℂ :=
  ∫ x : ℝ, starRingEnd ℂ (Q.eigenfunction n x) * harmonicKickWavefunction Q q x

/-- Mean excitation number of a ground-state plane-wave kick. -/
def harmonicKickScale (Q : HarmonicOscillator) (q : ℝ) : ℝ := (q * Q.ξ) ^ 2 / 2

/-- Spectral probability of the n-th transition, including the elastic line n=0. -/
def harmonicKickProbability (Q : HarmonicOscillator) (q : ℝ) (n : ℕ) : ℝ :=
  ‖harmonicKickFormFactor Q q n‖ ^ 2

/-- Energy-transfer measure of the actual density response. -/
def harmonicDensityResponse (Q : HarmonicOscillator) (q : ℝ) : Measure ℝ :=
  Measure.sum (fun n : ℕ => ENNReal.ofReal (harmonicKickProbability Q q n) •
    Measure.dirac (Q.eigenValue n - Q.eigenValue 0))

open Complex InnerProductSpace Polynomial SchwartzMap

private theorem harmonic_fourier_zero_ae (f : ℝ → ℂ) (hf : Integrable f) (hZero : 𝓕 f = 0) :
    f =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hs
  let gC : ℝ → ℂ := fun x => (g x : ℂ)
  have hgC : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) gC := Complex.ofRealCLM.contDiff.comp hg
  have hsC : HasCompactSupport gC := hs.comp_left Complex.ofReal_zero
  let S : 𝓢(ℝ, ℂ) := hsC.toSchwartzMap hgC
  let T : 𝓢(ℝ, ℂ) := 𝓕⁻ S
  have hL : Continuous (fun z : ℝ × ℝ => (innerₗ ℝ) z.1 z.2) := by
    simpa only [innerₗ_apply_apply] using (continuous_inner :
      Continuous (fun z : ℝ × ℝ => inner ℝ z.1 z.2))
  have hFlip := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (L := innerₗ ℝ)
    (f := f) (g := (T : ℝ → ℂ)) Real.continuous_fourierChar hL hf T.integrable
  rw [flip_innerₗ ℝ] at hFlip
  have hPair : (∫ s, (𝓕 f) s * T s) = ∫ x, f x * (𝓕 (T : ℝ → ℂ)) x := hFlip
  have hT : 𝓕 T = S := FourierTransform.fourier_fourierInv_eq S
  rw [hZero, ← SchwartzMap.fourier_coe, hT] at hPair
  simpa [S, gC, Complex.real_smul, mul_comm] using hPair.symm

/-- The normalized native Hermite eigenstates form a complete family in the one-dimensional
oscillator Hilbert space. -/
theorem harmonic_kick_native_completeness (Q : HarmonicOscillator) :
    (Submodule.span ℂ
      (Set.range (fun n => OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n)))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  refine (Submodule.eq_bot_iff (Submodule.span ℂ
    (Set.range (fun n => OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n))))ᗮ).mpr ?_
  intro v hv
  obtain ⟨f, hf, rfl⟩ := OneDimension.HilbertSpace.mk_surjective v
  have hOrth (n : ℕ) :
      inner ℂ (OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n)) (OneDimension.HilbertSpace.mk hf) = 0 := by
    rw [Submodule.mem_orthogonal'] at hv
    rw [← inner_conj_symm, hv (OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n))
      (Submodule.subset_span (Set.mem_range_self n))]
    simp
  let fG (x : ℝ) := f x * (Real.exp (-x ^ 2 / (2 * Q.ξ ^ 2)) : ℂ)
  have hEq :
      fG = fun x => f x * (Real.exp (-(1 / (2 * Q.ξ ^ 2)) * (x - 0) ^ 2) : ℂ) := by
    funext x
    change f x * (Real.exp (-x ^ 2 / (2 * Q.ξ ^ 2)) : ℂ) = _
    apply congrArg (fun y : ℝ => f x * (Real.exp y : ℂ))
    rw [sub_zero]
    ring
  have hInt : Integrable fG := by
    rw [hEq]
    have hWidth : 0 < 1 / (2 * Q.ξ ^ 2) :=
      div_pos one_pos (mul_pos two_pos (pow_pos Q.ξ_pos 2))
    exact memLp_one_iff_integrable.mp
      (OneDimension.HilbertSpace.mul_gaussian_mem_Lp_one f hf (1 / (2 * Q.ξ ^ 2)) 0 hWidth)
  have hz := harmonic_fourier_zero_ae fG hInt (Q.fourierIntegral_zero_of_mem_orthogonal f hf hOrth)
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hz, OneDimension.HilbertSpace.coe_mk_ae hf] with x hx hrep
  have hFactor : (Real.exp (-x ^ 2 / (2 * Q.ξ ^ 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  rw [hrep]
  have hProduct : f x * (Real.exp (-x ^ 2 / (2 * Q.ξ ^ 2)) : ℂ) = 0 := hx
  exact (mul_eq_zero.mp hProduct).resolve_right hFactor

private theorem harmonic_kick_wave_norm (Q : HarmonicOscillator) (q x : ℝ) :
    ‖harmonicKickWavefunction Q q x‖ = ‖Q.eigenfunction 0 x‖ := by
  rw [harmonicKickWavefunction, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The kicked wavefunction is a native unit Hilbert vector, and the integral is its
actual Hilbert-space matrix element. -/
theorem harmonic_kick_hilbert_matrix_element (Q : HarmonicOscillator) (q : ℝ) :
    ∃ h : OneDimension.HilbertSpace.MemHS (harmonicKickWavefunction Q q), ‖OneDimension.HilbertSpace.mk h‖ = 1 ∧
      ∀ n : ℕ,
        inner ℂ (OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n)) (OneDimension.HilbertSpace.mk h) =
          harmonicKickFormFactor Q q n := by
  have hPhase : Continuous (fun x : ℝ => Complex.exp (Complex.I * ((q * x : ℝ) : ℂ))) := by
    fun_prop
  have hCont : Continuous (harmonicKickWavefunction Q q) := hPhase.mul (Q.eigenfunction_continuous 0)
  have hGround : MemLp (Q.eigenfunction 0) 2 volume := Q.eigenfunction_memHS 0
  have hMem : OneDimension.HilbertSpace.MemHS (harmonicKickWavefunction Q q) :=
    hGround.congr_norm hCont.aestronglyMeasurable
      (Eventually.of_forall fun x => (harmonic_kick_wave_norm Q q x).symm)
  refine ⟨hMem, ?_, fun n => OneDimension.HilbertSpace.inner_mk_mk⟩
  have hNorm : ‖OneDimension.HilbertSpace.mk hMem‖ = ‖OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS 0)‖ := by
    simp only [Lp.norm_def, OneDimension.HilbertSpace.eLpNorm_mk]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae hCont.aestronglyMeasurable
      hGround.aestronglyMeasurable (Eventually.of_forall (harmonic_kick_wave_norm Q q)))
  exact hNorm.trans (Q.eigenfunction_orthonormal.norm_eq_one 0)

private abbrev harmonicGaussian (x : ℝ) : ℝ := Real.exp (-x ^ 2)

private def harmonicGaussianC (x : ℝ) : ℂ := (harmonicGaussian x : ℂ)

private theorem harmonic_gaussian_deriv_cast (n : ℕ) :
    iteratedDeriv n harmonicGaussianC = fun x => ((iteratedDeriv n harmonicGaussian x : ℝ) : ℂ) := by
  have hSmooth : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) harmonicGaussian := by
    change ContDiff ℝ _ (fun x : ℝ => Real.exp (-x ^ 2))
    fun_prop
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    funext x
    have hn : (n : WithTop ℕ∞) < (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)
    have hd := (hSmooth.differentiable_iteratedDeriv n hn x).hasDerivAt
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd
    exact h.deriv

private theorem harmonic_gaussian_deriv_integrable (n : ℕ) :
    Integrable (iteratedDeriv n harmonicGaussianC) := by
  rw [harmonic_gaussian_deriv_cast]
  apply Integrable.ofReal
  have h (x : ℝ) : iteratedDeriv n harmonicGaussian x =
      (-1 : ℝ) ^ n * (Polynomial.physHermite n x * Real.exp (-1 * x ^ 2)) := by
    rw [iteratedDeriv_eq_iterate]
    simpa [harmonicGaussian, mul_assoc] using Polynomial.deriv_gaussian_eq_physHermite_mul_gaussian n x
  change Integrable (fun x : ℝ => iteratedDeriv n harmonicGaussian x)
  simp only [h]
  exact (Polynomial.guassian_integrable_polynomial (b := 1) zero_lt_one
    (Polynomial.physHermite n)).const_mul _

private theorem harmonic_fourier_at_wave (f : ℝ → ℂ) (s : ℝ) :
    𝓕 f (-s / (2 * Real.pi)) =
      ∫ x : ℝ, Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) * f x := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have hArg : -2 * Real.pi * ((-s / (2 * Real.pi)) * x) = s * x := by
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [hArg, mul_comm ((s * x : ℝ) : ℂ) Complex.I]

private theorem harmonic_fourier_gaussian_at_wave (s : ℝ) :
    𝓕 harmonicGaussianC (-s / (2 * Real.pi)) =
      (Real.sqrt Real.pi : ℂ) * (Real.exp (-s ^ 2 / 4) : ℂ) := by
  rw [harmonic_fourier_at_wave]
  have hPhase (x : ℝ) : Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (s : ℂ) * (x : ℂ)) := by rw [Complex.ofReal_mul, mul_assoc]
  have hGauss (x : ℝ) : harmonicGaussianC x = Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2) := by
    simp [harmonicGaussianC, harmonicGaussian, Complex.ofReal_exp]
  simp_rw [hPhase, hGauss]
  rw [fourierIntegral_gaussian (b := (1 : ℂ)) (by norm_num)]
  have hPi : (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [hPi]
  norm_num [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow]

private def harmonicHermiteWave (s : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) *
    ((Polynomial.physHermite n x * harmonicGaussian x : ℝ) : ℂ)

private theorem harmonic_hermite_fourier (s : ℝ) (n : ℕ) :
    (∫ x : ℝ, harmonicHermiteWave s n x) =
      (Real.sqrt Real.pi : ℂ) * (Real.exp (-s ^ 2 / 4) : ℂ) * (Complex.I * (s : ℂ)) ^ n := by
  have hDiff : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) harmonicGaussianC := by
    have hReal : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) harmonicGaussian := by
      change ContDiff ℝ _ (fun x : ℝ => Real.exp (-x ^ 2))
      fun_prop
    exact Complex.ofRealCLM.contDiff.comp hReal
  have hTransform := congrFun
    (Real.fourier_iteratedDeriv hDiff (fun n _ => harmonic_gaussian_deriv_integrable n)
      (le_top : (n : ℕ∞) ≤ ⊤)) (-s / (2 * Real.pi))
  have hRodrigues (x : ℝ) :
      ((Polynomial.physHermite n x * harmonicGaussian x : ℝ) : ℂ) =
        (-1 : ℂ) ^ n * iteratedDeriv n harmonicGaussianC x := by
    rw [harmonic_gaussian_deriv_cast, iteratedDeriv_eq_iterate]
    change _ = (-1 : ℂ) ^ n * ((deriv^[n] (fun y : ℝ => Real.exp (-y ^ 2)) x : ℝ) : ℂ)
    rw [Polynomial.deriv_gaussian_eq_physHermite_mul_gaussian]
    have hSign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    simp only [harmonicGaussian, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, ← mul_assoc, hSign, one_mul]
  have hFactor :
      2 * (Real.pi : ℂ) * Complex.I * ((-s / (2 * Real.pi) : ℝ) : ℂ) = -(Complex.I * (s : ℂ)) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    <;> ring
  calc
    (∫ x : ℝ, harmonicHermiteWave s n x) =
        (-1 : ℂ) ^ n * 𝓕 (iteratedDeriv n harmonicGaussianC) (-s / (2 * Real.pi)) := by
      rw [harmonic_fourier_at_wave, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [harmonicHermiteWave, hRodrigues]
      ring
    _ = _ := by
      rw [hTransform]
      simp only [smul_eq_mul]
      rw [hFactor, harmonic_fourier_gaussian_at_wave, ← mul_assoc, ← mul_pow]
      simp
      ring

set_option maxHeartbeats 650000 in
/-- The exact signed-phase Hermite matrix element for any real wave number. -/
theorem harmonic_kick_form_factor (Q : HarmonicOscillator) (q : ℝ) (n : ℕ) :
    harmonicKickFormFactor Q q n =
      (Real.exp (-(harmonicKickScale Q q) / 2) : ℂ) *
        (Complex.I * ((q * Q.ξ : ℝ) : ℂ)) ^ n /
        (Real.sqrt (2 ^ n * (n.factorial : ℝ)) : ℂ) := by
  let ξ := Q.ξ
  let S := Real.sqrt (2 ^ n * (n.factorial : ℝ))
  let P := Real.sqrt Real.pi
  let C : ℂ := 1 / (S : ℂ) * (1 / ((P * ξ : ℝ) : ℂ))
  have hξ : 0 < ξ := Q.ξ_pos
  have hP : 0 < P := Real.sqrt_pos.2 Real.pi_pos
  have hS : 0 < S := by dsimp [S]; positivity
  have hRescale (x : ℝ) : q * x = (q * ξ) * (x / ξ) := by
    field_simp [hξ.ne']
    <;> ring
  have hSquare (x : ℝ) : -x ^ 2 / ξ ^ 2 = -(x / ξ) ^ 2 := by rw [div_pow, neg_div]
  have hIntegrand (x : ℝ) :
      starRingEnd ℂ (Q.eigenfunction n x) * harmonicKickWavefunction Q q x =
        C * harmonicHermiteWave (q * ξ) n (x / ξ) := by
    rw [Q.eigenfunction_conj, harmonicKickWavefunction]
    rw [show Q.eigenfunction n x *
        (Complex.exp (Complex.I * ((q * x : ℝ) : ℂ)) * Q.eigenfunction 0 x) =
        Complex.exp (Complex.I * ((q * x : ℝ) : ℂ)) *
          (Q.eigenfunction n x * Q.eigenfunction 0 x) by ring,
      Q.eigenfunction_mul, harmonicHermiteWave, hRescale]
    have hHz : Polynomial.physHermite 0 (x / Q.ξ) = (1 : ℝ) := by
      change (Polynomial.physHermite 0 : ℝ → ℝ) (x / Q.ξ) = 1
      rw [Polynomial.physHermite_zero_coe]
    have hSquare' : -x ^ 2 / Q.ξ ^ 2 = -(x / Q.ξ) ^ 2 := hSquare x
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Real.sqrt_one,
      Complex.ofReal_one, Complex.ofReal_mul, div_one, hHz, hSquare', C, P, S, ξ, harmonicGaussian]
    ring
  unfold harmonicKickFormFactor
  simp_rw [hIntegrand]
  rw [integral_const_mul, Measure.integral_comp_div _ ξ, abs_of_pos hξ, harmonic_hermite_fourier]
  change C * (ξ • ((P : ℂ) * (Real.exp (-((q * ξ) ^ 2) / 4) : ℂ) *
    (Complex.I * ((q * ξ : ℝ) : ℂ)) ^ n)) = _
  rw [Complex.real_smul]
  have hExp : -(q * ξ) ^ 2 / 4 = -(harmonicKickScale Q q) / 2 := by
    unfold harmonicKickScale
    dsimp [ξ]
    ring
  rw [hExp]
  change C * ((ξ : ℂ) * ((P : ℂ) * _ * _)) = _ / (S : ℂ)
  dsimp [C]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hS.ne', Complex.ofReal_ne_zero.mpr hP.ne',
    Complex.ofReal_ne_zero.mpr hξ.ne']
  <;> ring

private theorem harmonic_kick_probability_eq (Q : HarmonicOscillator) (q : ℝ) (n : ℕ) :
    harmonicKickProbability Q q n =
      Real.exp (-(harmonicKickScale Q q)) * (harmonicKickScale Q q) ^ n / n.factorial := by
  let s := q * Q.ξ
  let mean := harmonicKickScale Q q
  unfold harmonicKickProbability
  rw [harmonic_kick_form_factor, norm_div, norm_mul, norm_pow, norm_mul, norm_I, one_mul]
  change (‖(Real.exp (-mean / 2) : ℂ)‖ * ‖(s : ℂ)‖ ^ n /
      ‖(Real.sqrt (2 ^ n * (n.factorial : ℝ)) : ℂ)‖) ^ 2 = _
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [div_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt (by positivity),
    ← pow_mul, mul_comm n 2, pow_mul, sq_abs,
    ← Real.exp_natCast_mul]
  norm_num
  have hExp : 2 * (-mean / 2) = -mean := by ring
  rw [hExp]
  change Real.exp (-mean) * (s ^ 2) ^ n / (2 ^ n * (n.factorial : ℝ)) =
    Real.exp (-mean) * mean ^ n / n.factorial
  change Real.exp (-mean) * (s ^ 2) ^ n / (2 ^ n * (n.factorial : ℝ)) =
    Real.exp (-mean) * (s ^ 2 / 2) ^ n / n.factorial
  rw [div_pow]
  ring

private theorem harmonic_kick_energy_gap (Q : HarmonicOscillator) (n : ℕ) :
    Q.eigenValue n - Q.eigenValue 0 = (ℏ : ℝ) * Q.ω * (n : ℝ) := by
  simp only [HarmonicOscillator.eigenValue, Nat.cast_zero, zero_add]
  ring

private theorem harmonic_kick_recoil_scale (Q : HarmonicOscillator) (q : ℝ) :
    (ℏ : ℝ) * Q.ω * harmonicKickScale Q q = (ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m) := by
  rw [harmonicKickScale, mul_pow, Q.ξ_sq]
  field_simp [Q.m_ne_zero, Q.ω_ne_zero]
  <;> ring

/-- The complete spectral line weights are Poisson and the measure has unit mass and the
physical recoil energy as its first moment. -/
theorem harmonic_kick_response_f_sum (Q : HarmonicOscillator) (q : ℝ) :
    (∀ n : ℕ, harmonicKickProbability Q q n =
      Real.exp (-(harmonicKickScale Q q)) * (harmonicKickScale Q q) ^ n / n.factorial) ∧
    HasSum (harmonicKickProbability Q q) 1 ∧
    HasSum (fun n => (Q.eigenValue n - Q.eigenValue 0) * harmonicKickProbability Q q n)
      ((ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m)) ∧
    harmonicDensityResponse Q q Set.univ = 1 ∧
    (∫⁻ E, ENNReal.ofReal E ∂(harmonicDensityResponse Q q)) =
      ENNReal.ofReal ((ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m)) := by
  let mean := harmonicKickScale Q q
  let P := harmonicKickProbability Q q
  let E (n : ℕ) := Q.eigenValue n - Q.eigenValue 0
  have hP (n : ℕ) : 0 ≤ P n := sq_nonneg _
  have hE (n : ℕ) : 0 ≤ E n := by
    dsimp [E]
    rw [harmonic_kick_energy_gap]
    exact mul_nonneg (mul_nonneg ℏ_pos.le Q.hω.le) (Nat.cast_nonneg n)
  have hSum : HasSum P 1 := by
    have hWeights : P = fun n : ℕ => Real.exp (-mean) * mean ^ n / n.factorial :=
      funext (harmonic_kick_probability_eq Q q)
    rw [hWeights]
    exact Coelestis.VibrationRotation.poisson_hasSum mean
  have hN : HasSum (fun n : ℕ => (n : ℝ) * P n) mean := by
    simpa only [Nat.descFactorial_one, pow_one, P, mean, harmonic_kick_probability_eq] using
      Coelestis.VibrationRotation.poisson_factorialMoment mean 1
  have hSumE : HasSum (fun n => E n * P n) ((ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m)) := by
    have h := hN.mul_left ((ℏ : ℝ) * Q.ω)
    rw [harmonic_kick_recoil_scale Q q] at h
    simpa only [E, harmonic_kick_energy_gap, mul_assoc] using h
  refine ⟨harmonic_kick_probability_eq Q q, hSum, hSumE, ?_, ?_⟩
  · rw [harmonicDensityResponse, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    change ∑' n, ENNReal.ofReal (P n) = 1
    rw [← ENNReal.ofReal_tsum_of_nonneg hP hSum.summable, hSum.tsum_eq, ENNReal.ofReal_one]
  · rw [harmonicDensityResponse, lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    change ∑' n, ENNReal.ofReal (P n) * ENNReal.ofReal (E n) = _
    have hTerm (n : ℕ) : ENNReal.ofReal (P n) * ENNReal.ofReal (E n) =
        ENNReal.ofReal (E n * P n) := by rw [ENNReal.ofReal_mul (hE n), mul_comm]
    simp_rw [hTerm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hE n) (hP n)) hSumE.summable,
      hSumE.tsum_eq]

/-- After extracting the wave-number square, the one-quantum channel approaches dimensionless
dipole oscillator strength one. -/
theorem harmonic_kick_dipole_limit (Q : HarmonicOscillator) :
    Tendsto (fun q : ℝ => (2 * Q.m / (ℏ : ℝ) ^ 2) *
      (Q.eigenValue 1 - Q.eigenValue 0) * (harmonicKickProbability Q q 1 / q ^ 2))
      (𝓝[≠] 0) (𝓝 1) := by
  have hCont : Continuous (fun q : ℝ => Real.exp (-(harmonicKickScale Q q))) := by
    unfold harmonicKickScale
    fun_prop
  have hLimit : Tendsto (fun q : ℝ => Real.exp (-(harmonicKickScale Q q)))
      (𝓝[≠] 0) (𝓝 1) := by
    simpa [harmonicKickScale] using hCont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  refine hLimit.congr' ?_
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ q : ℝ in 𝓝[≠] 0, q ∈ ({0}ᶜ : Set ℝ))] with q hq
  have hq₀ : q ≠ 0 := hq
  rw [harmonic_kick_probability_eq, harmonic_kick_energy_gap]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, mul_one]
  have hNorm : (2 * Q.m / (ℏ : ℝ) ^ 2) * ((ℏ : ℝ) * Q.ω) *
      (harmonicKickScale Q q / q ^ 2) = 1 := by
    rw [harmonicKickScale, mul_pow, Q.ξ_sq]
    field_simp [Q.m_ne_zero, Q.ω_ne_zero, ℏ_ne_zero, hq₀]
    <;> ring
  calc
    _ = Real.exp (-(harmonicKickScale Q q)) * 1 := (mul_one _).symm
    _ = _ := by rw [← hNorm]; ring

end Coelestis.Spectroscopy
