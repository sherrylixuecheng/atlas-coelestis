import Coelestis.NuclearPhysics.BetheBlochSpectralDipole
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# NP-20 · Finite-momentum longitudinal Born response in a coordinate model

Each electron has a real position projected along a fixed direction on a finite configuration
space. The supplied vectors describe ground and excited channels in that coordinate basis.
Their off-diagonal overlaps vanish. The transition density is the actual matrix element of
the sum of the diagonal plane waves, with real wave number `s = |q|/ħ`. Expanding their phases
gives the same total Cartesian dipole used by the oscillator model.

The scalar unit-circle chord estimate bounds the amplitude remainder by the second absolute
transition moment times `|s|²`. A first-moment bound for both amplitudes gives a cubic error
for their squared form factors. With `Q = |q|²/(2m)`, this yields an integrable `1/√Q` majorant
for the longitudinal Rutherford-weighted difference. The stated bound retains each lower
recoil endpoint. These estimates apply to a fixed projected direction. Using this scalar model
for a full angular stopping integral requires a separate direction-independence or angular
reduction argument. The transverse current, hard-kernel accuracy and continuum channels are
outside this result. The plane-wave response and its dipole limit use the conventions in
<https://jila.colorado.edu/~ajsh/courses/astr5110_22/notes/collide.pdf>, §5.

Catalogue id: NP-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open scoped BigOperators Interval

/-- A projected real coordinate observable in the supplied energy-state basis. -/
noncomputable def betheCoordinatePosition {ι σ : Type*} [Fintype σ]
    (basis : σ → ι → ℂ) (x : σ → ℝ) : Matrix ι ι ℂ :=
  fun n g => ∑ a, (star (basis a n) * basis a g) * (x a : ℂ)

/-- Matrix element of the sum of the exact plane-wave density operators. -/
noncomputable def betheCoordinateDensity {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → ℝ) (n g : ι) (s : ℝ) : ℂ :=
  ∑ k, ∑ a, (star (basis a n) * basis a g) * Complex.exp (Complex.I * ((s * x k a : ℝ) : ℂ))

/-- Absolute transition moment from electron positions and the channel overlap coefficients. -/
noncomputable def betheCoordinateMoment {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → ℝ) (n g : ι) (p : ℕ) : ℝ :=
  ∑ k, ∑ a, ‖star (basis a n) * basis a g‖ * |x k a| ^ p

private theorem bethe_phase_remainder (y : ℝ) :
    ‖Complex.exp (Complex.I * (y : ℂ)) - 1 - Complex.I * (y : ℂ)‖ ≤ |y| ^ 2 := by
  let c : ℂ := Complex.I * (y : ℂ)
  let remainder := fun t : ℝ => Complex.exp (c * (t : ℂ)) - 1 - c * (t : ℂ)
  have hDeriv (t : ℝ) : HasDerivAt remainder ((Complex.exp (c * (t : ℂ)) - 1) * c) t := by
    have hLinear : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    convert (hLinear.cexp.sub_const 1).sub hLinear using 1 <;> simp only [sub_mul, one_mul, remainder]
  have hc : ‖c‖ = |y| := by simp [c, Real.norm_eq_abs]
  have hBound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖(Complex.exp (c * (t : ℂ)) - 1) * c‖ ≤ |y| ^ 2 := by
    have hPhase : c * (t : ℂ) = Complex.I * ((y * t : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← mul_assoc]
    have hChord : ‖Complex.exp (c * (t : ℂ)) - 1‖ ≤ |y| := by
      rw [hPhase]
      calc
        _ ≤ |y * t| := by
          simpa only [Real.norm_eq_abs] using
            (Real.norm_exp_I_mul_ofReal_sub_one_le (x := y * t))
        _ ≤ |y| := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact mul_le_of_le_one_right (abs_nonneg _) ht.2.le
    rw [norm_mul, hc, pow_two]
    exact mul_le_mul_of_nonneg_right hChord (abs_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hDeriv t).hasDerivWithinAt) hBound
  simpa [remainder, c] using h

private theorem bethe_density_subtract_constant {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → ℝ) (n g : ι) (s : ℝ)
    (hOrth : ∑ a, star (basis a n) * basis a g = 0) :
    betheCoordinateDensity basis x n g s =
      ∑ k, ∑ a, (star (basis a n) * basis a g) *
        (Complex.exp (Complex.I * ((s * x k a : ℝ) : ℂ)) - 1) := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hOrth, sub_zero, betheCoordinateDensity]

private theorem bethe_linear_density_sum {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → ℝ) (n g : ι) (s : ℝ) :
    (s : ℂ) * Complex.I * (∑ k, betheCoordinatePosition basis (x k)) n g =
      ∑ k, ∑ a, (star (basis a n) * basis a g) * (Complex.I * ((s * x k a : ℝ) : ℂ)) := by
  simp only [Matrix.sum_apply, betheCoordinatePosition, Finset.mul_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem bethe_coordinate_sum_norm_bound {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → ℝ) (n g : ι) (p : ℕ) (C : ℝ) (f : κ → σ → ℂ)
    (hBound : ∀ k a, ‖f k a‖ ≤ C * |x k a| ^ p) :
    ‖∑ k, ∑ a, (star (basis a n) * basis a g) * f k a‖ ≤
      C * betheCoordinateMoment basis x n g p := by
  unfold betheCoordinateMoment
  simp only [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hBound k a) (norm_nonneg _)

/-- Off-diagonal plane-wave amplitude has the total position matrix element as its linear term. -/
theorem bethe_coordinate_density_sub_dipole_bound {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → ℝ) (n g : ι) (s : ℝ)
    (hOrth : ∑ a, star (basis a n) * basis a g = 0) :
    let D : Matrix ι ι ℂ := ∑ k, betheCoordinatePosition basis (x k)
    ‖betheCoordinateDensity basis x n g s - (s : ℂ) * Complex.I * D n g‖ ≤
      |s| ^ 2 * betheCoordinateMoment basis x n g 2 := by
  intro D
  rw [bethe_density_subtract_constant basis x n g s hOrth]
  change ‖_ - (s : ℂ) * Complex.I *
    (∑ k, betheCoordinatePosition basis (x k)) n g‖ ≤ _
  rw [bethe_linear_density_sum, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  apply bethe_coordinate_sum_norm_bound basis x n g 2 (|s| ^ 2)
  intro k a
  simpa only [abs_mul, mul_pow] using bethe_phase_remainder (s * x k a)

/-- The per-electron squared form factor differs from its dipole value by a cubic error. -/
theorem bethe_coordinate_form_sq_sub_dipole_bound {ι κ σ : Type*}
    [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → ℝ) (n g : ι) (mass ħ Q : ℝ)
    (hOrth : ∑ a, star (basis a n) * basis a g = 0) :
    let s := Real.sqrt (2 * mass * Q) / ħ
    let D : Matrix ι ι ℂ := ∑ k, betheCoordinatePosition basis (x k)
    |Complex.normSq (betheCoordinateDensity basis x n g s) / (Fintype.card κ : ℝ) -
        betheDipoleFormSq mass ħ (Fintype.card κ) (D n g) Q| ≤
      2 * |s| ^ 3 * betheCoordinateMoment basis x n g 1 *
        betheCoordinateMoment basis x n g 2 / (Fintype.card κ : ℝ) := by
  intro s D
  let exactAmp := betheCoordinateDensity basis x n g s
  let linearAmp := (s : ℂ) * Complex.I * D n g
  have hExact : ‖exactAmp‖ ≤ |s| * betheCoordinateMoment basis x n g 1 := by
    unfold exactAmp
    rw [bethe_density_subtract_constant basis x n g s hOrth]
    apply bethe_coordinate_sum_norm_bound basis x n g 1 |s|
    intro k a
    simpa only [Real.norm_eq_abs, abs_mul, pow_one] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s * x k a))
  have hLinear : ‖linearAmp‖ ≤ |s| * betheCoordinateMoment basis x n g 1 := by
    unfold linearAmp D
    rw [bethe_linear_density_sum]
    apply bethe_coordinate_sum_norm_bound basis x n g 1 |s|
    intro k a
    simp [Real.norm_eq_abs, abs_mul]
  have hDiff : ‖exactAmp - linearAmp‖ ≤ |s| ^ 2 * betheCoordinateMoment basis x n g 2 :=
    bethe_coordinate_density_sub_dipole_bound basis x n g s hOrth
  change |Complex.normSq exactAmp / (Fintype.card κ : ℝ) -
    Complex.normSq linearAmp / (Fintype.card κ : ℝ)| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (Fintype.card κ : ℝ) by positivity),
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hAdd : ‖exactAmp‖ + ‖linearAmp‖ ≤ 2 * (|s| * betheCoordinateMoment basis x n g 1) := by
    linarith
  calc
    |‖exactAmp‖ ^ 2 - ‖linearAmp‖ ^ 2| =
        |‖exactAmp‖ - ‖linearAmp‖| * (‖exactAmp‖ + ‖linearAmp‖) := by
      rw [show ‖exactAmp‖ ^ 2 - ‖linearAmp‖ ^ 2 =
        (‖exactAmp‖ - ‖linearAmp‖) * (‖exactAmp‖ + ‖linearAmp‖) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖exactAmp‖ + ‖linearAmp‖)]
    _ ≤ (|s| ^ 2 * betheCoordinateMoment basis x n g 2) *
        (2 * (|s| * betheCoordinateMoment basis x n g 1)) :=
      mul_le_mul ((abs_norm_sub_norm_le exactAmp linearAmp).trans hDiff) hAdd
        (by positivity) ((norm_nonneg _).trans hDiff)
    _ = _ := by ring

/-- In the existing longitudinal Born integral the exact density differs from its dipole
approximation by at most the integrated first- and second-moment estimate. -/
theorem bethe_coordinate_soft_loss_sub_dipole_bound {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [Nonempty κ]
    (basis : σ → ι → ℂ) (x : κ → σ → ℝ) (g : ι)
    (energy qMin : {n : ι // n ≠ g} → ℝ) (prefactor mass ħ cutoff : ℝ)
    (hOrth : ∀ n : {n : ι // n ≠ g}, ∑ a, star (basis a n) * basis a g = 0)
    (hEnergy : ∀ n, 0 ≤ energy n) (hMin : ∀ n, 0 < qMin n)
    (hRange : ∀ n, qMin n ≤ cutoff) (hMass : 0 < mass) (hPlanck : 0 < ħ)
    (hPrefactor : 0 ≤ prefactor) :
    let D : Matrix ι ι ℂ := ∑ k, betheCoordinatePosition basis (x k)
    let exactForm := fun (n : {n : ι // n ≠ g}) Q =>
      Complex.normSq (betheCoordinateDensity basis x n g (Real.sqrt (2 * mass * Q) / ħ)) /
        (Fintype.card κ : ℝ)
    let dipoleForm := fun (n : {n : ι // n ≠ g}) Q =>
      betheDipoleFormSq mass ħ (Fintype.card κ) (D n g) Q
    |betheBornSoftLoss prefactor cutoff energy qMin exactForm -
        betheBornSoftLoss prefactor cutoff energy qMin dipoleForm| ≤
      ∑ n, energy n *
        (prefactor * (Real.sqrt (2 * mass) / ħ) ^ 3 *
          betheCoordinateMoment basis x n g 1 * betheCoordinateMoment basis x n g 2 /
          (Fintype.card κ : ℝ) * (2 * (Real.sqrt cutoff - Real.sqrt (qMin n)))) := by
  intro D exactForm dipoleForm
  let exactKernel := fun n Q => prefactor / 2 * exactForm n Q / Q ^ 2
  let dipoleKernel := fun n Q => prefactor / 2 * dipoleForm n Q / Q ^ 2
  let C := fun n : {n : ι // n ≠ g} =>
    prefactor * (Real.sqrt (2 * mass) / ħ) ^ 3 *
      betheCoordinateMoment basis x n g 1 * betheCoordinateMoment basis x n g 2 /
        (Fintype.card κ : ℝ)
  have hExactCont (n : {n : ι // n ≠ g}) : Continuous (exactForm n) := by
    have hDensity : Continuous (fun Q : ℝ =>
        betheCoordinateDensity basis x n g (Real.sqrt (2 * mass * Q) / ħ)) := by
      unfold betheCoordinateDensity
      apply continuous_finsetSum _
      intro k _
      apply continuous_finsetSum _
      intro a _
      fun_prop
    unfold exactForm
    exact (Complex.continuous_normSq.comp hDensity).div_const _
  have hDipoleCont (n : {n : ι // n ≠ g}) : Continuous (dipoleForm n) := by
    unfold dipoleForm betheDipoleFormSq
    apply Continuous.div_const
    apply Complex.continuous_normSq.comp
    fun_prop
  have hChannel (n : {n : ι // n ≠ g}) :
      |(∫ Q in qMin n..cutoff, exactKernel n Q) -
          (∫ Q in qMin n..cutoff, dipoleKernel n Q)| ≤
        C n * (2 * (Real.sqrt cutoff - Real.sqrt (qMin n))) := by
    have hPos (Q : ℝ) (hQ : Q ∈ Set.uIcc (qMin n) cutoff) : 0 < Q := by
      rw [Set.uIcc_of_le (hRange n)] at hQ
      exact (hMin n).trans_le hQ.1
    have hIntExact : IntervalIntegrable (exactKernel n) MeasureTheory.volume (qMin n) cutoff := by
      apply ContinuousOn.intervalIntegrable
      exact (continuous_const.mul (hExactCont n)).continuousOn.div
        (continuous_id.pow 2).continuousOn (fun Q hQ => pow_ne_zero 2 (hPos Q hQ).ne')
    have hIntDipole : IntervalIntegrable (dipoleKernel n) MeasureTheory.volume (qMin n) cutoff := by
      apply ContinuousOn.intervalIntegrable
      exact (continuous_const.mul (hDipoleCont n)).continuousOn.div
        (continuous_id.pow 2).continuousOn (fun Q hQ => pow_ne_zero 2 (hPos Q hQ).ne')
    have hIntComparison : IntervalIntegrable (fun Q => C n / Real.sqrt Q)
        MeasureTheory.volume (qMin n) cutoff :=
      ContinuousOn.intervalIntegrable <| continuousOn_const.div Real.continuous_sqrt.continuousOn
        (fun Q hQ => (Real.sqrt_pos.2 (hPos Q hQ)).ne')
    have hMajor (Q : ℝ) (hQ : Q ∈ Set.Ioc (qMin n) cutoff) :
        ‖exactKernel n Q - dipoleKernel n Q‖ ≤ C n / Real.sqrt Q := by
      have hQpos := (hMin n).trans hQ.1
      have hSqrt := Real.sqrt_pos.2 hQpos
      have hPhase :
          |Real.sqrt (2 * mass * Q) / ħ| = (Real.sqrt (2 * mass) / ħ) * Real.sqrt Q := by
        rw [abs_of_nonneg (by positivity), Real.sqrt_mul (by positivity : 0 ≤ 2 * mass)]
        ring
      have hForm := bethe_coordinate_form_sq_sub_dipole_bound basis x n g mass ħ Q (hOrth n)
      change |exactForm n Q - dipoleForm n Q| ≤ _ at hForm
      rw [hPhase] at hForm
      have hRewrite : exactKernel n Q - dipoleKernel n Q =
          prefactor / 2 * (exactForm n Q - dipoleForm n Q) / Q ^ 2 := by
        unfold exactKernel dipoleKernel
        ring
      rw [Real.norm_eq_abs, hRewrite, abs_div, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ prefactor / 2),
        abs_of_nonneg (sq_nonneg Q)]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hForm (by positivity : 0 ≤ prefactor / 2))
        (sq_nonneg Q)).trans_eq ?_
      unfold C
      have hDenom : Q ^ 2 = (Real.sqrt Q) ^ 4 := calc
        Q ^ 2 = ((Real.sqrt Q) ^ 2) ^ 2 := by rw [Real.sq_sqrt hQpos.le]
        _ = _ := by ring
      rw [hDenom]
      field_simp [hSqrt.ne', hPlanck.ne',
        (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card κ ≠ 0) :
          (Fintype.card κ : ℝ) ≠ 0)] <;> ring
    have hIntegral : (∫ Q in qMin n..cutoff, C n / Real.sqrt Q) =
        C n * (2 * (Real.sqrt cutoff - Real.sqrt (qMin n))) := by
      have hDerivative (Q : ℝ) (hQ : Q ∈ Set.uIcc (qMin n) cutoff) :
          HasDerivAt (fun t : ℝ => (2 * C n) * Real.sqrt t) (C n / Real.sqrt Q) Q := by
        convert (Real.hasDerivAt_sqrt (hPos Q hQ).ne').const_mul (2 * C n) using 1
        field_simp [(Real.sqrt_pos.2 (hPos Q hQ)).ne'] <;> ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDerivative hIntComparison]
      ring
    rw [← intervalIntegral.integral_sub hIntExact hIntDipole, ← Real.norm_eq_abs, ← hIntegral]
    exact intervalIntegral.norm_integral_le_of_norm_le (hRange n)
      (Filter.Eventually.of_forall hMajor) hIntComparison
  unfold betheBornSoftLoss
  change |(∑ n, energy n * ∫ Q in qMin n..cutoff, exactKernel n Q) -
    (∑ n, energy n * ∫ Q in qMin n..cutoff, dipoleKernel n Q)| ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hEnergy n)]
  exact mul_le_mul_of_nonneg_left (hChannel n) (hEnergy n)

end Coelestis.NuclearPhysics
