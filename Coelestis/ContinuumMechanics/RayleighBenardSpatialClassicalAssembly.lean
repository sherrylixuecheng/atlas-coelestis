import Coelestis.ContinuumMechanics.RayleighBenardSpatialSmoothingAssembly
import Coelestis.ContinuumMechanics.RayleighBenardSpatialPressureAssembly
import Coelestis.ContinuumMechanics.RayleighBenardSpatialParityAssembly

/-!
# FL-20 · Pointwise periodic Rayleigh–Bénard evolution

The full three-dimensional periodic Cartesian evolution is synthesized as
a Fourier series for positive time. In the modal kinetic and thermal
energy, pressure work cancels by incompressibility. The diffusion estimate
bounds the actual Fourier coefficients uniformly on positive-time strips.
These bounds justify the derivatives of the series and give the pointwise
momentum, heat, divergence and pressure equations. Vertical parity gives
impermeability, free slip and fixed temperature on both physical plates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate lp
namespace Coelestis.ContinuumMechanics

local notation "SpatialVolume" => Measure.pi
  (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ)))
local notation "SpatialLayer" => Lp ℂ 2 SpatialVolume

/-- Physical coordinate derivative on the reflected product torus. -/
noncomputable def rayleighSpatialDerivative (a b : ℝ) (f : UnitAddTorus (Fin 3) → ℂ)
    (x : UnitAddTorus (Fin 3)) (i : Fin 3) : ℂ :=
  deriv (fun r => f (rayleighSpatialShift a b x i r)) 0

/-- Physical Laplacian on the reflected product torus. -/
noncomputable def rayleighSpatialLaplacian (a b : ℝ) (f : UnitAddTorus (Fin 3) → ℂ)
    (x : UnitAddTorus (Fin 3)) : ℂ :=
  ∑ i : Fin 3, deriv (deriv fun r => f (rayleighSpatialShift a b x i r)) 0

/-- Pointwise linear momentum, heat, incompressibility, and pressure Poisson
on the doubled three-dimensional layer, in physical coordinate units. -/
def RayleighSpatialPointwiseEquations (a b Pr Ra : ℝ)
    (u v w θ p : ℝ → UnitAddTorus (Fin 3) → ℂ) : Prop :=
  ∀ t > 0, ∀ x : UnitAddTorus (Fin 3),
    let D := fun F i => rayleighSpatialDerivative a b (F t) x i
    let L := fun F => rayleighSpatialLaplacian a b (F t) x
    HasDerivAt (fun r => u r x) (-D p 0 + (Pr : ℂ) * L u) t ∧
    HasDerivAt (fun r => v r x) (-D p 1 + (Pr : ℂ) * L v) t ∧
    HasDerivAt (fun r => w r x) (-D p 2 + (Pr : ℂ) * L w + ((Pr * Ra : ℝ) : ℂ) * θ t x) t ∧
    HasDerivAt (fun r => θ r x) (w t x + L θ) t ∧
    D u 0 + D v 1 + D w 2 = 0 ∧ L p = ((Pr * Ra : ℝ) : ℂ) * D θ 2

/-- A real pointwise representative of the exact periodic L² field, with
two derivatives along each physical coordinate line. -/
def RayleighSpatialClassicalSlice (a b : ℝ) (f : SpatialLayer)
    (F : UnitAddTorus (Fin 3) → ℂ) : Prop :=
  (∃ g : C(UnitAddTorus (Fin 3), ℂ), (g : UnitAddTorus (Fin 3) → ℂ) = F ∧
    g.toLp 2 SpatialVolume ℂ = f) ∧
  (∀ x, (F x).im = 0) ∧
  ∀ (x : UnitAddTorus (Fin 3)) (i : Fin 3),
    DifferentiableAt ℝ (fun r => F (rayleighSpatialShift a b x i r)) 0 ∧
    DifferentiableAt ℝ (deriv fun r => F (rayleighSpatialShift a b x i r)) 0

/-- Stress-free velocity and fixed temperature on both physical plates. -/
def RayleighSpatialPointwisePlateTraces
    (u v w θ : UnitAddTorus (Fin 3) → ℂ) : Prop :=
  ∀ (x : UnitAddTorus (Fin 3)) (z : ℝ), z = 0 ∨ z = 1 →
    (w (rayleighTorusVerticalLine x z)).re = 0 ∧
    (θ (rayleighTorusVerticalLine x z)).re = 0 ∧
    deriv (fun r => (u (rayleighTorusVerticalLine x r)).re) z = 0 ∧
    deriv (fun r => (v (rayleighTorusVerticalLine x r)).re) z = 0

/-- Joint continuity in positive time and space of a field and its pure
first and second physical coordinate derivatives. -/
def RayleighSpatialJointRegularity (a b : ℝ) (F : ℝ → UnitAddTorus (Fin 3) → ℂ) : Prop :=
  ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 3) => F p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
  ∀ i : Fin 3,
    ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 3) => rayleighSpatialDerivative a b (F p.1) p.2 i)
      (Set.Ioi 0 ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 3) =>
      deriv (deriv fun r => F p.1 (rayleighSpatialShift a b p.2 i r)) 0)
      (Set.Ioi 0 ×ˢ Set.univ)

/-- Time derivatives of the four evolving fields are jointly continuous
at strictly positive times. -/
def RayleighSpatialJointTimeRegularity
    (F G H S : ℝ → UnitAddTorus (Fin 3) → ℂ) : Prop :=
  let A := Set.Ioi (0:ℝ) ×ˢ (Set.univ : Set (UnitAddTorus (Fin 3)))
  let T := fun (u : ℝ → UnitAddTorus (Fin 3) → ℂ) (p : ℝ × UnitAddTorus (Fin 3)) =>
    deriv (fun t => u t p.2) p.1
  ContinuousOn (T F) A ∧ ContinuousOn (T G) A ∧ ContinuousOn (T H) A ∧ ContinuousOn (T S) A

local notation "SpectralCurve" => (Fin 3 → ℤ) → ℝ → ℂ

private theorem hasDerivAt_norm_sq {f : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (h : HasDerivAt f d t) :
    HasDerivAt (fun r => ‖f r‖ ^ 2) (2 * (d * conj (f t)).re) t := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have he : (fun r => ‖f r‖ ^ 2) = (fun r => (f r).re ^ 2 + (f r).im ^ 2) := by
    funext r
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [he]
  refine ((hr.pow 2).add (hi.pow 2)).congr_deriv ?_
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem rayleigh_cartesian_gaussian_energy (x y z Pr Ra : ℝ) (hPr : 0 < Pr)
    (U V W T P : ℝ → ℂ)
    (hDiv : ∀ t ≥ 0, (x : ℂ) * U t + (y : ℂ) * V t + (z : ℂ) * W t = 0)
    (hMode : ∀ t, let q := x ^ 2 + y ^ 2 + z ^ 2
      HasDerivAt U (-(Complex.I * (x : ℂ)) * P t - ((Pr * q : ℝ) : ℂ) * U t) t ∧
      HasDerivAt V (-(Complex.I * (y : ℂ)) * P t - ((Pr * q : ℝ) : ℂ) * V t) t ∧
      HasDerivAt W (-(Complex.I * (z : ℂ)) * P t - ((Pr * q : ℝ) : ℂ) * W t +
        ((Pr * Ra : ℝ) : ℂ) * T t) t ∧
      HasDerivAt T (W t - (q : ℂ) * T t) t) :
    let q := x ^ 2 + y ^ 2 + z ^ 2
    let E := fun t : ℝ => ‖U t‖ ^ 2 + ‖V t‖ ^ 2 + ‖W t‖ ^ 2 + ‖T t‖ ^ 2
    ∀ t ≥ 0, E t ≤ E 0 * Real.exp ((|Pr * Ra + 1| - 2 * min Pr 1 * q) * t) := by
  let q := x ^ 2 + y ^ 2 + z ^ 2
  let E := fun t : ℝ => ‖U t‖ ^ 2 + ‖V t‖ ^ 2 + ‖W t‖ ^ 2 + ‖T t‖ ^ 2
  let D := fun t : ℝ => -2 * Pr * q * (‖U t‖ ^ 2 + ‖V t‖ ^ 2 + ‖W t‖ ^ 2) -
    2 * q * ‖T t‖ ^ 2 + 2 * (Pr * Ra + 1) * ((T t).re * (W t).re + (T t).im * (W t).im)
  have hD (t : ℝ) (ht : 0 ≤ t) : HasDerivAt E (D t) t := by
    obtain ⟨hu, hv, hw, hT⟩ := hMode t
    refine ((((hasDerivAt_norm_sq hu).add (hasDerivAt_norm_sq hv)).add
      (hasDerivAt_norm_sq hw)).add (hasDerivAt_norm_sq hT)).congr_deriv ?_
    have hdivR := congrArg Complex.re (hDiv t ht)
    have hdivI := congrArg Complex.im (hDiv t ht)
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, Complex.zero_im, zero_mul, mul_zero, zero_add,
      add_zero, sub_zero] at hdivR hdivI
    dsimp only [D]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, one_mul, mul_one, neg_zero]
    linear_combination 2 * (P t).im * hdivR - 2 * (P t).re * hdivI
  have hCont : Continuous E := by
    have hU : Continuous U := continuous_iff_continuousAt.mpr fun t => (hMode t).1.continuousAt
    have hV : Continuous V := continuous_iff_continuousAt.mpr fun t => (hMode t).2.1.continuousAt
    have hW : Continuous W := continuous_iff_continuousAt.mpr fun t => (hMode t).2.2.1.continuousAt
    have hT : Continuous T := continuous_iff_continuousAt.mpr fun t => (hMode t).2.2.2.continuousAt
    dsimp only [E]
    fun_prop
  have hBound : ∀ t > 0, D t ≤ -(2 * min Pr 1 * q - |Pr * Ra + 1|) * E t := by
    intro t _
    have hq : 0 ≤ q := by dsimp only [q]; positivity
    have hCross (a b : ℝ) : 2 * (Pr * Ra + 1) * (a * b) ≤ |Pr * Ra + 1| * (a ^ 2 + b ^ 2) := by
      calc
        _ ≤ |2 * (Pr * Ra + 1) * (a * b)| := le_abs_self _
        _ = |Pr * Ra + 1| * (2 * |a| * |b|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]) (abs_nonneg _)
    have hVel := mul_le_mul_of_nonneg_right (min_le_left Pr 1)
      (show 0 ≤ 2 * q * (‖U t‖ ^ 2 + ‖V t‖ ^ 2 + ‖W t‖ ^ 2) by positivity)
    have hTherm := mul_le_mul_of_nonneg_right (min_le_right Pr 1)
      (show 0 ≤ 2 * q * ‖T t‖ ^ 2 by positivity)
    have hExtra : 0 ≤ |Pr * Ra + 1| * (‖U t‖ ^ 2 + ‖V t‖ ^ 2) := by positivity
    simp only [D, E, Complex.sq_norm, Complex.normSq_apply] at hVel hTherm hExtra ⊢
    nlinarith only [hVel, hTherm, hExtra, hCross (T t).re (W t).re, hCross (T t).im (W t).im]
  change ∀ t ≥ 0, E t ≤ E 0 * Real.exp ((|Pr * Ra + 1| - 2 * min Pr 1 * q) * t)
  intro t ht
  simpa only [neg_sub] using decay_of_deriv_le E D (2 * min Pr 1 * q - |Pr * Ra + 1|)
    hCont (fun r hr => hD r hr.le) hBound t ht

private noncomputable def modeSquare (step₁ step₂ : ℝ) (j : Fin 3 → ℤ) : ℝ :=
  let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
  x ^ 2 + y ^ 2 + z ^ 2

private noncomputable def angular (step₁ step₂ : ℝ) (i : Fin 3) (j : Fin 3 → ℤ) : ℝ :=
  (![step₁, step₂, Real.pi] : Fin 3 → ℝ) i * (j i : ℝ)

@[simp] private theorem angular_zero (a b : ℝ) (j : Fin 3 → ℤ) :
    angular a b 0 j = a * (j 0 : ℝ) := rfl

@[simp] private theorem angular_one (a b : ℝ) (j : Fin 3 → ℤ) :
    angular a b 1 j = b * (j 1 : ℝ) := rfl

@[simp] private theorem angular_two (a b : ℝ) (j : Fin 3 → ℤ) :
    angular a b 2 j = Real.pi * (j 2 : ℝ) := rfl

private theorem angular_square_le (a b : ℝ) (i : Fin 3) (j : Fin 3 → ℤ) :
    |angular a b i j| ^ 2 ≤ modeSquare a b j := by
  let x := a * (j 0 : ℝ)
  let y := b * (j 1 : ℝ)
  let z := Real.pi * (j 2 : ℝ)
  fin_cases i
  · change |x| ^ 2 ≤ x ^ 2 + y ^ 2 + z ^ 2
    rw [sq_abs]
    linarith [sq_nonneg y, sq_nonneg z]
  · change |y| ^ 2 ≤ x ^ 2 + y ^ 2 + z ^ 2
    rw [sq_abs]
    linarith [sq_nonneg x, sq_nonneg z]
  · change |z| ^ 2 ≤ x ^ 2 + y ^ 2 + z ^ 2
    rw [sq_abs]
    linarith [sq_nonneg x, sq_nonneg y]

private theorem angular_abs_le (step₁ step₂ : ℝ) (i : Fin 3) (j : Fin 3 → ℤ) :
    |angular step₁ step₂ i j| ≤ 1 + modeSquare step₁ step₂ j := by
  have h := angular_square_le step₁ step₂ i j
  nlinarith [sq_nonneg (|angular step₁ step₂ i j| - 1 / 2)]

private theorem quadratic_gaussian (τ q : ℝ) (hτ : 0 < τ) (hq : 0 ≤ q) :
    (1 + q) * Real.exp (-τ * q) ≤ (1 + 2 / τ) * Real.exp (-(τ / 2) * q) := by
  have hExp : 1 + (τ / 2) * q ≤ Real.exp ((τ / 2) * q) := by
    simpa only [add_comm] using Real.add_one_le_exp ((τ / 2) * q)
  have ha : 1 + q ≤ (1 + 2 / τ) * (1 + (τ / 2) * q) := by
    field_simp [hτ.ne']
    nlinarith [mul_nonneg hq (sq_nonneg τ)]
  have hb : 1 + q ≤ (1 + 2 / τ) * Real.exp ((τ / 2) * q) :=
    ha.trans (mul_le_mul_of_nonneg_left hExp (by positivity))
  calc
    _ ≤ ((1 + 2 / τ) * Real.exp ((τ / 2) * q)) * Real.exp (-τ * q) :=
      mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem modeGaussian_summable (step₁ step₂ τ : ℝ)
    (h₁ : 0 < step₁) (h₂ : 0 < step₂) (hτ : 0 < τ) (M : ℝ) :
    Summable (fun j : Fin 3 → ℤ => M * Real.exp (-τ * modeSquare step₁ step₂ j)) := by
  simpa only [modeSquare, rayleighSpatialWavenumbers, pow_zero, one_mul] using
    (rayleigh_spatial_gaussian_weight step₁ step₂ τ h₁ h₂ hτ 0 0 0).mul_left M

private theorem modeGaussian_poly_summable (step₁ step₂ τ M : ℝ)
    (h₁ : 0 < step₁) (h₂ : 0 < step₂) (hτ : 0 < τ) (hM : 0 ≤ M) :
    Summable (fun j : Fin 3 → ℤ =>
      M * (1 + modeSquare step₁ step₂ j) * Real.exp (-τ * modeSquare step₁ step₂ j)) := by
  refine (modeGaussian_summable step₁ step₂ (τ / 2) h₁ h₂ (half_pos hτ) (M * (1 + 2 / τ))).of_nonneg_of_le
    (fun j => by simp only [modeSquare, rayleighSpatialWavenumbers]; positivity) ?_
  intro j
  have hq : 0 ≤ modeSquare step₁ step₂ j := by simp only [modeSquare, rayleighSpatialWavenumbers]; positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (quadratic_gaussian τ _ hτ hq) hM

private theorem norm_mFourier_apply (j : Fin 3 → ℤ) (x : UnitAddTorus (Fin 3)) : ‖mFourier j x‖ = 1 := by
  change ‖∏ k : Fin 3, AddCircle.fourier (j k) (x k)‖ = 1
  simp only [norm_prod, AddCircle.fourier_apply, Circle.norm_coe, Finset.prod_const_one]

private noncomputable def series (C : (Fin 3 → ℤ) → ℂ) (x : UnitAddTorus (Fin 3)) :=
  ∑' j, C j * mFourier j x

private theorem series_hasSum (C : (Fin 3 → ℤ) → ℂ) (hC : Summable fun j => ‖C j‖)
    (x : UnitAddTorus (Fin 3)) :
    HasSum (fun j => C j * mFourier j x) (series C x) :=
  (Summable.of_norm_bounded hC fun j => by simp only [norm_mul, norm_mFourier_apply, mul_one, le_rfl]).hasSum

private theorem spatialShift_verticalLine (a b : ℝ) (x : UnitAddTorus (Fin 3)) (z r : ℝ) :
    rayleighSpatialShift a b (rayleighTorusVerticalLine x z) 2 r =
      rayleighTorusVerticalLine x (z + r) := by
  funext i
  have h : Real.pi * r / (2 * Real.pi) = r / 2 := by
    field_simp [Real.pi_ne_zero]
  by_cases hi : i = 2
  · subst i
    simp [rayleighSpatialShift, rayleighTorusVerticalLine, h, add_div, AddCircle.coe_add]
  · simp [rayleighSpatialShift, rayleighTorusVerticalLine, hi, Function.update_of_ne, Pi.single_eq_of_ne]

private noncomputable def partialSymbol (a b : ℝ) (i : Fin 3) (C : (Fin 3 → ℤ) → ℂ)
    (j : Fin 3 → ℤ) : ℂ := (angular a b i j : ℂ) * Complex.I * C j

private noncomputable def laplaceSymbol (a b : ℝ) (C : (Fin 3 → ℤ) → ℂ)
    (j : Fin 3 → ℤ) : ℂ := -(modeSquare a b j : ℂ) * C j

private theorem smooth_series_spatial (a b τ M : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (hM : 0 ≤ M)
    (C : (Fin 3 → ℤ) → ℂ)
    (h : ∀ j, ‖C j‖ ≤ M * Real.exp (-τ * modeSquare a b j)) :
    (Summable fun j => ‖C j‖) ∧
    (∀ i : Fin 3, Summable fun j => ‖partialSymbol a b i C j‖) ∧
    (Summable fun j => ‖laplaceSymbol a b C j‖) ∧
    ∀ (x : UnitAddTorus (Fin 3)) (i : Fin 3),
      HasDerivAt (fun r => series C (rayleighSpatialShift a b x i r)) (series (partialSymbol a b i C) x) 0 ∧
      HasDerivAt (deriv fun r => series C (rayleighSpatialShift a b x i r))
        (series (fun j => -(angular a b i j : ℂ)^2 * C j) x) 0 := by
  have h₀ : Summable fun j => ‖C j‖ :=
    (modeGaussian_summable a b τ ha hb hτ M).of_nonneg_of_le (fun _ => norm_nonneg _) h
  have hm := modeGaussian_poly_summable a b τ M ha hb hτ hM
  have hWeighted (r : (Fin 3 → ℤ) → ℝ) (hr₀ : ∀ j, 0 ≤ r j)
      (hr₁ : ∀ j, r j ≤ 1 + modeSquare a b j) :
      Summable (fun j => r j * ‖C j‖) := by
    refine hm.of_nonneg_of_le (fun j => mul_nonneg (hr₀ j) (norm_nonneg _)) fun j => ?_
    simpa only [mul_assoc, mul_left_comm] using mul_le_mul (hr₁ j) (h j) (norm_nonneg _)
      (le_trans (hr₀ j) (hr₁ j))
  have h₁ (i : Fin 3) := hWeighted (fun j => |angular a b i j|) (fun j => abs_nonneg _) (angular_abs_le a b i)
  have h₂ (i : Fin 3) := hWeighted (fun j => |angular a b i j| ^ 2) (fun j => sq_nonneg _)
    (fun j => (angular_square_le a b i j).trans (le_add_of_nonneg_left zero_le_one))
  have hq (j : Fin 3 → ℤ) : 0 ≤ modeSquare a b j := by
    simp only [modeSquare, rayleighSpatialWavenumbers]
    positivity
  refine ⟨h₀, fun i => ?_, ?_, fun x i => ?_⟩
  · simpa only [partialSymbol, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]
      using h₁ i
  · have hz := hWeighted (modeSquare a b) hq (fun j => le_add_of_nonneg_left zero_le_one)
    simpa only [laplaceSymbol, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hq _)]
      using hz
  · have hd := rayleigh_spatial_fourier_line_derivatives a b (series C) C (fun _ => rfl) x i h₀
      (h₁ i) (h₂ i)
    refine ⟨hd.1.congr_deriv ?_, hd.2.congr_deriv ?_⟩
    · exact tsum_congr fun j => by simp only [partialSymbol, angular, mul_assoc]
    · exact tsum_congr fun j => by simp only [angular, mul_assoc]

private theorem smooth_series_laplace (a b τ M : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (hM : 0 ≤ M)
    (C : (Fin 3 → ℤ) → ℂ)
    (h : ∀ j, ‖C j‖ ≤ M * Real.exp (-τ * modeSquare a b j))
    (x : UnitAddTorus (Fin 3)) :
    rayleighSpatialLaplacian a b (series C) x = series (laplaceSymbol a b C) x := by
  obtain ⟨_, _, _, hDeriv⟩ := smooth_series_spatial a b τ M ha hb hτ hM C h
  let D := fun (i : Fin 3) (j : Fin 3 → ℤ) => (-(angular a b i j : ℂ)^2 * C j) * mFourier j x
  have hJet (i : Fin 3) :
      deriv (deriv fun r => series C (rayleighSpatialShift a b x i r)) 0 = ∑' j, D i j :=
    (hDeriv x i).2.deriv
  have hD (i : Fin 3) : Summable (D i) := by
    refine .of_norm_bounded (modeGaussian_poly_summable a b τ M ha hb hτ hM) ?_
    intro j
    simp only [D, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_mFourier_apply, mul_one]
    have hr := (angular_square_le a b i j).trans (le_add_of_nonneg_left zero_le_one)
    simpa only [mul_assoc, mul_left_comm] using mul_le_mul hr (h j) (norm_nonneg _) (le_trans (sq_nonneg _) hr)
  unfold rayleighSpatialLaplacian
  simp only [hJet]
  rw [← Summable.tsum_finsetSum (fun i _ => hD i)]
  apply tsum_congr
  intro j
  simp only [D, Fin.sum_univ_three, angular, laplaceSymbol, modeSquare, rayleighSpatialWavenumbers,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  push_cast
  ring

open private rayleighLayerPressureMultiplier_bound
  from Coelestis.ContinuumMechanics.RayleighBenardProductTorus

private theorem spatial_pressure_bound (a b Pr Ra : ℝ) (j : Fin 3 → ℤ) :
    ‖rayleighSpatialPressure a b Pr Ra j‖ ≤ |Pr * Ra| / Real.pi := by
  let x := (rayleighSpatialWavenumbers a b j).1
  let y := (rayleighSpatialWavenumbers a b j).2.1
  let k := Real.sqrt (x ^ 2 + y ^ 2)
  let i : Fin 2 → ℤ := ![1, j 2]
  have h := rayleighLayerPressureMultiplier_bound k Pr Ra i
  have hi₀ : i 0 = 1 := rfl
  have hi₁ : i 1 = j 2 := rfl
  have hk : k ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  simpa only [rayleighSpatialPressure, rayleighLayerPressureMultiplier,
    rayleighLayerHorizontal, rayleighLayerVertical, hi₀, hi₁, Int.cast_one, mul_one, hk,
    x, y, rayleighSpatialWavenumbers] using h

private theorem pressure_is_multiplier (a b Pr Ra : ℝ) (ha : 0 < a) (hb : 0 < b)
    (U V W T P : SpectralCurve) (h : RayleighSpatialCartesianModes a b Pr Ra U V W T P)
    (h0 : ∀ t ≥ 0, P 0 t = 0) (j : Fin 3 → ℤ) (t : ℝ) (ht : 0 ≤ t) :
    P j t = rayleighSpatialPressure a b Pr Ra j * T j t := by
  let x := (rayleighSpatialWavenumbers a b j).1
  let y := (rayleighSpatialWavenumbers a b j).2.1
  let z := (rayleighSpatialWavenumbers a b j).2.2
  let q := modeSquare a b j
  have hq : q = x ^ 2 + y ^ 2 + z ^ 2 := rfl
  have hp : -(q : ℂ) * P j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t :=
    (h j t).2.2.2.2
  by_cases hqz : q = 0
  · have hsum : x ^ 2 + y ^ 2 + z ^ 2 = 0 := hq.symm.trans hqz
    have hx : x = 0 := eq_zero_of_pow_eq_zero (by nlinarith [sq_nonneg y, sq_nonneg z] : x ^ 2 = 0)
    have hy : y = 0 := eq_zero_of_pow_eq_zero (by nlinarith [sq_nonneg x, sq_nonneg z] : y ^ 2 = 0)
    have hz : z = 0 := eq_zero_of_pow_eq_zero (by nlinarith [sq_nonneg x, sq_nonneg y] : z ^ 2 = 0)
    have hj0 : j 0 = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left ha.ne')
    have hj1 : j 1 = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hb.ne')
    have hj2 : j 2 = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left Real.pi_ne_zero)
    have hj : j = 0 := by funext i; fin_cases i <;> assumption
    rw [hj, h0 t ht]
    simp [rayleighSpatialPressure, rayleighSpatialWavenumbers]
  · apply mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hqz))
    rw [hp]
    change Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t =
      -(q : ℂ) * (((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * T j t)
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hqz]
    <;> ring

private theorem spatial_flow_strip (a b Pr Ra τ H : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hPr : 0 < Pr) (hτ : 0 < τ)
    (U V W T P : SpectralCurve) (h : RayleighSpatialCartesianModes a b Pr Ra U V W T P)
    (hDiv : ∀ (j : Fin 3 → ℤ) (t : ℝ), 0 ≤ t →
      let (x, y, z) := rayleighSpatialWavenumbers a b j
      (x : ℂ) * U j t + (y : ℂ) * V j t + (z : ℂ) * W j t = 0)
    (hP0 : ∀ t ≥ 0, P 0 t = 0)
    (u₀ v₀ w₀ θ₀ : SpatialLayer)
    (hInit : ∀ j, U j 0 = mFourierBasis.repr u₀ j ∧ V j 0 = mFourierBasis.repr v₀ j ∧
      W j 0 = mFourierBasis.repr w₀ j ∧ T j 0 = mFourierBasis.repr θ₀ j) :
    ∃ M ≥ 0, ∃ δ > 0, ∀ (j : Fin 3 → ℤ) (t : ℝ), τ ≤ t → t ≤ H →
      let B := M * Real.exp (-δ * modeSquare a b j)
      ‖U j t‖ ≤ B ∧ ‖V j t‖ ≤ B ∧ ‖W j t‖ ≤ B ∧ ‖T j t‖ ≤ B ∧ ‖P j t‖ ≤ B := by
  let M₀ := ‖u₀‖ + ‖v₀‖ + ‖w₀‖ + ‖θ₀‖
  let g := |Pr * Ra + 1|
  let d := min Pr 1
  let K := |Pr * Ra| / Real.pi
  let M := M₀ * Real.exp (g * H / 2)
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hd : 0 < d := lt_min hPr zero_lt_one
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨max M (K * M), le_trans hM (le_max_left _ _), d * τ, mul_pos hd hτ, ?_⟩
  intro j t ht₁ ht₂
  let q := modeSquare a b j
  let E := fun t => ‖U j t‖ ^ 2 + ‖V j t‖ ^ 2 + ‖W j t‖ ^ 2 + ‖T j t‖ ^ 2
  have hq : 0 ≤ q := by simp only [q, modeSquare, rayleighSpatialWavenumbers]; positivity
  have hCoeff (f : SpatialLayer) : ‖mFourierBasis.repr f j‖ ≤ ‖f‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using
      (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (mFourierBasis.repr f) j)
  have hInitBound : E 0 ≤ M₀ ^ 2 := by
    obtain ⟨hu, hv, hw, hθ⟩ := hInit j
    dsimp only [E, M₀]
    rw [hu, hv, hw, hθ]
    have hsq (f : SpatialLayer) :=
      pow_le_pow_left₀ (norm_nonneg (mFourierBasis.repr f j)) (hCoeff f) 2
    have hc₁ : 0 ≤ ‖u₀‖ * ‖v₀‖ := by positivity
    have hc₂ : 0 ≤ (‖u₀‖ + ‖v₀‖) * ‖w₀‖ := by positivity
    have hc₃ : 0 ≤ (‖u₀‖ + ‖v₀‖ + ‖w₀‖) * ‖θ₀‖ := by positivity
    nlinarith only [hsq u₀, hsq v₀, hsq w₀, hsq θ₀, hc₁, hc₂, hc₃]
  let x := (rayleighSpatialWavenumbers a b j).1
  let y := (rayleighSpatialWavenumbers a b j).2.1
  let z := (rayleighSpatialWavenumbers a b j).2.2
  have hE : E t ≤ E 0 * Real.exp ((g - 2 * d * q) * t) :=
    rayleigh_cartesian_gaussian_energy x y z Pr Ra hPr (U j) (V j) (W j) (T j) (P j)
      (hDiv j) (fun r => ⟨(h j r).1, (h j r).2.1, (h j r).2.2.1, (h j r).2.2.2.1⟩)
      t (hτ.le.trans ht₁)
  have hR : E t ≤ M₀ ^ 2 * Real.exp ((g - 2 * d * q) * t) :=
    hE.trans (mul_le_mul_of_nonneg_right hInitBound (Real.exp_pos _).le)
  have major (c : ℂ) (hc : ‖c‖ ^ 2 ≤ E t) : ‖c‖ ≤ M * Real.exp (-(d * τ) * q) := by
    apply (rayleigh_strip_amplitude_majorant g d M₀ τ H t q (abs_nonneg _) hd.le hM₀
      hq ht₁ ht₂ c 0 ?_).1
    simpa only [norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using hc.trans hR
  have inject (c : ℂ) (hc : ‖c‖ ^ 2 ≤ E t) : ‖c‖ ≤ max M (K * M) * Real.exp (-(d * τ) * q) :=
    (major c hc).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hT2 : ‖T j t‖ ^ 2 ≤ E t :=
    le_add_of_nonneg_left (show 0 ≤ ‖U j t‖ ^ 2 + ‖V j t‖ ^ 2 + ‖W j t‖ ^ 2 by positivity)
  refine ⟨inject _ ?_, inject _ ?_, inject _ ?_, inject _ hT2, ?_⟩
  · dsimp only [E]
    linarith [sq_nonneg ‖V j t‖, sq_nonneg ‖W j t‖, sq_nonneg ‖T j t‖]
  · dsimp only [E]
    linarith [sq_nonneg ‖U j t‖, sq_nonneg ‖W j t‖, sq_nonneg ‖T j t‖]
  · dsimp only [E]
    linarith [sq_nonneg ‖U j t‖, sq_nonneg ‖V j t‖, sq_nonneg ‖T j t‖]
  · rw [pressure_is_multiplier a b Pr Ra ha hb U V W T P h hP0 j t (hτ.le.trans ht₁), norm_mul]
    calc
      _ ≤ K * (M * Real.exp (-(d * τ) * q)) := mul_le_mul
        (spatial_pressure_bound a b Pr Ra j) (major _ hT2) (norm_nonneg _) hK
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private noncomputable def momentumSymbol (a b Pr Ra : ℝ) (i : Fin 3)
    (U T P : (Fin 3 → ℤ) → ℂ) (j : Fin 3 → ℤ) : ℂ :=
  -partialSymbol a b i P j + (Pr : ℂ) * laplaceSymbol a b U j +
    (if i = 2 then ((Pr * Ra : ℝ) : ℂ) * T j else 0)

private theorem momentumGaussian_bound (a b Pr Ra M δ : ℝ) (hM : 0 ≤ M)
    (i : Fin 3) (U T P : (Fin 3 → ℤ) → ℂ)
    (hU : ∀ j, ‖U j‖ ≤ M * Real.exp (-δ * modeSquare a b j))
    (hT : ∀ j, ‖T j‖ ≤ M * Real.exp (-δ * modeSquare a b j))
    (hP : ∀ j, ‖P j‖ ≤ M * Real.exp (-δ * modeSquare a b j)) (j : Fin 3 → ℤ) :
    ‖momentumSymbol a b Pr Ra i U T P j‖ ≤
      ((1 + |Pr| + |Pr * Ra|) * M) * (1 + modeSquare a b j) * Real.exp (-δ * modeSquare a b j) := by
  let q := modeSquare a b j
  let B := M * Real.exp (-δ * q)
  have hq : 0 ≤ q := by simp only [q, modeSquare, rayleighSpatialWavenumbers]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h₁ : ‖partialSymbol a b i P j‖ ≤ (1 + q) * B := by
    simp only [partialSymbol, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, mul_one]
    exact mul_le_mul (angular_abs_le a b i j) (hP j) (norm_nonneg _) (by positivity)
  have h₂ : ‖(Pr : ℂ) * laplaceSymbol a b U j‖ ≤ |Pr| * q * B := by
    simp only [norm_mul, laplaceSymbol, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    change |Pr| * (|q| * ‖U j‖) ≤ |Pr| * q * B
    rw [abs_of_nonneg hq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hU j) (mul_nonneg (abs_nonneg _) hq)
  have h₃ : ‖if i = 2 then ((Pr * Ra : ℝ) : ℂ) * T j else 0‖ ≤ |Pr * Ra| * B := by
    split
    · simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul] using
        mul_le_mul_of_nonneg_left (hT j) (abs_nonneg (Pr * Ra))
    · rw [norm_zero]
      positivity
  have hTriangle := (norm_add_le
    (-partialSymbol a b i P j + (Pr : ℂ) * laplaceSymbol a b U j)
    (if i = 2 then ((Pr * Ra : ℝ) : ℂ) * T j else 0)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
  have hEstim := hTriangle.trans (add_le_add (add_le_add
    (show ‖-partialSymbol a b i P j‖ ≤ (1 + q) * B by rwa [norm_neg]) h₂) h₃)
  have hr : (1 + q) * B + |Pr| * q * B + |Pr * Ra| * B ≤
      (1 + |Pr| + |Pr * Ra|) * (1 + q) * B := by
    nlinarith only [mul_nonneg (abs_nonneg Pr) hB,
      mul_nonneg (abs_nonneg (Pr * Ra)) (mul_nonneg hq hB)]
  exact hEstim.trans (hr.trans_eq (by dsimp only [B, q]; ring))

private theorem heatGaussian_bound (a b M δ : ℝ) (hM : 0 ≤ M)
    (W T : (Fin 3 → ℤ) → ℂ)
    (hW : ∀ j, ‖W j‖ ≤ M * Real.exp (-δ * modeSquare a b j))
    (hT : ∀ j, ‖T j‖ ≤ M * Real.exp (-δ * modeSquare a b j)) (j : Fin 3 → ℤ) :
    ‖W j + laplaceSymbol a b T j‖ ≤
      M * (1 + modeSquare a b j) * Real.exp (-δ * modeSquare a b j) := by
  have hq : 0 ≤ modeSquare a b j := by
    simp only [modeSquare, rayleighSpatialWavenumbers]
    positivity
  have hNorm : ‖laplaceSymbol a b T j‖ = modeSquare a b j * ‖T j‖ := by
    simp only [laplaceSymbol, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hq]
  calc
    _ ≤ ‖W j‖ + ‖laplaceSymbol a b T j‖ := norm_add_le _ _
    _ ≤ M * Real.exp (-δ * modeSquare a b j) +
        modeSquare a b j * (M * Real.exp (-δ * modeSquare a b j)) := by
      rw [hNorm]
      exact add_le_add (hW j) (mul_le_mul_of_nonneg_left (hT j) hq)
    _ = _ := by ring

private theorem series_momentum (a b Pr Ra : ℝ) (i : Fin 3)
    (U T P : (Fin 3 → ℤ) → ℂ) (x : UnitAddTorus (Fin 3))
    (hU : Summable fun j => ‖laplaceSymbol a b U j‖)
    (hT : Summable fun j => ‖T j‖)
    (hP : Summable fun j => ‖partialSymbol a b i P j‖) :
    series (momentumSymbol a b Pr Ra i U T P) x =
      -series (partialSymbol a b i P) x + (Pr : ℂ) * series (laplaceSymbol a b U) x +
        (if i = 2 then ((Pr * Ra : ℝ) : ℂ) * series T x else 0) := by
  let s := if i = 2 then ((Pr * Ra : ℝ) : ℂ) else 0
  have hs : (if i = 2 then ((Pr * Ra : ℝ) : ℂ) * series T x else 0) = s * series T x := by
    split <;> simp_all [s]
  rw [hs]
  have h := (((series_hasSum _ hP x).neg).add ((series_hasSum _ hU x).mul_left (Pr : ℂ))).add
    ((series_hasSum _ hT x).mul_left s)
  apply HasSum.tsum_eq
  refine h.congr_fun ?_
  intro j
  dsimp only [momentumSymbol, s]
  split <;> simp_all <;> ring

private theorem series_heat (a b : ℝ)
    (W T : (Fin 3 → ℤ) → ℂ) (x : UnitAddTorus (Fin 3))
    (hW : Summable fun j => ‖W j‖) (hT : Summable fun j => ‖laplaceSymbol a b T j‖) :
    series (fun j => W j + laplaceSymbol a b T j) x = series W x + series (laplaceSymbol a b T) x := by
  exact (((series_hasSum _ hW x).add (series_hasSum _ hT x)).congr_fun
    (fun j => by dsimp; ring)).tsum_eq

private theorem classical_series_equations (a b Pr Ra : ℝ) (ha : 0 < a) (hb : 0 < b)
    (U V W T P : SpectralCurve) (hEq : RayleighSpatialCartesianModes a b Pr Ra U V W T P)
    (hDiv : ∀ (j : Fin 3 → ℤ) (t : ℝ), 0 ≤ t →
      let (x, y, z) := rayleighSpatialWavenumbers a b j
      (x : ℂ) * U j t + (y : ℂ) * V j t + (z : ℂ) * W j t = 0)
    (hStrip : ∀ τ H : ℝ, 0 < τ → ∃ M ≥ 0, ∃ δ > 0,
      ∀ (j : Fin 3 → ℤ) (t : ℝ), τ ≤ t → t ≤ H →
      let B := M * Real.exp (-δ * modeSquare a b j)
      ‖U j t‖ ≤ B ∧ ‖V j t‖ ≤ B ∧ ‖W j t‖ ≤ B ∧ ‖T j t‖ ≤ B ∧ ‖P j t‖ ≤ B) :
    RayleighSpatialPointwiseEquations a b Pr Ra
      (fun t => series (fun j => U j t)) (fun t => series (fun j => V j t))
      (fun t => series (fun j => W j t)) (fun t => series (fun j => T j t))
      (fun t => series (fun j => P j t)) := by
  intro t ht x
  let τ := t / 2
  let H := 2 * t
  have hτ : 0 < τ := half_pos ht
  have htime : t ∈ Set.Ioo τ H := ⟨half_lt_self ht, by dsimp [H]; linarith⟩
  obtain ⟨M, hM, δ, hδ, hB⟩ := hStrip τ H hτ
  let B := fun j => M * Real.exp (-δ * modeSquare a b j)
  have hNow (j : Fin 3 → ℤ) := hB j t htime.1.le htime.2.le
  have hUS := smooth_series_spatial a b δ M ha hb hδ hM (fun j => U j t) (fun j => (hNow j).1)
  have hVS := smooth_series_spatial a b δ M ha hb hδ hM (fun j => V j t) (fun j => (hNow j).2.1)
  have hWS := smooth_series_spatial a b δ M ha hb hδ hM (fun j => W j t) (fun j => (hNow j).2.2.1)
  have hTS := smooth_series_spatial a b δ M ha hb hδ hM (fun j => T j t) (fun j => (hNow j).2.2.2.1)
  have hPS := smooth_series_spatial a b δ M ha hb hδ hM (fun j => P j t) (fun j => (hNow j).2.2.2.2)
  have hLP (C : (Fin 3 → ℤ) → ℂ) (hC : ∀ j, ‖C j‖ ≤ B j) :
      rayleighSpatialLaplacian a b (series C) x = series (laplaceSymbol a b C) x :=
    smooth_series_laplace a b δ M ha hb hδ hM C hC x
  have hMomentum (i : Fin 3) (F : SpectralCurve)
      (hF : ∀ j r, τ ≤ r → r ≤ H → ‖F j r‖ ≤ B j)
      (hDiff : ∀ j r, HasDerivAt (F j)
        (momentumSymbol a b Pr Ra i (fun j => F j r) (fun j => T j r) (fun j => P j r) j) r) :
      HasDerivAt (fun r => series (fun j => F j r) x)
        (-rayleighSpatialDerivative a b (series (fun j => P j t)) x i +
          (Pr : ℂ) * rayleighSpatialLaplacian a b (series (fun j => F j t)) x +
          (if i = 2 then ((Pr * Ra : ℝ) : ℂ) * series (fun j => T j t) x else 0)) t := by
    let K := (1 + |Pr| + |Pr * Ra|) * M
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hFS := smooth_series_spatial a b δ M ha hb hδ hM (fun j => F j t)
      (fun j => hF j t htime.1.le htime.2.le)
    have hh := rayleigh_spatial_fourier_time_deriv x τ H t htime F
      (fun j r => momentumSymbol a b Pr Ra i (fun j => F j r) (fun j => T j r) (fun j => P j r) j)
      (fun j => K * (1 + modeSquare a b j) * Real.exp (-δ * modeSquare a b j))
      (modeGaussian_poly_summable a b δ K ha hb hδ hK) hFS.1 (fun j r hr => ⟨hDiff j r,
        momentumGaussian_bound a b Pr Ra M δ hM i (fun j => F j r) (fun j => T j r) (fun j => P j r)
          (fun j => hF j r hr.1.le hr.2.le) (fun j => (hB j r hr.1.le hr.2.le).2.2.2.1)
          (fun j => (hB j r hr.1.le hr.2.le).2.2.2.2) j⟩)
    refine hh.congr_deriv ?_
    change series (momentumSymbol a b Pr Ra i (fun j => F j t) (fun j => T j t) (fun j => P j t)) x = _
    rw [series_momentum a b Pr Ra i _ _ _ x hFS.2.2.1 hTS.1 (hPS.2.1 i)]
    rw [hLP _ (fun j => hF j t htime.1.le htime.2.le)]
    have hpd : rayleighSpatialDerivative a b (series (fun j => P j t)) x i =
        series (partialSymbol a b i (fun j => P j t)) x := (hPS.2.2.2 x i).1.deriv
    rw [hpd]
  have hu := hMomentum 0 U (fun j r hr hs => (hB j r hr hs).1) fun j r => by
    refine (hEq j r).1.congr_deriv ?_
    simp only [momentumSymbol, partialSymbol, laplaceSymbol, angular, modeSquare, rayleighSpatialWavenumbers,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
    ring
  have hv := hMomentum 1 V (fun j r hr hs => (hB j r hr hs).2.1) fun j r => by
    refine (hEq j r).2.1.congr_deriv ?_
    simp only [momentumSymbol, partialSymbol, laplaceSymbol, angular, modeSquare, rayleighSpatialWavenumbers,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
    ring
  have hw := hMomentum 2 W (fun j r hr hs => (hB j r hr hs).2.2.1) fun j r => by
    refine (hEq j r).2.2.1.congr_deriv ?_
    simp only [momentumSymbol, partialSymbol, laplaceSymbol, angular, modeSquare, rayleighSpatialWavenumbers,
      Matrix.cons_val_zero, Matrix.cons_val_succ, if_true]
    push_cast
    ring
  refine ⟨by simpa using hu, by simpa using hv, by simpa using hw, ?_, ?_, ?_⟩
  · have hDiff (j : Fin 3 → ℤ) (r : ℝ) : HasDerivAt (T j)
        (W j r + laplaceSymbol a b (fun j => T j r) j) r := by
      refine (hEq j r).2.2.2.1.congr_deriv ?_
      simp only [laplaceSymbol, modeSquare, rayleighSpatialWavenumbers]
      ring
    have hh := rayleigh_spatial_fourier_time_deriv x τ H t htime T
      (fun j r => W j r + laplaceSymbol a b (fun j => T j r) j)
      (fun j => M * (1 + modeSquare a b j) * Real.exp (-δ * modeSquare a b j))
      (modeGaussian_poly_summable a b δ M ha hb hδ hM) hTS.1 (fun j r hr => ⟨hDiff j r,
        heatGaussian_bound a b M δ hM (fun j => W j r) (fun j => T j r)
          (fun j => (hB j r hr.1.le hr.2.le).2.2.1) (fun j => (hB j r hr.1.le hr.2.le).2.2.2.1) j⟩)
    refine hh.congr_deriv ?_
    change series (fun j => W j t + laplaceSymbol a b (fun j => T j t) j) x =
      series (fun j => W j t) x + rayleighSpatialLaplacian a b (series (fun j => T j t)) x
    rw [series_heat a b _ _ x hWS.1 hTS.2.2.1, hLP _ (fun j => (hNow j).2.2.2.1)]
  · change rayleighSpatialDerivative a b (series (fun j => U j t)) x 0 +
      rayleighSpatialDerivative a b (series (fun j => V j t)) x 1 +
      rayleighSpatialDerivative a b (series (fun j => W j t)) x 2 = 0
    rw [show rayleighSpatialDerivative a b (series (fun j => U j t)) x 0 = _ from
      (hUS.2.2.2 x 0).1.deriv,
      show rayleighSpatialDerivative a b (series (fun j => V j t)) x 1 = _ from (hVS.2.2.2 x 1).1.deriv,
      show rayleighSpatialDerivative a b (series (fun j => W j t)) x 2 = _ from (hWS.2.2.2 x 2).1.deriv]
    have hSum := ((series_hasSum _ (hUS.2.1 0) x).add (series_hasSum _ (hVS.2.1 1) x)).add
      (series_hasSum _ (hWS.2.1 2) x)
    have hZero : HasSum (fun _ : Fin 3 → ℤ => (0 : ℂ)) 0 := hasSum_zero
    exact hSum.unique (hZero.congr_fun fun j => by
      have hd := hDiv j t ht.le
      simp only [rayleighSpatialWavenumbers] at hd
      simp only [partialSymbol, angular_zero, angular_one, angular_two]
      linear_combination Complex.I * mFourier j x * hd)
  · change rayleighSpatialLaplacian a b (series (fun j => P j t)) x =
      ((Pr * Ra : ℝ) : ℂ) * rayleighSpatialDerivative a b (series (fun j => T j t)) x 2
    rw [hLP _ (fun j => (hNow j).2.2.2.2),
      show rayleighSpatialDerivative a b (series (fun j => T j t)) x 2 = _ from (hTS.2.2.2 x 2).1.deriv]
    apply (series_hasSum _ hPS.2.2.1 x).unique
    refine ((series_hasSum _ (hTS.2.1 2) x).mul_left ((Pr * Ra : ℝ) : ℂ)).congr_fun ?_
    intro j
    have hp : -(modeSquare a b j : ℂ) * P j t =
        Complex.I * ((Pr * Ra * (Real.pi * (j 2 : ℝ)) : ℝ) : ℂ) * T j t := (hEq j t).2.2.2.2
    simp only [laplaceSymbol, partialSymbol, angular_two]
    push_cast at hp ⊢
    linear_combination mFourier j x * hp

private theorem series_continuous_slice (a b δ M : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) (hM : 0 ≤ M) (C : (Fin 3 → ℤ) → ℂ) (f : SpatialLayer)
    (hC : ∀ j, ‖C j‖ ≤ M * Real.exp (-δ * modeSquare a b j))
    (hCoeff : ∀ j, mFourierBasis.repr f j = C j)
    (hReal : ∀ᵐ x ∂SpatialVolume, (f x).im = 0) :
    RayleighSpatialClassicalSlice a b f (series C) := by
  obtain ⟨hSum, _, _, hDeriv⟩ := smooth_series_spatial a b δ M ha hb hδ hM C hC
  obtain ⟨g, hg, hSeries⟩ := rayleigh_spatial_fourier_continuous_representative f
    (hSum.congr fun j => by rw [hCoeff])
  have heg : (g : UnitAddTorus (Fin 3) → ℂ) = series C := by
    funext x
    simpa only [series, hCoeff] using hSeries x
  have hRep : (g : UnitAddTorus (Fin 3) → ℂ) =ᵐ[SpatialVolume] (f : UnitAddTorus (Fin 3) → ℂ) := by
    rw [← hg]
    exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) SpatialVolume g).symm
  have hCoeffG (j : Fin 3 → ℤ) : mFourierCoeff g j = mFourierBasis.repr f j := by
    rw [← hg, mFourierBasis_repr]
    exact (mFourierCoeff_toLp g j).symm
  have hRealG := rayleigh_mFourier_continuous_reality g
    (by simpa only [hCoeffG] using (rayleigh_mFourierBasis_reality_iff f).mpr hReal)
  refine ⟨⟨g, heg, hg⟩, ?_, fun x i => ⟨(hDeriv x i).1.differentiableAt, (hDeriv x i).2.differentiableAt⟩⟩
  rw [← heg]
  exact hRealG

private theorem classical_slice_odd_trace (a b : ℝ) (f : SpatialLayer)
    (F : UnitAddTorus (Fin 3) → ℂ)
    (hs : RayleighSpatialClassicalSlice a b f F)
    (hOdd : RayleighSpatialPlateParity f (-1)) (hReal : ∀ᵐ x ∂SpatialVolume, (f x).im = 0) :
    ∀ x, (F (rayleighTorusVerticalLine x 0)).re = 0 ∧ (F (rayleighTorusVerticalLine x 1)).re = 0 := by
  obtain ⟨g, hg, hgL⟩ := hs.1
  have hRep : (g : UnitAddTorus (Fin 3) → ℂ) =ᵐ[SpatialVolume] (f : UnitAddTorus (Fin 3) → ℂ) := by
    rw [← hgL]
    exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) SpatialVolume g).symm
  rw [← hg]
  exact (rayleigh_spatial_odd_real_plate_trace f g hRep
    (by simpa only [RayleighSpatialPlateParity, neg_one_mul] using hOdd) hReal).2

private theorem classical_slice_even_trace (a b : ℝ) (f : SpatialLayer)
    (F : UnitAddTorus (Fin 3) → ℂ)
    (hs : RayleighSpatialClassicalSlice a b f F)
    (hEven : RayleighSpatialPlateParity f 1) (hReal : ∀ᵐ x ∂SpatialVolume, (f x).im = 0) :
    ∀ x, deriv (fun r => (F (rayleighTorusVerticalLine x r)).re) 0 = 0 ∧
      deriv (fun r => (F (rayleighTorusVerticalLine x r)).re) 1 = 0 := by
  obtain ⟨g, hg, hgL⟩ := hs.1
  have hRep : (g : UnitAddTorus (Fin 3) → ℂ) =ᵐ[SpatialVolume] (f : UnitAddTorus (Fin 3) → ℂ) := by
    rw [← hgL]
    exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) SpatialVolume g).symm
  have hVert (x : UnitAddTorus (Fin 3)) (z : ℝ) :
      DifferentiableAt ℝ (fun r => g (rayleighTorusVerticalLine x r)) z := by
    have hDiff := (hs.2.2 (rayleighTorusVerticalLine x z) 2).1
    have hMove : HasDerivAt (fun r : ℝ => r - z) 1 z := (hasDerivAt_id z).sub_const z
    have hd : DifferentiableAt ℝ (fun r : ℝ => F (rayleighSpatialShift a b (rayleighTorusVerticalLine x z) 2
        (r - z))) z :=
      (HasDerivAt.scomp_of_eq z hDiff.hasDerivAt hMove (sub_self z).symm).differentiableAt
    have hSame : (fun r : ℝ => F (rayleighSpatialShift a b (rayleighTorusVerticalLine x z) 2 (r - z))) =
        fun r => g (rayleighTorusVerticalLine x r) := by
      funext r
      rw [spatialShift_verticalLine, show z + (r - z) = r by ring, ← hg]
    rwa [hSame] at hd
  rw [← hg]
  intro x
  exact (rayleigh_spatial_even_real_plate_derivative f g hRep
    (by simpa only [RayleighSpatialPlateParity, one_mul] using hEven) hReal).2
    x (hVert x 0) (hVert x 1)


private theorem series_strip_continuity (C : SpectralCurve) (hC : ∀ j, ContinuousOn (C j) (Set.Ioi 0))
    (hStrip : ∀ τ H : ℝ, 0 < τ → ∃ M : (Fin 3 → ℤ) → ℝ, Summable M ∧
      ∀ j r, r ∈ Set.Ioo τ H → ‖C j r‖ ≤ M j) :
    ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 3) => series (fun j => C j p.1) p.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  intro p hp
  let τ := p.1 / 2
  let H := 2 * p.1
  have hpos : 0 < p.1 := hp.1
  have htime : p.1 ∈ Set.Ioo τ H := ⟨half_lt_self hpos, by dsimp [H]; linarith⟩
  obtain ⟨M, hM, hB⟩ := hStrip τ H (half_pos hpos)
  let S := Set.Ioo τ H ×ˢ (Set.univ : Set (UnitAddTorus (Fin 3)))
  let f := fun (j : Fin 3 → ℤ) (r : ℝ × UnitAddTorus (Fin 3)) => C j r.1 * mFourier j r.2
  have hTerm (j : Fin 3 → ℤ) : ContinuousOn (f j) S := by
    have h₁ : ContinuousOn (fun r : ℝ × UnitAddTorus (Fin 3) => C j r.1) S :=
      (hC j).comp continuous_fst.continuousOn (fun r hr => (half_pos hpos).trans hr.1.1)
    exact h₁.mul ((mFourier j).continuous.comp continuous_snd).continuousOn
  have hBound (j : Fin 3 → ℤ) (r : ℝ × UnitAddTorus (Fin 3)) (hr : r ∈ S) : ‖f j r‖ ≤ M j := by
    simpa only [f, norm_mul, norm_mFourier_apply, mul_one] using hB j r.1 hr.1
  have hOn : ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 3) => series (fun j => C j p.1) p.2) S :=
    continuousOn_tsum (f := f) (s := S) (u := M) hTerm hM hBound
  exact ((hOn p ⟨htime, Set.mem_univ _⟩).continuousAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨htime, Set.mem_univ _⟩)).continuousWithinAt

private theorem series_joint_regularity (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (C : SpectralCurve) (hC : ∀ j, ContinuousOn (C j) (Set.Ioi 0))
    (hStrip : ∀ τ H : ℝ, 0 < τ → ∃ M ≥ 0, ∃ δ > 0,
      ∀ j r, τ ≤ r → r ≤ H → ‖C j r‖ ≤ M * Real.exp (-δ * modeSquare a b j)) :
    RayleighSpatialJointRegularity a b (fun t => series (fun j => C j t)) := by
  have hNorm (k : (Fin 3 → ℤ) → ℂ) (hk : ∀ j, ‖k j‖ ≤ 1 + modeSquare a b j) :
      ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 3) => series (fun j => k j * C j p.1) p.2)
        (Set.Ioi 0 ×ˢ Set.univ) := by
    let Ck : SpectralCurve := fun j r => k j * C j r
    have hCk (j : Fin 3 → ℤ) : ContinuousOn (Ck j) (Set.Ioi 0) :=
      continuousOn_const.mul (hC j)
    refine series_strip_continuity Ck hCk ?_
    intro τ H hτ
    obtain ⟨M, hM, δ, hδ, hBound⟩ := hStrip τ H hτ
    refine ⟨fun j => M * (1 + modeSquare a b j) * Real.exp (-δ * modeSquare a b j),
      modeGaussian_poly_summable a b δ M ha hb hδ hM, ?_⟩
    intro j r hr
    change ‖k j * C j r‖ ≤ _
    rw [norm_mul]
    simpa only [mul_assoc, mul_left_comm] using
      mul_le_mul (hk j) (hBound j r hr.1.le hr.2.le) (norm_nonneg _) ((norm_nonneg _).trans (hk j))
  have hq (j : Fin 3 → ℤ) : 0 ≤ modeSquare a b j := by
    simp only [modeSquare, rayleighSpatialWavenumbers]
    positivity
  have h0 := hNorm (fun _ => 1) (fun j => by simpa using add_le_add_left (hq j) 1)
  refine ⟨by simpa only [one_mul] using h0, fun i => ?_⟩
  let c₁ := fun j => (angular a b i j : ℂ) * Complex.I
  let c₂ := fun j => -(angular a b i j : ℂ) ^ 2
  have h1 := hNorm c₁ (fun j => by simpa [c₁, norm_mul, Real.norm_eq_abs] using angular_abs_le a b i j)
  have h2 := hNorm c₂ (fun j => by simpa [c₂, norm_pow, Real.norm_eq_abs] using
    (angular_square_le a b i j).trans (le_add_of_nonneg_left zero_le_one))
  have hAt (p : ℝ × UnitAddTorus (Fin 3)) (hp : p ∈ Set.Ioi 0 ×ˢ Set.univ) :=
    hStrip p.1 p.1 hp.1
  refine ⟨h1.congr ?_, h2.congr ?_⟩
  · intro p hp
    obtain ⟨M,hM,δ,hδ,hBound⟩ := hAt p hp
    exact ((smooth_series_spatial a b δ M ha hb hδ hM (fun j => C j p.1)
      (fun j => hBound j p.1 le_rfl le_rfl)).2.2.2 p.2 i).1.deriv
  · intro p hp
    obtain ⟨M,hM,δ,hδ,hBound⟩ := hAt p hp
    exact ((smooth_series_spatial a b δ M ha hb hδ hM (fun j => C j p.1)
      (fun j => hBound j p.1 le_rfl le_rfl)).2.2.2 p.2 i).2.deriv

private theorem pointwise_time_regularity (a b Pr Ra : ℝ)
    (F G H S R : ℝ → UnitAddTorus (Fin 3) → ℂ)
    (hF : RayleighSpatialJointRegularity a b F) (hG : RayleighSpatialJointRegularity a b G)
    (hH : RayleighSpatialJointRegularity a b H) (hS : RayleighSpatialJointRegularity a b S)
    (hR : RayleighSpatialJointRegularity a b R)
    (hODE : RayleighSpatialPointwiseEquations a b Pr Ra F G H S R) :
    RayleighSpatialJointTimeRegularity F G H S := by
  let A := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (UnitAddTorus (Fin 3)))
  have hLap (u : ℝ → UnitAddTorus (Fin 3) → ℂ) (hu : RayleighSpatialJointRegularity a b u) :
      ContinuousOn (fun r : ℝ × UnitAddTorus (Fin 3) => rayleighSpatialLaplacian a b (u r.1) r.2) A := by
    unfold rayleighSpatialLaplacian
    exact continuousOn_finsetSum _ (fun i _ => (hu.2 i).2)
  let DP := fun i (r : ℝ × UnitAddTorus (Fin 3)) => rayleighSpatialDerivative a b (R r.1) r.2 i
  let L := fun (u : ℝ → UnitAddTorus (Fin 3) → ℂ) (r : ℝ × UnitAddTorus (Fin 3)) =>
    rayleighSpatialLaplacian a b (u r.1) r.2
  have hP (i : Fin 3) : ContinuousOn (DP i) A := (hR.2 i).1
  have hTerm (u : ℝ → UnitAddTorus (Fin 3) → ℂ) (hu : RayleighSpatialJointRegularity a b u)
      (i : Fin 3) : ContinuousOn (fun r => -DP i r + (Pr : ℂ) * L u r) A :=
    (hP i).neg.add (continuousOn_const.mul (hLap u hu))
  have hHeat : ContinuousOn (fun r : ℝ × UnitAddTorus (Fin 3) => H r.1 r.2 + L S r) A :=
    hH.1.add (hLap S hS)
  have hVert : ContinuousOn (fun r : ℝ × UnitAddTorus (Fin 3) =>
      -DP 2 r + (Pr : ℂ) * L H r + ((Pr * Ra : ℝ) : ℂ) * S r.1 r.2) A :=
    (hTerm H hH 2).add (continuousOn_const.mul hS.1)
  exact ⟨(hTerm F hF 0).congr (fun r hr => (hODE r.1 hr.1 r.2).1.deriv),
    (hTerm G hG 1).congr (fun r hr => (hODE r.1 hr.1 r.2).2.1.deriv),
    hVert.congr (fun r hr => (hODE r.1 hr.1 r.2).2.2.1.deriv),
    hHeat.congr (fun r hr => (hODE r.1 hr.1 r.2).2.2.2.1.deriv)⟩

set_option maxHeartbeats 2100000 in
/-- The positive-time periodic classical Boussinesq solution has jointly
continuous fields, their first and pure second physical coordinate
derivatives, and the time derivatives of velocity and temperature. -/
theorem rayleigh_benard_spatial_periodic_joint_classical_ivp (a b Pr Ra : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hPr : 0 < Pr) (u₀ v₀ w₀ θ₀ : SpatialLayer)
    (hParity : RayleighSpatialPlateParity u₀ 1 ∧ RayleighSpatialPlateParity v₀ 1 ∧
      RayleighSpatialPlateParity w₀ (-1) ∧ RayleighSpatialPlateParity θ₀ (-1))
    (hReal : (∀ᵐ x ∂SpatialVolume, (u₀ x).im = 0) ∧
      (∀ᵐ x ∂SpatialVolume, (v₀ x).im = 0) ∧ (∀ᵐ x ∂SpatialVolume, (w₀ x).im = 0) ∧
      (∀ᵐ x ∂SpatialVolume, (θ₀ x).im = 0))
    (hDiv : ∀ j : Fin 3 → ℤ,
      let (x, y, z) := rayleighSpatialWavenumbers a b j
      (x : ℂ) * mFourierBasis.repr u₀ j + (y : ℂ) * mFourierBasis.repr v₀ j +
        (z : ℂ) * mFourierBasis.repr w₀ j = 0) :
    ∃ (u v w θ p : ℝ≥0 → SpatialLayer) (F G H S R : ℝ → UnitAddTorus (Fin 3) → ℂ),
      Continuous u ∧ Continuous v ∧ Continuous w ∧ Continuous θ ∧ Continuous p ∧
      u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ θ 0 = θ₀ ∧
      (∀ t, mFourierBasis.repr (p t) (0 : Fin 3 → ℤ) = 0) ∧
      RayleighSpatialPointwiseEquations a b Pr Ra F G H S R ∧
      RayleighSpatialJointRegularity a b F ∧ RayleighSpatialJointRegularity a b G ∧
      RayleighSpatialJointRegularity a b H ∧ RayleighSpatialJointRegularity a b S ∧
      RayleighSpatialJointRegularity a b R ∧ RayleighSpatialJointTimeRegularity F G H S ∧
      ∀ t : ℝ≥0, 0 < t →
        RayleighSpatialClassicalSlice a b (u t) (F t) ∧ RayleighSpatialClassicalSlice a b (v t) (G t) ∧
        RayleighSpatialClassicalSlice a b (w t) (H t) ∧ RayleighSpatialClassicalSlice a b (θ t) (S t) ∧
        RayleighSpatialClassicalSlice a b (p t) (R t) ∧ RayleighSpatialPointwisePlateTraces (F t) (G t) (H t) (S t) := by
  obtain ⟨u, v, w, θ, p, U, V, W, T, P, hu, hv, hw, hθ, hp, hu₀, hv₀, hw₀, hθ₀, hCoeff, hEq, hPhys⟩ :=
    rayleigh_benard_spatial_periodic_real_pressure_ivp a b Pr Ra ha hb hPr u₀ v₀ w₀ θ₀ hParity hReal hDiv
  have hD (j : Fin 3 → ℤ) (t : ℝ) (ht : 0 ≤ t) :
      let (x, y, z) := rayleighSpatialWavenumbers a b j
      (x : ℂ) * U j t + (y : ℂ) * V j t + (z : ℂ) * W j t = 0 :=
    (hCoeff ⟨t, ht⟩ j).2.2.2.2.2
  have hP0 (t : ℝ) (ht : 0 ≤ t) : P 0 t = 0 :=
    ((hCoeff ⟨t, ht⟩ 0).2.2.2.2.1).symm.trans (hPhys ⟨t, ht⟩).2.2.2.2.2.2.2.2.1
  have hInit (j : Fin 3 → ℤ) : U j 0 = mFourierBasis.repr u₀ j ∧
      V j 0 = mFourierBasis.repr v₀ j ∧ W j 0 = mFourierBasis.repr w₀ j ∧
      T j 0 = mFourierBasis.repr θ₀ j := by
    obtain ⟨huR, hvR, hwR, hθR, _, _⟩ := hCoeff 0 j
    exact ⟨by simpa only [hu₀, NNReal.coe_zero] using huR.symm, by simpa only [hv₀, NNReal.coe_zero] using hvR.symm,
      by simpa only [hw₀, NNReal.coe_zero] using hwR.symm, by simpa only [hθ₀, NNReal.coe_zero] using hθR.symm⟩
  have hStrip := fun τ H hτ => spatial_flow_strip a b Pr Ra τ H ha hb hPr hτ
    U V W T P hEq hD hP0 u₀ v₀ w₀ θ₀ hInit
  let F := fun t => series (fun j => U j t)
  let G := fun t => series (fun j => V j t)
  let H := fun t => series (fun j => W j t)
  let S := fun t => series (fun j => T j t)
  let R := fun t => series (fun j => P j t)
  have hCU (j : Fin 3 → ℤ) : Continuous (U j) :=
    continuous_iff_continuousAt.mpr fun t => (hEq j t).1.continuousAt
  have hCV (j : Fin 3 → ℤ) : Continuous (V j) :=
    continuous_iff_continuousAt.mpr fun t => (hEq j t).2.1.continuousAt
  have hCW (j : Fin 3 → ℤ) : Continuous (W j) :=
    continuous_iff_continuousAt.mpr fun t => (hEq j t).2.2.1.continuousAt
  have hCT (j : Fin 3 → ℤ) : Continuous (T j) :=
    continuous_iff_continuousAt.mpr fun t => (hEq j t).2.2.2.1.continuousAt
  have hCP (j : Fin 3 → ℤ) : ContinuousOn (P j) (Set.Ioi 0) :=
    (continuous_const.mul (hCT j)).continuousOn.congr fun t ht =>
      pressure_is_multiplier a b Pr Ra ha hb U V W T P hEq hP0 j t (le_of_lt ht)
  have hRF : RayleighSpatialJointRegularity a b F :=
    series_joint_regularity a b ha hb U (fun j => (hCU j).continuousOn) (fun τ H hτ => by
      obtain ⟨M, hM, δ, hδ, hB⟩ := hStrip τ H hτ
      exact ⟨M, hM, δ, hδ, fun j t ht hH => (hB j t ht hH).1⟩)
  have hRG : RayleighSpatialJointRegularity a b G :=
    series_joint_regularity a b ha hb V (fun j => (hCV j).continuousOn) (fun τ H hτ => by
      obtain ⟨M, hM, δ, hδ, hB⟩ := hStrip τ H hτ
      exact ⟨M, hM, δ, hδ, fun j t ht hH => (hB j t ht hH).2.1⟩)
  have hRH : RayleighSpatialJointRegularity a b H :=
    series_joint_regularity a b ha hb W (fun j => (hCW j).continuousOn) (fun τ H hτ => by
      obtain ⟨M, hM, δ, hδ, hB⟩ := hStrip τ H hτ
      exact ⟨M, hM, δ, hδ, fun j t ht hH => (hB j t ht hH).2.2.1⟩)
  have hRS : RayleighSpatialJointRegularity a b S :=
    series_joint_regularity a b ha hb T (fun j => (hCT j).continuousOn) (fun τ H hτ => by
      obtain ⟨M, hM, δ, hδ, hB⟩ := hStrip τ H hτ
      exact ⟨M, hM, δ, hδ, fun j t ht hH => (hB j t ht hH).2.2.2.1⟩)
  have hRR : RayleighSpatialJointRegularity a b R :=
    series_joint_regularity a b ha hb P hCP (fun τ H hτ => by
      obtain ⟨M, hM, δ, hδ, hB⟩ := hStrip τ H hτ
      exact ⟨M, hM, δ, hδ, fun j t ht hH => (hB j t ht hH).2.2.2.2⟩)
  have hPDE : RayleighSpatialPointwiseEquations a b Pr Ra F G H S R :=
    classical_series_equations a b Pr Ra ha hb U V W T P hEq hD hStrip
  refine ⟨u, v, w, θ, p, F, G, H, S, R, hu, hv, hw, hθ, hp, hu₀, hv₀, hw₀, hθ₀,
    fun t => (hPhys t).2.2.2.2.2.2.2.2.1, hPDE, hRF, hRG, hRH, hRS, hRR,
    pointwise_time_regularity a b Pr Ra F G H S R hRF hRG hRH hRS hRR hPDE, ?_⟩
  intro t ht
  obtain ⟨M, hM, δ, hδ, hBound⟩ := hStrip t t ht
  obtain ⟨hpU, hpV, hpW, hpT, hrU, hrV, hrW, hrT, _, _, hrP⟩ := hPhys t
  have hsU := series_continuous_slice a b δ M ha hb hδ hM (fun j => U j t) (u t)
    (fun j => (hBound j t le_rfl le_rfl).1) (fun j => (hCoeff t j).1) hrU
  have hsV := series_continuous_slice a b δ M ha hb hδ hM (fun j => V j t) (v t)
    (fun j => (hBound j t le_rfl le_rfl).2.1) (fun j => (hCoeff t j).2.1) hrV
  have hsW := series_continuous_slice a b δ M ha hb hδ hM (fun j => W j t) (w t)
    (fun j => (hBound j t le_rfl le_rfl).2.2.1) (fun j => (hCoeff t j).2.2.1) hrW
  have hsT := series_continuous_slice a b δ M ha hb hδ hM (fun j => T j t) (θ t)
    (fun j => (hBound j t le_rfl le_rfl).2.2.2.1) (fun j => (hCoeff t j).2.2.2.1) hrT
  have hsP := series_continuous_slice a b δ M ha hb hδ hM (fun j => P j t) (p t)
    (fun j => (hBound j t le_rfl le_rfl).2.2.2.2) (fun j => (hCoeff t j).2.2.2.2.1) hrP
  refine ⟨hsU, hsV, hsW, hsT, hsP, ?_⟩
  intro x z hz
  have huP := classical_slice_even_trace a b _ _ hsU hpU hrU x
  have hvP := classical_slice_even_trace a b _ _ hsV hpV hrV x
  have hwP := classical_slice_odd_trace a b _ _ hsW hpW hrW x
  have hθP := classical_slice_odd_trace a b _ _ hsT hpT hrT x
  rcases hz with rfl | rfl
  · exact ⟨hwP.1, hθP.1, huP.1, hvP.1⟩
  · exact ⟨hwP.2, hθP.2, huP.2, hvP.2⟩

/-- The strong periodic Boussinesq evolution from arbitrary compatible L²
data has real positive-time representatives solving the pointwise linear
equations and the two free-slip isothermal plate conditions. -/
theorem rayleigh_benard_spatial_periodic_classical_ivp (a b Pr Ra : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hPr : 0 < Pr) (u₀ v₀ w₀ θ₀ : SpatialLayer)
    (hParity : RayleighSpatialPlateParity u₀ 1 ∧ RayleighSpatialPlateParity v₀ 1 ∧
      RayleighSpatialPlateParity w₀ (-1) ∧ RayleighSpatialPlateParity θ₀ (-1))
    (hReal : (∀ᵐ x ∂SpatialVolume, (u₀ x).im = 0) ∧
      (∀ᵐ x ∂SpatialVolume, (v₀ x).im = 0) ∧ (∀ᵐ x ∂SpatialVolume, (w₀ x).im = 0) ∧
      (∀ᵐ x ∂SpatialVolume, (θ₀ x).im = 0))
    (hDiv : ∀ j : Fin 3 → ℤ,
      let (x, y, z) := rayleighSpatialWavenumbers a b j
      (x : ℂ) * mFourierBasis.repr u₀ j + (y : ℂ) * mFourierBasis.repr v₀ j +
        (z : ℂ) * mFourierBasis.repr w₀ j = 0) :
    ∃ (u v w θ p : ℝ≥0 → SpatialLayer) (F G H S R : ℝ → UnitAddTorus (Fin 3) → ℂ),
      Continuous u ∧ Continuous v ∧ Continuous w ∧ Continuous θ ∧ Continuous p ∧
      u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ θ 0 = θ₀ ∧
      (∀ t, mFourierBasis.repr (p t) (0 : Fin 3 → ℤ) = 0) ∧
      RayleighSpatialPointwiseEquations a b Pr Ra F G H S R ∧
      ∀ t : ℝ≥0, 0 < t →
        RayleighSpatialClassicalSlice a b (u t) (F t) ∧ RayleighSpatialClassicalSlice a b (v t) (G t) ∧
        RayleighSpatialClassicalSlice a b (w t) (H t) ∧ RayleighSpatialClassicalSlice a b (θ t) (S t) ∧
        RayleighSpatialClassicalSlice a b (p t) (R t) ∧ RayleighSpatialPointwisePlateTraces (F t) (G t) (H t) (S t) := by
  obtain ⟨u, v, w, θ, p, F, G, H, S, R, hu, hv, hw, hθ, hp, hu₀, hv₀, hw₀, hθ₀,
      hp₀, hPDE, _, _, _, _, _, _, hTraces⟩ :=
    rayleigh_benard_spatial_periodic_joint_classical_ivp a b Pr Ra ha hb hPr u₀ v₀ w₀ θ₀
      hParity hReal hDiv
  exact ⟨u, v, w, θ, p, F, G, H, S, R, hu, hv, hw, hθ, hp, hu₀, hv₀, hw₀, hθ₀,
    hp₀, hPDE, hTraces⟩

end Coelestis.ContinuumMechanics
