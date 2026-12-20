import Coelestis.Electromagnetism.Reciprocity
import Coelestis.Electromagnetism.ParaxialKernelError
import Mathlib.Tactic

/-!
# EL-10 · Paraxial error for the Kirchhoff normal derivative

The exact normal-derivative kernel contains two normalized powers of the
obliquity ratio z/d, of degrees two and three. Jointly bounding the
obliquity and quadratic phase replacements gives a uniform
kernel estimate and its L¹-weighted estimate over the aperture. Boundary
traces are supplied in Kirchhoff's scalar model.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.Electromagnetism

/-- Replace d by its quadratic paraxial distance in the oscillatory phase. -/
noncomputable def kirchhoffParaxialPhase (k z : ℝ) (x r : ScreenPlane) : ℂ :=
  diffractionPhase (k * (z + ‖x - r‖ ^ 2 / (2 * z)))

/-- Axial-amplitude approximation of the outgoing normal-derivative kernel. -/
noncomputable def kirchhoffParaxialNormal (k z : ℝ) (x r : ScreenPlane) : ℂ :=
  (-(k : ℂ) * Complex.I + (z : ℂ)⁻¹) * kirchhoffParaxialPhase k z x r / z

/-- Uniform bound for a kernel with an arbitrary nonnegative integer power
of the obliquity ratio. Here s is squared transverse displacement. -/
theorem paraxial_obliquity_power_error (k z s : ℝ) (n : ℕ) (hz : 0 < z) (hs : 0 ≤ s) :
    ‖((z / Real.sqrt (z ^ 2 + s) : ℝ) : ℂ) ^ n *
        diffractionPhase (k * Real.sqrt (z ^ 2 + s)) -
        diffractionPhase (k * (z + s / (2 * z)))‖ ≤
      n * (s / (2 * z ^ 2)) + |k| * (s ^ 2 / (8 * z ^ 3)) := by
  let d := Real.sqrt (z ^ 2 + s)
  let a := z / d
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have ha : 0 ≤ a := div_nonneg hz.le hd.le
  obtain ⟨hLeft, hRight⟩ := paraxial_amplitude_error z s hz hs
  change 0 ≤ 1 - a at hLeft
  change 1 - a ≤ _ at hRight
  have ha1 : a ≤ 1 := sub_nonneg.mp hLeft
  have hPow : ∀ j : ℕ, 1 - a^j ≤ j * (1 - a) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, pow_succ]
      have h1 : a^j ≤ 1 := pow_le_one₀ ha ha1
      have h2 := mul_le_mul_of_nonneg_right h1 hLeft
      nlinarith
  have hNorm : ‖(a : ℂ)^n - 1‖ = 1 - a^n := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ ha ha1))]
    ring
  let A := diffractionPhase (k * d)
  let B := diffractionPhase (k * (z + s / (2 * z)))
  change ‖(a : ℂ)^n * A - B‖ ≤ _
  rw [show (a : ℂ)^n * A - B = ((a : ℂ)^n - 1) * A + (A - B) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, show ‖A‖ = 1 from Complex.norm_exp_I_mul_ofReal _, mul_one, hNorm]
  exact add_le_add ((hPow n).trans (mul_le_mul_of_nonneg_left hRight (Nat.cast_nonneg _)))
    (paraxial_phase_error k z s hz hs)

set_option maxHeartbeats 1500000 in
/-- Uniform pointwise error for the actual Kirchhoff normal derivative. -/
theorem kirchhoff_paraxial_normal_error (k z : ℝ) (x r : ScreenPlane) (hz : 0 < z) :
    let s := ‖x - r‖ ^ 2
    let amplitude := s / (2 * z ^ 2)
    let phase := |k| * (s ^ 2 / (8 * z ^ 3))
    ‖kirchhoffGreenNormalDeriv k z x r - kirchhoffParaxialNormal k z x r‖ ≤
      (|k| * (2 * amplitude + phase) + (3 * amplitude + phase) / z) / z := by
  dsimp only
  let s := ‖x - r‖ ^ 2
  let d := screenDist z x r
  let a := z / d
  let A := diffractionPhase (k * d)
  let B := kirchhoffParaxialPhase k z x r
  have hd : 0 < d := hz.trans_le (le_screenDist hz x r)
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have heq :
      kirchhoffGreenNormalDeriv k z x r - kirchhoffParaxialNormal k z x r =
        ((-(k : ℂ) * Complex.I) * ((a : ℂ)^2 * A - B) +
          ((a : ℂ)^3 * A - B) / z) / z := by
    simp only [kirchhoffGreenNormalDeriv, kirchhoffGreen, kirchhoffParaxialNormal, A,
      diffractionPhase, B, a, Complex.ofReal_div, d]
    rw [mul_comm Complex.I]
    field_simp [hdC, hzC, d]
    <;> ring
  have h (n : ℕ) := paraxial_obliquity_power_error k z s n hz (sq_nonneg _)
  have hd' : d = Real.sqrt (z ^ 2 + s) := by
    change Real.sqrt (s + z ^ 2) = Real.sqrt (z ^ 2 + s)
    rw [add_comm s]
  have h2 : ‖(a : ℂ) ^ 2 * A - B‖ ≤ 2 * (s / (2 * z ^ 2)) + |k| * (s ^ 2 / (8 * z ^ 3)) := by
    simpa only [a, A, B, hd', kirchhoffParaxialPhase, Nat.cast_ofNat] using h 2
  have h3 : ‖(a : ℂ) ^ 3 * A - B‖ ≤ 3 * (s / (2 * z ^ 2)) + |k| * (s ^ 2 / (8 * z ^ 3)) := by
    simpa only [a, A, B, hd', kirchhoffParaxialPhase, Nat.cast_ofNat] using h 3
  rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le]
  apply div_le_div_of_nonneg_right _ hz.le
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le]
  exact add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    (div_le_div_of_nonneg_right h3 hz.le)

/-- On an aperture bounded in squared distance from x, a pointwise kernel
error yields the corresponding L¹-weighted error in the U ∂ₙG contribution. -/
theorem kirchhoff_paraxial_normal_aperture_error
    (k z S : ℝ) (A : Set ScreenPlane) (U : ScreenPlane → ℂ) (x : ScreenPlane)
    (hz : 0 < z) (hS : 0 ≤ S) (hU : IntegrableOn U A)
    (hAperture : ∀ᵐ r ∂volume.restrict A, ‖x - r‖^2 ≤ S) :
    let amp := S / (2 * z^2)
    let phase := |k| * (S^2 / (8 * z^3))
    ‖∫ r in A, U r * (kirchhoffGreenNormalDeriv k z x r -
      kirchhoffParaxialNormal k z x r)‖ ≤
      ((|k| * (2 * amp + phase) + (3 * amp + phase) / z) / z) * ∫ r in A, ‖U r‖ := by
  let bound (s : ℝ) :=
    (|k| * (2 * (s / (2 * z^2)) + |k| * (s^2 / (8 * z^3))) +
      (3 * (s / (2 * z^2)) + |k| * (s^2 / (8 * z^3))) / z) / z
  change ‖∫ r in A, U r * (kirchhoffGreenNormalDeriv k z x r -
    kirchhoffParaxialNormal k z x r)‖ ≤ bound S * ∫ r in A, ‖U r‖
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hU.norm.const_mul (bound S))
  filter_upwards [hAperture] with r hr
  have hKernel := kirchhoff_paraxial_normal_error k z x r hz
  change ‖kirchhoffGreenNormalDeriv k z x r - kirchhoffParaxialNormal k z x r‖ ≤
    bound (‖x - r‖ ^ 2) at hKernel
  have hMono : bound (‖x - r‖ ^ 2) ≤ bound S := by
    dsimp [bound]
    gcongr
  rw [norm_mul, mul_comm (bound S)]
  exact mul_le_mul_of_nonneg_left (hKernel.trans hMono) (norm_nonneg _)

/-- The aperture error bound is nonnegative under the observation-distance hypothesis. -/
theorem kirchhoff_paraxial_normal_aperture_error_nonneg
    (k z S : ℝ) (hz : 0 < z) (hS : 0 ≤ S) :
    0 ≤ ((|k| * (2 * (S / (2 * z^2)) + |k| * (S^2 / (8 * z^3))) +
      (3 * (S / (2 * z^2)) + |k| * (S^2 / (8 * z^3))) / z) / z) := by
  positivity

end Coelestis.Electromagnetism
