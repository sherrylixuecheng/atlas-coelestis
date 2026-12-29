import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

/-!
# EA-22 · Differentiation of half-space Fourier packets

A depth mode has amplitude affine in depth times the decaying exponential.
Exponential Fourier moments of both coefficients allow differentiation through the
superposition in any line direction, even at the boundary. The differentiated
coefficient pair has the same moment property, so the derivative can be iterated.

This class is chosen for Gaussian-regularized pressures. The exponential moments
permit extending the integral across depth zero for differentiation and do not
require extending the material into the region of negative depth.
A separate damped moment class differentiates packets at positive depths
using a neighborhood bounded away from the surface.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set MeasureTheory Filter
open scoped FourierTransform InnerProductSpace RealInnerProductSpace Topology

namespace Coelestis.Elasticity

/-- The exponential moments sufficient for differentiating a half-space packet. -/
def boussinesqPacketMoments (A B : ℂ → ℂ) : Prop :=
  Measurable A ∧ Measurable B ∧
    ∀ R : ℝ, Integrable (fun ξ : ℂ => exp (R * ‖ξ‖) * (‖A ξ‖ + ‖B ξ‖))

/-- Positive-depth moments use only exponential damping. Their coefficients may
have insufficient moments for differentiation at the boundary. -/
def boussinesqPacketDampedMoments (A B : ℂ → ℂ) : Prop :=
  Measurable A ∧ Measurable B ∧
    ∀ R : ℝ, 0 < R → Integrable (fun ξ : ℂ => exp (-R * ‖ξ‖) * (‖A ξ‖ + ‖B ξ‖))

/-- The complex logarithmic derivative of a packet's exponential in direction (v,s). -/
noncomputable def boussinesqPacketRate (v : ℂ) (s : ℝ) (ξ : ℂ) : ℂ :=
  Complex.I * Complex.ofReal (2 * π * ⟪v, ξ⟫_ℝ) -
    Complex.ofReal (2 * π * ‖ξ‖ * s)

/-- Fourier superposition of an affine-exponential depth packet. -/
noncomputable def boussinesqPacket (A B : ℂ → ℂ) (x : ℂ) (z : ℝ) : ℂ :=
  ∫ ξ : ℂ, Complex.exp (boussinesqPacketRate x z ξ) * (A ξ + B ξ * (z : ℂ))

private lemma packetRate_norm (v : ℂ) (s : ℝ) (ξ : ℂ) :
    ‖boussinesqPacketRate v s ξ‖ ≤ (2 * π * (‖v‖ + |s|)) * ‖ξ‖ := by
  unfold boussinesqPacketRate
  apply (norm_sub_le _ _).trans
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)), abs_of_pos pi_pos,
    abs_of_nonneg (norm_nonneg ξ)]
  have h := abs_real_inner_le_norm v ξ
  calc
    _ ≤ 2 * π * (‖v‖ * ‖ξ‖) + 2 * π * ‖ξ‖ * |s| :=
      add_le_add_left (mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * π by positivity)) _
    _ = _ := by ring

private lemma packet_bound (A B : ℂ → ℂ) (x ξ : ℂ) {z Z : ℝ} (hz : |z| ≤ Z) :
    ‖Complex.exp (boussinesqPacketRate x z ξ) * (A ξ + B ξ * (z : ℂ))‖ ≤
      (1 + Z) * (exp (2 * π * Z * ‖ξ‖) * (‖A ξ‖ + ‖B ξ‖)) := by
  have hZ : 0 ≤ Z := (abs_nonneg z).trans hz
  have hPhase : ‖Complex.exp (boussinesqPacketRate x z ξ)‖ ≤ exp (2 * π * Z * ‖ξ‖) := by
    rw [Complex.norm_exp]
    apply exp_le_exp.mpr
    have h := (neg_le_abs z).trans hz
    have hScaled := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * π * ‖ξ‖ by positivity)
    simpa only [boussinesqPacketRate, Complex.sub_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
      zero_sub, mul_neg, mul_assoc, mul_comm ‖ξ‖ Z] using hScaled
  have hAmp : ‖A ξ + B ξ * (z : ℂ)‖ ≤ (1 + Z) * (‖A ξ‖ + ‖B ξ‖) := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_left hz (norm_nonneg (B ξ))
    nlinarith only [h, norm_nonneg (B ξ), mul_nonneg hZ (norm_nonneg (A ξ))]
  rw [norm_mul]
  calc
    _ ≤ exp (2 * π * Z * ‖ξ‖) * ((1 + Z) * (‖A ξ‖ + ‖B ξ‖)) :=
      mul_le_mul hPhase hAmp (norm_nonneg _) (exp_pos _).le
    _ = _ := by ring

/-- Exponential coefficient moments make a packet absolutely integrable at every depth. -/
theorem boussinesq_packet_integrable {A B : ℂ → ℂ} (h : boussinesqPacketMoments A B)
    (x : ℂ) (z : ℝ) :
    Integrable (fun ξ => Complex.exp (boussinesqPacketRate x z ξ) * (A ξ + B ξ * (z : ℂ))) := by
  rcases h with ⟨hA, hB, hMom⟩
  refine ((hMom (2 * π * |z|)).const_mul (1 + |z|)).mono' ?_
    (ae_of_all _ fun ξ => packet_bound A B x ξ le_rfl)
  unfold boussinesqPacketRate
  fun_prop

private lemma packet_derivative_moments {A B : ℂ → ℂ} (h : boussinesqPacketMoments A B)
    (v : ℂ) (s : ℝ) :
    boussinesqPacketMoments (fun ξ => boussinesqPacketRate v s ξ * A ξ + B ξ * (s : ℂ))
      (fun ξ => boussinesqPacketRate v s ξ * B ξ) := by
  rcases h with ⟨hA, hB, hMom⟩
  let D := boussinesqPacketRate v s
  let C := 2 * π * (‖v‖ + |s|)
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : Measurable D := by unfold D boussinesqPacketRate; fun_prop
  have hA' : Measurable (fun ξ => D ξ * A ξ + B ξ * (s : ℂ)) :=
    (hD.mul hA).add (hB.mul measurable_const)
  have hB' : Measurable (fun ξ => D ξ * B ξ) := hD.mul hB
  refine ⟨hA', hB', fun R => ?_⟩
  refine ((hMom (R + 1)).const_mul (C + |s|)).mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
  have hExp : ‖ξ‖ ≤ exp ‖ξ‖ := by linarith [add_one_le_exp ‖ξ‖]
  have hD' : ‖D ξ‖ ≤ C * exp ‖ξ‖ :=
    (packetRate_norm v s ξ).trans (mul_le_mul_of_nonneg_left hExp hC)
  have hS : |s| ≤ |s| * exp ‖ξ‖ :=
    le_mul_of_one_le_right (abs_nonneg _) (one_le_exp (norm_nonneg _))
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
  simp only [add_mul, one_mul, exp_add]
  calc
    _ ≤ exp (R * ‖ξ‖) *
        ((‖D ξ‖ * ‖A ξ‖ + ‖B ξ‖ * |s|) + ‖D ξ‖ * ‖B ξ‖) := by
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
          have hTri := norm_add_le (D ξ * A ξ) (B ξ * (s : ℂ))
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hTri ⊢
          exact add_le_add_left hTri _
    _ ≤ exp (R * ‖ξ‖) *
        ((C * exp ‖ξ‖ * ‖A ξ‖ + ‖B ξ‖ * (|s| * exp ‖ξ‖)) + C * exp ‖ξ‖ * ‖B ξ‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hD' (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hS (norm_nonneg _)))
              (mul_le_mul_of_nonneg_right hD' (norm_nonneg _))) (exp_pos _).le
    _ ≤ _ := by
      nlinarith only [mul_nonneg
        (mul_nonneg (mul_nonneg (abs_nonneg s) (exp_pos (R * ‖ξ‖)).le) (exp_pos ‖ξ‖).le)
        (norm_nonneg (A ξ))]

private lemma packet_integrand_hasDerivAt (A B : ℂ → ℂ) (x v ξ : ℂ) (z s t : ℝ) :
    let D := boussinesqPacketRate v s
    let A' := fun ξ => D ξ * A ξ + B ξ * (s : ℂ)
    let B' := fun ξ => D ξ * B ξ
    let F (A B : ℂ → ℂ) (t : ℝ) :=
      Complex.exp (boussinesqPacketRate (x + t • v) (z + t * s) ξ) *
        (A ξ + B ξ * ((z + t * s : ℝ) : ℂ))
    HasDerivAt (F A B) (F A' B' t) t := by
  dsimp only
  let D := boussinesqPacketRate v s
  have hT : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id t).ofReal_comp
  have hArg (u : ℝ) : boussinesqPacketRate (x + u • v) (z + u * s) ξ =
      boussinesqPacketRate x z ξ + D ξ * (u : ℂ) := by
    dsimp only [D, boussinesqPacketRate]
    rw [inner_add_left, real_inner_smul_left]
    push_cast
    ring
  have hZ (u : ℝ) : ((z + u * s : ℝ) : ℂ) = (z : ℂ) + (s : ℂ) * (u : ℂ) := by
    push_cast
    ring
  simp_rw [hArg, hZ]
  have hArgDeriv := (hT.const_mul (D ξ)).const_add (boussinesqPacketRate x z ξ)
  have hAmpDeriv := (((hT.const_mul (s : ℂ)).const_add (z : ℂ)).const_mul (B ξ)).const_add (A ξ)
  convert hArgDeriv.cexp.mul hAmpDeriv using 1
  ring

/-- Differentiation under the Fourier integral, with the same moment class for
the differentiated coefficients. -/
theorem boussinesq_packet_hasDerivAt {A B : ℂ → ℂ} (h : boussinesqPacketMoments A B)
    (x v : ℂ) (z s : ℝ) :
    let D := boussinesqPacketRate v s
    let A' := fun ξ => D ξ * A ξ + B ξ * (s : ℂ)
    let B' := fun ξ => D ξ * B ξ
    boussinesqPacketMoments A' B' ∧
      HasDerivAt (fun t : ℝ => boussinesqPacket A B (x + t • v) (z + t * s))
        (boussinesqPacket A' B' x z) 0 := by
  let D := boussinesqPacketRate v s
  let A' := fun ξ => D ξ * A ξ + B ξ * (s : ℂ)
  let B' := fun ξ => D ξ * B ξ
  let F (A B : ℂ → ℂ) (t : ℝ) (ξ : ℂ) :=
    Complex.exp (boussinesqPacketRate (x + t • v) (z + t * s) ξ) *
      (A ξ + B ξ * ((z + t * s : ℝ) : ℂ))
  let Z := |z| + |s|
  have hNew : boussinesqPacketMoments A' B' := packet_derivative_moments h v s
  have hMeas {A B : ℂ → ℂ} (hA : Measurable A) (hB : Measurable B) (t : ℝ) :
      AEStronglyMeasurable (F A B t) volume := by
    unfold F boussinesqPacketRate
    fun_prop
  have hAt0 : Integrable (F A B 0) := boussinesq_packet_integrable h _ _
  have hBoundInt :
      Integrable (fun ξ : ℂ => (1 + Z) * (exp (2 * π * Z * ‖ξ‖) * (‖A' ξ‖ + ‖B' ξ‖))) :=
    (hNew.2.2 (2 * π * Z)).const_mul (1 + Z)
  have hBound : ∀ᵐ ξ : ℂ ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖F A' B' t ξ‖ ≤ (1 + Z) * (exp (2 * π * Z * ‖ξ‖) * (‖A' ξ‖ + ‖B' ξ‖)) := by
    refine ae_of_all _ fun ξ t ht => packet_bound A' B' _ ξ ?_
    have ht' : |t| < 1 := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    have hts : |t * s| ≤ |s| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg s) ht'.le
    unfold Z
    linarith only [abs_add_le z (t * s), hts]
  have hDiff (ξ : ℂ) (t : ℝ) : HasDerivAt (fun t => F A B t ξ) (F A' B' t ξ) t :=
    packet_integrand_hasDerivAt A B x v ξ z s t
  have hDiffInt := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall (hMeas h.1 h.2.1)) hAt0
    (hMeas hNew.1 hNew.2.1 0) hBound hBoundInt
    (ae_of_all _ fun ξ t _ => hDiff ξ t)).2
  exact ⟨hNew, by simpa only [F, boussinesqPacket, zero_smul, add_zero, zero_mul] using hDiffInt⟩

private lemma packet_damped_bound (A B : ℂ → ℂ) (x ξ : ℂ) {z Z R : ℝ}
    (hDepth : R ≤ 2 * π * z) (hAbs : |z| ≤ Z) :
    ‖Complex.exp (boussinesqPacketRate x z ξ) * (A ξ + B ξ * (z : ℂ))‖ ≤
      (1 + Z) * (exp (-R * ‖ξ‖) * (‖A ξ‖ + ‖B ξ‖)) := by
  have hZ : 0 ≤ Z := (abs_nonneg z).trans hAbs
  have hExp : ‖Complex.exp (boussinesqPacketRate x z ξ)‖ ≤ exp (-R * ‖ξ‖) := by
    rw [Complex.norm_exp]
    apply exp_le_exp.mpr
    simp only [boussinesqPacketRate, Complex.sub_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, zero_sub]
    rw [show -(2 * π * ‖ξ‖ * z) = -(2 * π * z) * ‖ξ‖ by ring]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hDepth) (norm_nonneg _)
  have hAmp : ‖A ξ + B ξ * (z : ℂ)‖ ≤ (1 + Z) * (‖A ξ‖ + ‖B ξ‖) := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_left hAbs (norm_nonneg (B ξ))
    nlinarith only [h, norm_nonneg (B ξ), mul_nonneg hZ (norm_nonneg (A ξ))]
  rw [norm_mul]
  calc
    _ ≤ exp (-R * ‖ξ‖) * ((1 + Z) * (‖A ξ‖ + ‖B ξ‖)) :=
      mul_le_mul hExp hAmp (norm_nonneg _) (exp_pos _).le
    _ = _ := by ring

/-- Damped moments give absolute convergence at each positive depth. -/
theorem boussinesq_packet_integrable_of_pos {A B : ℂ → ℂ}
    (h : boussinesqPacketDampedMoments A B) (x : ℂ) {z : ℝ} (hz : 0 < z) :
    Integrable (fun ξ => Complex.exp (boussinesqPacketRate x z ξ) * (A ξ + B ξ * (z : ℂ))) := by
  rcases h with ⟨hA, hB, hMom⟩
  refine ((hMom (2 * π * z) (by positivity)).const_mul (1 + |z|)).mono' ?_
    (ae_of_all _ fun ξ => packet_damped_bound A B x ξ le_rfl le_rfl)
  unfold boussinesqPacketRate
  fun_prop

private lemma packet_derivative_damped_moments {A B : ℂ → ℂ}
    (h : boussinesqPacketDampedMoments A B) (v : ℂ) (s : ℝ) :
    boussinesqPacketDampedMoments
      (fun ξ => boussinesqPacketRate v s ξ * A ξ + B ξ * (s : ℂ))
      (fun ξ => boussinesqPacketRate v s ξ * B ξ) := by
  rcases h with ⟨hA, hB, hMom⟩
  let D := boussinesqPacketRate v s
  let C := 2 * π * (‖v‖ + |s|)
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : Measurable D := by unfold D boussinesqPacketRate; fun_prop
  refine ⟨(hD.mul hA).add (hB.mul measurable_const), hD.mul hB, fun R hR => ?_⟩
  let T := R / 2
  have hT : 0 < T := by unfold T; positivity
  refine ((hMom T hT).const_mul (C / T + |s|)).mono' ?_ (ae_of_all _ fun ξ => ?_)
  · change AEStronglyMeasurable (fun ξ => exp (-R * ‖ξ‖) *
        (‖D ξ * A ξ + B ξ * (s : ℂ)‖ + ‖D ξ * B ξ‖)) volume
    fun_prop
  · have hExp : ‖ξ‖ ≤ exp (T * ‖ξ‖) / T := by
      rw [le_div_iff₀ hT, mul_comm ‖ξ‖ T]
      linarith [add_one_le_exp (T * ‖ξ‖)]
    have hD' : ‖D ξ‖ ≤ C / T * exp (T * ‖ξ‖) := by
      calc
        _ ≤ C * ‖ξ‖ := packetRate_norm v s ξ
        _ ≤ C * (exp (T * ‖ξ‖) / T) := mul_le_mul_of_nonneg_left hExp hC
        _ = _ := by ring
    have hS : |s| ≤ |s| * exp (T * ‖ξ‖) :=
      le_mul_of_one_le_right (abs_nonneg _) (one_le_exp (by positivity))
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ exp (-R * ‖ξ‖) *
          ((‖D ξ‖ * ‖A ξ‖ + ‖B ξ‖ * |s|) + ‖D ξ‖ * ‖B ξ‖) := by
            apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
            have hTri := norm_add_le (D ξ * A ξ) (B ξ * (s : ℂ))
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hTri ⊢
            exact add_le_add_left hTri _
      _ ≤ exp (-R * ‖ξ‖) *
          ((C / T * exp (T * ‖ξ‖) * ‖A ξ‖ + ‖B ξ‖ * (|s| * exp (T * ‖ξ‖))) +
            C / T * exp (T * ‖ξ‖) * ‖B ξ‖) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hD' (norm_nonneg _))
                (mul_le_mul_of_nonneg_left hS (norm_nonneg _)))
                (mul_le_mul_of_nonneg_right hD' (norm_nonneg _))) (exp_pos _).le
      _ = exp (-T * ‖ξ‖) *
          (C / T * ‖A ξ‖ + ‖B ξ‖ * |s| + C / T * ‖B ξ‖) := by
            rw [show -T * ‖ξ‖ = -R * ‖ξ‖ + T * ‖ξ‖ by unfold T; ring, exp_add]
            ring
      _ ≤ _ := by
        nlinarith only [mul_nonneg (exp_pos (-T * ‖ξ‖)).le
          (mul_nonneg (abs_nonneg s) (norm_nonneg (A ξ)))]

/-- Interior differentiation under the Fourier integral needs only damped moments.
The resulting coefficient pair still has damped moments, permitting iteration. -/
theorem boussinesq_packet_hasDerivAt_of_pos {A B : ℂ → ℂ}
    (h : boussinesqPacketDampedMoments A B) (x v : ℂ) {z : ℝ} (hz : 0 < z) (s : ℝ) :
    let D := boussinesqPacketRate v s
    let A' := fun ξ => D ξ * A ξ + B ξ * (s : ℂ)
    let B' := fun ξ => D ξ * B ξ
    boussinesqPacketDampedMoments A' B' ∧
      HasDerivAt (fun t : ℝ => boussinesqPacket A B (x + t • v) (z + t * s))
        (boussinesqPacket A' B' x z) 0 := by
  let D := boussinesqPacketRate v s
  let A' := fun ξ => D ξ * A ξ + B ξ * (s : ℂ)
  let B' := fun ξ => D ξ * B ξ
  let F (A B : ℂ → ℂ) (t : ℝ) (ξ : ℂ) :=
    Complex.exp (boussinesqPacketRate (x + t • v) (z + t * s) ξ) *
      (A ξ + B ξ * ((z + t * s : ℝ) : ℂ))
  let Z := |z| + |s|
  let R := π * z
  let δ := min 1 (z / (2 * (1 + |s|)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hNew : boussinesqPacketDampedMoments A' B' := packet_derivative_damped_moments h v s
  have hMeas {A B : ℂ → ℂ} (hA : Measurable A) (hB : Measurable B) (t : ℝ) :
      AEStronglyMeasurable (F A B t) volume := by
    unfold F boussinesqPacketRate
    fun_prop
  have hAt0 : Integrable (F A B 0) := by
    simpa only [F, zero_smul, add_zero, zero_mul] using boussinesq_packet_integrable_of_pos h x hz
  have hBoundInt :
      Integrable (fun ξ : ℂ => (1 + Z) * (exp (-R * ‖ξ‖) * (‖A' ξ‖ + ‖B' ξ‖))) :=
    (hNew.2.2 R (by positivity)).const_mul (1 + Z)
  have hBound : ∀ᵐ ξ : ℂ ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      ‖F A' B' t ξ‖ ≤ (1 + Z) * (exp (-R * ‖ξ‖) * (‖A' ξ‖ + ‖B' ξ‖)) := by
    refine ae_of_all _ fun ξ t ht => packet_damped_bound A' B' _ ξ ?_ ?_
    all_goals
      have ht' : |t| < δ := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    · have htδ : |t| ≤ z / (2 * (1 + |s|)) := ht'.le.trans (min_le_right _ _)
      have hts : |t * s| ≤ z / 2 := by
        rw [abs_mul]
        have hBudget := (le_div_iff₀ (show 0 < 2 * (1 + |s|) by positivity)).mp htδ
        nlinarith only [hBudget, abs_nonneg t]
      have hDepth : z / 2 ≤ z + t * s := by linarith [neg_abs_le (t * s)]
      have h := mul_le_mul_of_nonneg_left hDepth (show 0 ≤ 2 * π by positivity)
      unfold R
      convert h using 1 <;> ring
    · have ht₁ : |t| ≤ 1 := ht'.le.trans (min_le_left _ _)
      have hts : |t * s| ≤ |s| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg s) ht₁
      unfold Z
      linarith only [abs_add_le z (t * s), hts]
  have hDiffInt := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) hδ)
    (Eventually.of_forall (hMeas h.1 h.2.1)) hAt0
    (hMeas hNew.1 hNew.2.1 0) hBound hBoundInt
    (ae_of_all _ fun ξ t _ => packet_integrand_hasDerivAt A B x v ξ z s t)).2
  exact ⟨hNew, by simpa only [F, boussinesqPacket, zero_smul, add_zero, zero_mul] using hDiffInt⟩

set_option maxHeartbeats 500000 in
/-- A first line derivative of the packet depends continuously on depth, including
at the boundary. The exponential moments make this a two-sided continuity statement. -/
theorem boussinesq_packet_derivative_continuous_depth {A B : ℂ → ℂ}
    (h : boussinesqPacketMoments A B) (x v : ℂ) (s : ℝ) :
    Continuous (fun z : ℝ =>
      deriv (fun t : ℝ => boussinesqPacket A B (x + t • v) (z + t * s)) 0) := by

  let D := boussinesqPacketRate v s
  let A' := fun ξ => D ξ * A ξ + B ξ * (s : ℂ)
  let B' := fun ξ => D ξ * B ξ
  have h' : boussinesqPacketMoments A' B' := (boussinesq_packet_hasDerivAt h x v 0 s).1
  have hEq : (fun z : ℝ => deriv (fun t : ℝ => boussinesqPacket A B (x + t • v) (z + t * s)) 0) =
      boussinesqPacket A' B' x :=
    funext fun z => (boussinesq_packet_hasDerivAt h x v z s).2.deriv
  rw [hEq]
  apply continuous_iff_continuousAt.mpr
  intro z
  have hAt : ContinuousAt (fun t : ℝ => boussinesqPacket A' B' x (z + t)) 0 := by
    simpa only [smul_zero, add_zero, mul_one] using
      (boussinesq_packet_hasDerivAt h' x 0 z 1).2.continuousAt
  have hShift : ContinuousAt (fun y : ℝ => y - z) z := by fun_prop
  have hAt' : ContinuousAt (fun t : ℝ => boussinesqPacket A' B' x (z + t)) ((fun y : ℝ => y - z) z) := by
    simpa only [sub_self] using hAt
  have hc := hAt'.comp' (f := fun y : ℝ => y - z) hShift
  simpa only [Function.comp_apply, add_comm z, sub_add_cancel] using hc

/-- Directional derivative along a horizontal direction v and depth direction s. -/
noncomputable def boussinesqLineDerivative (v : ℂ) (s : ℝ) (f : ℂ → ℝ → ℂ)
    (x : ℂ) (z : ℝ) : ℂ :=
  deriv (fun t : ℝ => f (x + t • v) (z + t * s)) 0

/-- Cartesian Laplacian of a complex displacement component. -/
noncomputable def boussinesqLaplacian (f : ℂ → ℝ → ℂ) (x : ℂ) (z : ℝ) : ℂ :=
  boussinesqLineDerivative 1 0 (boussinesqLineDerivative 1 0 f) x z +
  boussinesqLineDerivative Complex.I 0 (boussinesqLineDerivative Complex.I 0 f) x z +
  boussinesqLineDerivative 0 1 (boussinesqLineDerivative 0 1 f) x z

/-- The harmonic part of the packet exponential cancels in the actual Cartesian
Laplacian, leaving only the derivative of the affine depth coefficient. -/
theorem boussinesq_packet_laplacian {A B : ℂ → ℂ} (h : boussinesqPacketMoments A B)
    (x : ℂ) (z : ℝ) :
    boussinesqLaplacian (boussinesqPacket A B) x z =
      boussinesqPacket (fun ξ => Complex.ofReal (-(2 * (2 * π * ‖ξ‖))) * B ξ) 0 x z := by

  let D := boussinesqPacketRate
  let A' := fun v s ξ => D v s ξ * A ξ + B ξ * (s : ℂ)
  let B' := fun v s ξ => D v s ξ * B ξ
  let A'' := fun v s ξ => D v s ξ * A' v s ξ + B' v s ξ * (s : ℂ)
  let B'' := fun v s ξ => D v s ξ * B' v s ξ
  let Q := fun v s ξ => Complex.exp (D x z ξ) * (A'' v s ξ + B'' v s ξ * (z : ℂ))
  have hFirst (v : ℂ) (s : ℝ) : boussinesqLineDerivative v s (boussinesqPacket A B) =
      boussinesqPacket (A' v s) (B' v s) :=
    funext fun u => funext fun t => (boussinesq_packet_hasDerivAt h u v t s).2.deriv
  have hSecond (v : ℂ) (s : ℝ) : Integrable (Q v s) ∧
      boussinesqLineDerivative v s (boussinesqLineDerivative v s (boussinesqPacket A B)) x z =
        ∫ ξ : ℂ, Q v s ξ := by
    have h' : boussinesqPacketMoments (A' v s) (B' v s) :=
      (boussinesq_packet_hasDerivAt h x v z s).1
    have h'' := boussinesq_packet_hasDerivAt h' x v z s
    rw [hFirst]
    exact ⟨boussinesq_packet_integrable h''.1 x z, h''.2.deriv⟩
  have hXY : Integrable (fun ξ => Q 1 0 ξ + Q Complex.I 0 ξ) :=
    (hSecond 1 0).1.add (hSecond Complex.I 0).1
  unfold boussinesqLaplacian
  rw [(hSecond 1 0).2, (hSecond Complex.I 0).2, (hSecond 0 1).2,
    ← integral_add (hSecond 1 0).1 (hSecond Complex.I 0).1,
    ← integral_add hXY (hSecond 0 1).1]
  unfold boussinesqPacket
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => ?_
  have h1 : ⟪(1 : ℂ), ξ⟫_ℝ = ξ.re := by
    rw [real_inner_eq_re_inner ℂ]
    simp [RCLike.inner_apply]
  have hI : ⟪Complex.I, ξ⟫_ℝ = ξ.im := by
    rw [real_inner_eq_re_inner ℂ]
    simp [RCLike.inner_apply, Complex.mul_re]
  have hNorm : ξ.re ^ 2 + ξ.im ^ 2 = ‖ξ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hNormC : (ξ.re : ℂ) ^ 2 + (ξ.im : ℂ) ^ 2 = (‖ξ‖ : ℂ) ^ 2 := by exact_mod_cast hNorm
  have hD3 : D 0 1 ξ = -(2 * π * ‖ξ‖ : ℝ) := by
    simp [D, boussinesqPacketRate]
  push_cast at hD3
  have hNull : D 1 0 ξ ^ 2 + D Complex.I 0 ξ ^ 2 + D 0 1 ξ ^ 2 = 0 := by
    simp only [D, boussinesqPacketRate, h1, hI, inner_zero_left, mul_zero, zero_mul, mul_one,
      Complex.ofReal_zero, sub_zero, zero_sub]
    push_cast
    simp only [mul_pow, Complex.I_sq, neg_sq]
    linear_combination -(2 * (π : ℂ)) ^ 2 * hNormC
  unfold Q A'' B'' A' B'
  simp only [Complex.ofReal_zero, Complex.ofReal_one, Pi.zero_apply, mul_zero, mul_one,
    zero_mul, add_zero, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination Complex.exp (D x z ξ) * (A ξ + B ξ * (z : ℂ)) * hNull +
    2 * Complex.exp (D x z ξ) * B ξ * hD3

/-- At positive depth, the harmonic part of the packet exponential cancels in the actual Cartesian
Laplacian, leaving only the derivative of the affine depth coefficient. -/
theorem boussinesq_packet_laplacian_of_pos {A B : ℂ → ℂ} (h : boussinesqPacketDampedMoments A B)
    (x : ℂ) {z : ℝ} (hz : 0 < z) :
    boussinesqLaplacian (boussinesqPacket A B) x z =
      boussinesqPacket (fun ξ => Complex.ofReal (-(2 * (2 * π * ‖ξ‖))) * B ξ) 0 x z := by

  let D := boussinesqPacketRate
  let A' := fun v s ξ => D v s ξ * A ξ + B ξ * (s : ℂ)
  let B' := fun v s ξ => D v s ξ * B ξ
  let A'' := fun v s ξ => D v s ξ * A' v s ξ + B' v s ξ * (s : ℂ)
  let B'' := fun v s ξ => D v s ξ * B' v s ξ
  let Q := fun v s ξ => Complex.exp (D x z ξ) * (A'' v s ξ + B'' v s ξ * (z : ℂ))
  have hSecond (v : ℂ) (s : ℝ) : Integrable (Q v s) ∧
      boussinesqLineDerivative v s (boussinesqLineDerivative v s (boussinesqPacket A B)) x z =
        ∫ ξ : ℂ, Q v s ξ := by
    have h' : boussinesqPacketDampedMoments (A' v s) (B' v s) :=
      (boussinesq_packet_hasDerivAt_of_pos h x v hz s).1
    have h'' := boussinesq_packet_hasDerivAt_of_pos h' x v hz s
    have hNear : ∀ᶠ t : ℝ in 𝓝 0, 0 < z + t * s :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simpa using hz)
    have hFirst : (fun t : ℝ => boussinesqLineDerivative v s (boussinesqPacket A B)
          (x + t • v) (z + t * s)) =ᶠ[𝓝 0]
        (fun t : ℝ => boussinesqPacket (A' v s) (B' v s) (x + t • v) (z + t * s)) := by
      filter_upwards [hNear] with t ht
      exact (boussinesq_packet_hasDerivAt_of_pos h _ v ht s).2.deriv
    refine ⟨boussinesq_packet_integrable_of_pos h''.1 x hz, ?_⟩
    change deriv (fun t : ℝ => boussinesqLineDerivative v s (boussinesqPacket A B)
      (x + t • v) (z + t * s)) 0 = _
    rw [hFirst.deriv_eq]
    exact h''.2.deriv
  have hXY : Integrable (fun ξ => Q 1 0 ξ + Q Complex.I 0 ξ) :=
    (hSecond 1 0).1.add (hSecond Complex.I 0).1
  unfold boussinesqLaplacian
  rw [(hSecond 1 0).2, (hSecond Complex.I 0).2, (hSecond 0 1).2,
    ← integral_add (hSecond 1 0).1 (hSecond Complex.I 0).1,
    ← integral_add hXY (hSecond 0 1).1]
  unfold boussinesqPacket
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => ?_
  have h1 : ⟪(1 : ℂ), ξ⟫_ℝ = ξ.re := by
    rw [real_inner_eq_re_inner ℂ]
    simp [RCLike.inner_apply]
  have hI : ⟪Complex.I, ξ⟫_ℝ = ξ.im := by
    rw [real_inner_eq_re_inner ℂ]
    simp [RCLike.inner_apply, Complex.mul_re]
  have hNorm : ξ.re ^ 2 + ξ.im ^ 2 = ‖ξ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hNormC : (ξ.re : ℂ) ^ 2 + (ξ.im : ℂ) ^ 2 = (‖ξ‖ : ℂ) ^ 2 := by exact_mod_cast hNorm
  have hD3 : D 0 1 ξ = -(2 * π * ‖ξ‖ : ℝ) := by
    simp [D, boussinesqPacketRate]
  push_cast at hD3
  have hNull : D 1 0 ξ ^ 2 + D Complex.I 0 ξ ^ 2 + D 0 1 ξ ^ 2 = 0 := by
    simp only [D, boussinesqPacketRate, h1, hI, inner_zero_left, mul_zero, zero_mul, mul_one,
      Complex.ofReal_zero, sub_zero, zero_sub]
    push_cast
    simp only [mul_pow, Complex.I_sq, neg_sq]
    linear_combination -(2 * (π : ℂ)) ^ 2 * hNormC
  unfold Q A'' B'' A' B'
  simp only [Complex.ofReal_zero, Complex.ofReal_one, Pi.zero_apply, mul_zero, mul_one,
    zero_mul, add_zero, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination Complex.exp (D x z ξ) * (A ξ + B ξ * (z : ℂ)) * hNull +
    2 * Complex.exp (D x z ξ) * B ξ * hD3

end Coelestis.Elasticity
