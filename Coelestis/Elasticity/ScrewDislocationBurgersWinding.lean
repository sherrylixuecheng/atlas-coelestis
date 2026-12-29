import Coelestis.Elasticity.ScrewDislocation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# EA-05 · Burgers circulation on general off-core loops

The Volterra straight screw dislocation is represented by its Cartesian
displacement gradient. On any closed C¹ path in the perpendicular plane
that avoids the core, the native gradient circulation is the signed
Burgers parameter times the winding of the path about the core. The
angular lift is obtained by integrating the actual logarithmic derivative
of the path. The proof concerns a straight dislocation and paths avoiding
its core, including paths that cross the branch cut of the displacement.
-/

namespace Coelestis.Elasticity

open Set Filter MeasureTheory unitInterval
open scoped Topology

/-- Additive-circle representatives use the phase of the complex ratio to the
initial point, so both endpoints correspond to phase zero. -/
def ScrewBurgersCircleRep (z : ℝ → ℂ) (p : Path (0 : AddCircle (2 * Real.pi)) 0) : Prop :=
  ∀ t : I, ((AddCircle.toCircle (p t) : Circle) : ℂ) =
    (z t / z 0) / (‖z t / z 0‖ : ℂ)

/-- Circulation of the native Cartesian screw gradient along the complex path,
with its real and imaginary components as the two Cartesian coordinates. -/
noncomputable def screwBurgersCirculation (b : ℝ) (z : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    screwGradX b (z t).re (z t).im * (deriv z t).re +
      screwGradY b (z t).re (z t).im * (deriv z t).im

private lemma screw_log_derivative_continuousAt (z : ℝ → ℂ) (hz : ContDiff ℝ 1 z)
    (t : ℝ) (hNe : z t ≠ 0) : ContinuousAt (fun u => deriv z u / z u) t :=
  hz.continuous_deriv_one.continuousAt.div hz.continuous.continuousAt hNe

private lemma screw_log_primitive_hasDerivAt (z : ℝ → ℂ) (hz : ContDiff ℝ 1 z)
    (hNe : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun v => ∫ u in (0 : ℝ)..v, deriv z u / z u) (deriv z t / z t) t := by
  have hAt := screw_log_derivative_continuousAt z hz t (hNe t ht)
  have hMeas : Measurable (fun u => deriv z u / z u) :=
    hz.continuous_deriv_one.measurable.div hz.continuous.measurable
  apply intervalIntegral.integral_hasDerivAt_right _
    hMeas.aestronglyMeasurable.stronglyMeasurableAtFilter hAt
  apply ContinuousOn.intervalIntegrable_of_Icc ht.1
  intro v hv
  exact (screw_log_derivative_continuousAt z hz v (hNe v ⟨hv.1, hv.2.trans ht.2⟩)).continuousWithinAt

/-- Exponentiating the integral of the logarithmic derivative gives the ratio
to the initial position on a smooth off-core path. -/
theorem screw_log_derivative_primitive (z : ℝ → ℂ) (hz : ContDiff ℝ 1 z)
    (hNe : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Complex.exp (∫ u in (0 : ℝ)..t, deriv z u / z u) = z t / z 0 := by
  let H : ℝ → ℂ := fun v => ∫ u in (0 : ℝ)..v, deriv z u / z u
  let G : ℝ → ℂ := fun v => z v * Complex.exp (-H v)
  have hG (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : HasDerivAt G 0 v := by
    have hZ := (hz.differentiable (by decide) v).hasDerivAt
    have hH : HasDerivAt H (deriv z v / z v) v :=
      screw_log_primitive_hasDerivAt z hz hNe v hv
    have hFormula := hZ.fun_mul hH.neg.cexp
    change HasDerivAt G _ v at hFormula
    convert hFormula using 1
    field_simp [hNe v hv]
    <;> ring
  have hd : DifferentiableOn ℝ G (Icc (0 : ℝ) 1) :=
    fun v hv => (hG v hv).differentiableAt.differentiableWithinAt
  have hWithin (v : ℝ) (hv : v ∈ Ico (0 : ℝ) 1) :
      derivWithin G (Icc (0 : ℝ) 1) v = 0 :=
    (hG v ⟨hv.1, hv.2.le⟩).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one v ⟨hv.1, hv.2.le⟩)
  have hConst := constant_of_derivWithin_zero hd hWithin t ht
  change z t * Complex.exp (-H t) = z 0 * Complex.exp (-H 0) at hConst
  have hZero : H 0 = 0 := intervalIntegral.integral_same
  rw [hZero, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg] at hConst
  change Complex.exp (H t) = z t / z 0
  have h0 := hNe 0 (left_mem_Icc.mpr zero_le_one)
  have hzEq : z t = z 0 * Complex.exp (H t) :=
    (div_eq_iff (Complex.exp_ne_zero _)).1 (by simpa only [div_eq_mul_inv] using hConst)
  exact (eq_div_iff h0).2 ((mul_comm _ _).trans hzEq.symm)

private lemma screw_normalized_exp (w : ℂ) :
    Complex.exp ((w.im : ℂ) * Complex.I) =
      Complex.exp w / (‖Complex.exp w‖ : ℂ) := by
  have hFactor : Complex.exp w =
      (Real.exp w.re : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  rw [Complex.norm_exp, hFactor]
  have hNonzero : (Real.exp w.re : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  field_simp [hNonzero]
  <;> ring

private lemma screw_circulation_log_integral (b : ℝ) (z : ℝ → ℂ)
    (hInt : IntervalIntegrable (fun u => deriv z u / z u) volume (0 : ℝ) 1)
    (hNe : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0) :
    screwBurgersCirculation b z =
      (b / (2 * Real.pi)) * (∫ u in (0 : ℝ)..1, deriv z u / z u).im := by
  unfold screwBurgersCirculation
  have hPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      screwGradX b (z t).re (z t).im * (deriv z t).re +
        screwGradY b (z t).re (z t).im * (deriv z t).im =
      (b / (2 * Real.pi)) * (deriv z t / z t).im := by
    have hNorm := Complex.normSq_pos.mpr (hNe t ht)
    rw [Complex.normSq_apply] at hNorm
    have hDen : 0 < (z t).re ^ 2 + (z t).im ^ 2 := by simpa only [pow_two] using hNorm
    rw [screwGradX, screwGradY, Complex.div_im, Complex.normSq_apply]
    simp only [← pow_two]
    field_simp [Real.pi_ne_zero, hDen.ne']
    <;> ring
  trans ∫ u in (0 : ℝ)..1, (b / (2 * Real.pi)) * (deriv z u / z u).im
  · apply intervalIntegral.integral_congr
    intro t ht
    exact hPoint t (by simpa only [uIcc_of_le zero_le_one] using ht)
  · rw [intervalIntegral.integral_const_mul]
    exact congrArg (fun x : ℝ => (b / (2 * Real.pi)) * x)
      (Complex.imCLM.intervalIntegral_comp_comm hInt)

/-- The closed off-core path admits its unique based circle representation,
and circulation along the actual path equals its topological winding
multiplied by the signed Burgers parameter. -/
theorem screw_burgers_circulation_winding (b : ℝ) (z : ℝ → ℂ) (hz : ContDiff ℝ 1 z)
    (hClosed : z 1 = z 0) (hNe : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0) :
    letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos two_pos Real.pi_pos⟩
    (∃! p : Path (0 : AddCircle (2 * Real.pi)) 0,
      ScrewBurgersCircleRep z p) ∧
    (∀ p : Path (0 : AddCircle (2 * Real.pi)) 0,
      ScrewBurgersCircleRep z p →
      screwBurgersCirculation b z = b * (AddCircle.windingNumber (.of (.mk p)) : ℝ)) := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := mul_pos two_pos Real.pi_pos
  letI : Fact (0 < T) := ⟨hT⟩
  let H : ℝ → ℂ := fun v => ∫ u in (0 : ℝ)..v, deriv z u / z u
  have hH (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : HasDerivAt H (deriv z v / z v) v :=
    screw_log_primitive_hasDerivAt z hz hNe v hv
  have hHContinuous : ContinuousOn H (Icc (0 : ℝ) 1) :=
    fun v hv => (hH v hv).continuousAt.continuousWithinAt
  let A : C(I, ℝ) :=
    ⟨fun t => (H t).im, Complex.continuous_im.comp
      (continuousOn_iff_continuous_restrict.1 hHContinuous)⟩
  have hPhase (t : I) :
      (((AddCircle.toCircle (A t : AddCircle T)) : Circle) : ℂ) =
        (z t / z 0) / (‖z t / z 0‖ : ℂ) := by
    have hx := screw_log_derivative_primitive z hz hNe t t.property
    change Complex.exp (H t) = z t / z 0 at hx
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_self hT.ne', one_mul]
    change Complex.exp (((H t).im : ℂ) * Complex.I) =
      (z t / z 0) / (‖z t / z 0‖ : ℂ)
    rw [screw_normalized_exp, hx]
  have hOrigin (t : I) (ht : z t = z 0) : (A t : AddCircle T) = 0 := by
    apply AddCircle.injective_toCircle hT.ne'
    apply Circle.ext
    have h0 := hNe 0 (left_mem_Icc.mpr zero_le_one)
    rw [hPhase t, ht, div_self h0, norm_one, Complex.ofReal_one, div_one,
      AddCircle.toCircle_zero]
    rfl
  let p0 : Path (0 : AddCircle T) 0 :=
    { toFun := fun t => (A t : AddCircle T)
      continuous_toFun := (AddCircle.continuous_mk' T).comp A.continuous
      source' := hOrigin 0 rfl
      target' := hOrigin 1 hClosed }
  have hRep : ScrewBurgersCircleRep z p0 := hPhase
  have hLiftFor (p : Path (0 : AddCircle T) 0) (hp : ScrewBurgersCircleRep z p) :
      (fun x : ℝ => (x : AddCircle T)) ∘ A = (p : I → AddCircle T) := by
    funext t
    apply AddCircle.injective_toCircle hT.ne'
    exact Circle.ext ((hPhase t).trans (hp t).symm)
  refine ⟨⟨p0, hRep, ?_⟩, ?_⟩
  · intro p hp
    ext t
    exact (congrFun (hLiftFor p hp) t).symm
  intro p hp
  have hLift := hLiftFor p hp
  have hWind := AddCircle.windingNumber_eq_div p A hLift
  have hA0 : A 0 = 0 := by
    change (∫ u in (0 : ℝ)..0, deriv z u / z u).im = 0
    rw [intervalIntegral.integral_same, Complex.zero_im]
  have hA1 : A 1 = (H 1).im := rfl
  have hInt : IntervalIntegrable (fun u => deriv z u / z u) volume (0 : ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro t ht
    exact (screw_log_derivative_continuousAt z hz t (hNe t ht)).continuousWithinAt
  have hW : (AddCircle.windingNumber (.of (.mk p)) : ℝ) = (H 1).im / T := by
    rw [hA0, sub_zero, hA1] at hWind
    exact hWind
  rw [hW, screw_circulation_log_integral b z hInt hNe]
  change b / (2 * Real.pi) * (H 1).im = b * ((H 1).im / (2 * Real.pi))
  ring

end Coelestis.Elasticity
