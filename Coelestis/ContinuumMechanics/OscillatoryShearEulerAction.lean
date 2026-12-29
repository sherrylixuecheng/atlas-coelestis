import PalaisSmaleFailure2DEuler
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# FL-29 · Actual periodic shear loops for the flat Euler kinetic action

The configuration is the flat two-torus with physical angles of period 2π and normalized
Haar measure. Time lies in [0,1]. A physical tangent vector is represented by a complex
number whose real and imaginary parts are its two Cartesian components. The shears are
actual torus transformations with lift (x,y) ↦ (x + c a(t) sin(n y), y).
The kinetic action is half the squared norm of the square-integrable physical velocity.

For a differentiable velocity variation with the indicated time derivative of its ambient
tangent, the first variation follows by differentiating the kinetic action and integrating
by parts. The time boundary term vanishes even with free endpoint tangent values, since
the shear has zero endpoint velocity. The equivalent right-translated pairing uses Haar
preservation; the two coordinate norms are taken separately.

The flat periodic-lift Sobolev quantities use all two-dimensional Fourier modes and
the Bessel weight (1 + kₓ² + kᵧ²)^s. The analytic shear estimates apply at integer
s ≥ 1. The conventional Hilbert manifold of volume-preserving Hˢ diffeomorphisms requires
s > 2 in two dimensions. The results are in flat torus and velocity coordinates and do
not assert a theorem about all choices of metric on a diffeomorphism path manifold.

Catalogue id: FL-29. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.ContinuumMechanics

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Topology

local instance eulerShearPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨mul_pos two_pos Real.pi_pos⟩

/-- A circle in physical angle units. -/
abbrev EulerShearAngle := AddCircle (2 * Real.pi)

/-- The flat two-torus. -/
abbrev EulerShearTorus := EulerShearAngle × EulerShearAngle

/-- Normalized Haar measure on the flat two-torus. -/
def eulerShearHaar : Measure EulerShearTorus :=
  (AddCircle.haarAddCircle (T := 2 * Real.pi)).prod AddCircle.haarAddCircle

/-- Lebesgue time measure on the unit interval. -/
def eulerShearTime : Measure ℝ := volume.restrict (Ioc 0 1)

/-- Time times normalized spatial Haar measure. -/
def eulerShearSpaceTime : Measure (ℝ × EulerShearTorus) := eulerShearTime.prod eulerShearHaar

/-- The real Hilbert space of physical velocities in flat coordinates. -/
abbrev EulerShearVelocity := Lp ℂ 2 eulerShearSpaceTime

/-- The time profile and its first two derivatives. -/
def eulerShearProfile (t : ℝ) : ℝ := t ^ 2 * (1 - t) ^ 2

def eulerShearProfileD (t : ℝ) : ℝ := 2 * t - 6 * t ^ 2 + 4 * t ^ 3

def eulerShearProfileDD (t : ℝ) : ℝ := 2 - 12 * t + 12 * t ^ 2

/-- The actual periodic vertical sine wave, constructed on the quotient. -/
def eulerShearSine (n : ℕ) (y : EulerShearAngle) : ℝ := (AddCircle.fourier (n : ℤ) y).im

/-- The shear acts on torus points by addition in the horizontal physical angle. -/
def eulerShearMap (n : ℕ) (c t : ℝ) (p : EulerShearTorus) : EulerShearTorus :=
  (p.1 + (↑(c * eulerShearProfile t * eulerShearSine n p.2) : EulerShearAngle), p.2)

/-- The physical horizontal displacement in the periodic lift. -/
def eulerShearDisplacement (n : ℕ) (c t : ℝ) (p : EulerShearTorus) : ℂ :=
  (c * eulerShearProfile t * eulerShearSine n p.2 : ℝ)

/-- Velocity in the Cartesian frame. Its Eulerian version has the same formula. -/
def eulerShearVelocityField (n : ℕ) (c t : ℝ) (p : EulerShearTorus) : ℂ :=
  (c * eulerShearProfileD t * eulerShearSine n p.2 : ℝ)

/-- Kinetic action of the physical velocity in the flat metric. -/
def eulerShearKineticAction (v : EulerShearVelocity) : ℝ := ‖v‖ ^ 2 / 2

/-- The time-integrated acceleration pairing, after integrating the velocity pairing by parts. -/
def eulerShearVariation (n : ℕ) (c : ℝ) (w : ℝ → EulerShearTorus → ℂ) : ℝ :=
  -∫ q, c * eulerShearProfileDD q.1 * eulerShearSine n q.2.2 * (w q.1 q.2).re
    ∂eulerShearSpaceTime

/-- The right-translated tangent is evaluated at the inverse shear. -/
def eulerShearRightTangent (n : ℕ) (c : ℝ) (w : ℝ → EulerShearTorus → ℂ)
    (t : ℝ) (p : EulerShearTorus) : ℂ :=
  w t (eulerShearMap n (-c) t p)

/-- Full Fourier coefficient of one real Cartesian component on the flat torus. -/
def eulerShearFourierCoeff (f : EulerShearTorus → ℝ) (k : ℤ × ℤ) : ℂ :=
  ∫ p, AddCircle.fourier (-k.1) p.1 * AddCircle.fourier (-k.2) p.2 * (f p : ℂ)
    ∂eulerShearHaar

/-- The squared contribution of a mode to the two-component spatial Sobolev norm. -/
def eulerShearSobolevTerm (s : ℕ) (w : EulerShearTorus → ℂ) (k : ℤ × ℤ) : ℝ :=
  (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ s *
    (‖eulerShearFourierCoeff (fun p => (w p).re) k‖ ^ 2 +
      ‖eulerShearFourierCoeff (fun p => (w p).im) k‖ ^ 2)

/-- Squared spatial Sobolev norm on fields with summable weighted squares. -/
def eulerShearSpaceSobolevSq (s : ℕ) (w : EulerShearTorus → ℂ) : ℝ :=
  ∑' k, eulerShearSobolevTerm s w k

/-- Squared spacetime L² norm of a physical vector field. -/
def eulerShearL2Sq (w : ℝ → EulerShearTorus → ℂ) : ℝ :=
  ∫ q, ‖w q.1 q.2‖ ^ 2 ∂eulerShearSpaceTime

/-- The temporal integral of the squared spatial Sobolev norm. -/
def eulerShearTimeSobolevSq (s : ℕ) (w : ℝ → EulerShearTorus → ℂ) : ℝ :=
  ∫ t, eulerShearSpaceSobolevSq s (w t) ∂eulerShearTime

/-- The small-amplitude family uses the inverse integer power of the frequency. -/
def eulerShearSmallAmplitude (n s : ℕ) : ℝ := ((n : ℝ) ^ s)⁻¹

/-- Cauchy condition for a sequence represented by its squared distances. -/
def eulerShearCauchySq (dSq : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, dSq i j < ε

local notation "ν" => (AddCircle.haarAddCircle (T := 2 * Real.pi))

local instance shearFiniteTime : IsFiniteMeasure eulerShearTime := by unfold eulerShearTime; infer_instance

local instance shearFiniteHaar : IsFiniteMeasure eulerShearHaar := by unfold eulerShearHaar; infer_instance

local instance shearFiniteSpaceTime : IsFiniteMeasure eulerShearSpaceTime := by
  unfold eulerShearSpaceTime
  infer_instance

private theorem shear_continuous_sine (n : ℕ) : Continuous (eulerShearSine n) :=
  Complex.continuous_im.comp (AddCircle.fourier (n : ℤ)).continuous

private theorem shear_sine_coe (n : ℕ) (y : ℝ) :
    eulerShearSine n (y : EulerShearAngle) = Real.sin ((n : ℝ) * y) := by
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  rw [eulerShearSine, AddCircle.fourier_coe_apply]
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ) * (y : ℂ) /
      (((2 * Real.pi : ℝ) : ℂ)) = (((n : ℝ) * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [hπ]
  rw [h, Complex.exp_ofReal_mul_I_im]

private theorem shear_profile_deriv (t : ℝ) : HasDerivAt eulerShearProfile (eulerShearProfileD t) t := by
  convert ((hasDerivAt_id t).pow 2).mul (((hasDerivAt_id t).const_sub 1).pow 2) using 1
  · rfl
  · norm_num [eulerShearProfileD, id]
    ring

private theorem shear_profile_deriv₂ (t : ℝ) : HasDerivAt eulerShearProfileD (eulerShearProfileDD t) t := by
  convert (((hasDerivAt_id t).const_mul 2).sub (((hasDerivAt_id t).pow 2).const_mul 6)).add
    (((hasDerivAt_id t).pow 3).const_mul 4) using 1
  · funext x
    simp [eulerShearProfileD]
  · norm_num [eulerShearProfileDD, id]
    ring

private theorem shear_map_continuous (n : ℕ) (c : ℝ) :
    Continuous (fun q : ℝ × EulerShearTorus => eulerShearMap n c q.1 q.2) := by
  have hs : Continuous (fun q : ℝ × EulerShearTorus => eulerShearSine n q.2.2) :=
    (shear_continuous_sine n).comp continuous_snd.snd
  have ha : Continuous eulerShearProfile := by unfold eulerShearProfile; fun_prop
  have hd : Continuous (fun q : ℝ × EulerShearTorus =>
      c * eulerShearProfile q.1 * eulerShearSine n q.2.2) :=
    ((ha.comp continuous_fst).const_mul c).mul hs
  exact (continuous_snd.fst.add ((AddCircle.continuous_mk' _).comp hd)).prodMk continuous_snd.snd

private theorem shear_inverse (n : ℕ) (c t : ℝ) :
    Function.LeftInverse (eulerShearMap n (-c) t) (eulerShearMap n c t) := by
  intro p
  simp [eulerShearMap]

private theorem shear_inverse_right (n : ℕ) (c t : ℝ) :
    Function.RightInverse (eulerShearMap n (-c) t) (eulerShearMap n c t) := by
  intro p
  simp [eulerShearMap]

private theorem shear_map_continuous_at (n : ℕ) (c t : ℝ) :
    Continuous (eulerShearMap n c t) := by
  have hd : Continuous (fun p : EulerShearTorus =>
      c * eulerShearProfile t * eulerShearSine n p.2) :=
    ((shear_continuous_sine n).comp continuous_snd).const_mul _
  unfold eulerShearMap
  exact (continuous_fst.add ((AddCircle.continuous_mk' (2 * Real.pi)).comp hd)).prodMk continuous_snd

private def shearHomeomorph (n : ℕ) (c t : ℝ) : EulerShearTorus ≃ₜ EulerShearTorus where
  toFun := eulerShearMap n c t
  invFun := eulerShearMap n (-c) t
  left_inv := shear_inverse n c t
  right_inv := shear_inverse_right n c t
  continuous_toFun := shear_map_continuous_at n c t
  continuous_invFun := shear_map_continuous_at n (-c) t

private theorem shear_haar (n : ℕ) (c t : ℝ) :
    MeasurePreserving (eulerShearMap n c t) eulerShearHaar eulerShearHaar := by
  have hm : Measurable (eulerShearMap n c t) := (shear_map_continuous_at n c t).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  change Measure.prod ν ν (eulerShearMap n c t ⁻¹' s) = Measure.prod ν ν s
  rw [Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hs]
  apply lintegral_congr
  intro y
  let d : EulerShearAngle := ↑(c * eulerShearProfile t * eulerShearSine n y)
  change ν ((fun x : EulerShearAngle => x + d) ⁻¹'
    ((fun x : EulerShearAngle => (x, y)) ⁻¹' s)) = _
  exact measure_preimage_add_right ν d _

/-- The quotient shear has the claimed physical lift, explicit inverse, normalized Haar
preservation, and the endpoint identities needed for fixed and free loops. -/
theorem oscillatory_shear_geometry (n : ℕ) (c : ℝ) :
    (∀ y : ℝ, eulerShearSine n (y : EulerShearAngle) = Real.sin ((n : ℝ) * y)) ∧
    (∀ t, Function.LeftInverse (eulerShearMap n (-c) t) (eulerShearMap n c t)) ∧
    (∀ t, Function.RightInverse (eulerShearMap n (-c) t) (eulerShearMap n c t)) ∧
    (∀ t, MeasurePreserving (eulerShearMap n c t) eulerShearHaar eulerShearHaar) ∧
    eulerShearMap n c 0 = id ∧ eulerShearMap n c 1 = id ∧
    eulerShearVelocityField n c 0 = 0 ∧ eulerShearVelocityField n c 1 = 0 ∧
    (∀ t p, HasDerivAt (fun r => eulerShearDisplacement n c r p)
      (eulerShearVelocityField n c t p) t) := by
  refine ⟨shear_sine_coe n, shear_inverse n c, ?_, shear_haar n c, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (shearHomeomorph n c t).right_inv
  · funext p
    norm_num [eulerShearMap, eulerShearProfile]
  · funext p
    norm_num [eulerShearMap, eulerShearProfile]
  · funext p
    norm_num [eulerShearVelocityField, eulerShearProfileD]
  · funext p
    norm_num [eulerShearVelocityField, eulerShearProfileD]
  · intro t p
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (((shear_profile_deriv t).const_mul c).mul_const (eulerShearSine n p.2))

private theorem shear_time_integral (f : ℝ → ℝ) :
    ∫ t, f t ∂eulerShearTime = ∫ t in (0 : ℝ)..1, f t :=
  (intervalIntegral.integral_of_le zero_le_one).symm

private theorem shear_time_integral_antiderivative (f F : ℝ → ℝ) (hc : Continuous f)
    (hF : ∀ t, HasDerivAt F (f t) t) :
    ∫ t, f t ∂eulerShearTime = F 1 - F 0 := by
  rw [shear_time_integral]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hc.intervalIntegrable ..)

/-- Time averages of the actual shear profile, velocity profile, and acceleration profile. -/
theorem oscillatory_shear_profile_integrals :
    (∫ t, (eulerShearProfile t) ^ 2 ∂eulerShearTime) = 1 / 630 ∧
    (∫ t, (eulerShearProfileD t) ^ 2 ∂eulerShearTime) = 2 / 105 ∧
    (∫ t, (eulerShearProfileDD t) ^ 2 ∂eulerShearTime) = 4 / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · let F := fun t : ℝ => (1/5) * t ^ 5 + (-2/3) * t ^ 6 + (6/7) * t ^ 7 + (-1/2) * t ^ 8 + (1/9) * t ^ 9
    rw [shear_time_integral_antiderivative _ F (by unfold eulerShearProfile; fun_prop)]
    · norm_num [F]
    · intro t
      convert (((((((hasDerivAt_id t).pow 5).const_mul (1/5)).add
          (((hasDerivAt_id t).pow 6).const_mul (-2/3))).add
          (((hasDerivAt_id t).pow 7).const_mul (6/7))).add
          (((hasDerivAt_id t).pow 8).const_mul (-1/2))).add
          (((hasDerivAt_id t).pow 9).const_mul (1/9))) using 1
      · funext y
        simp [F]
      · norm_num [eulerShearProfile, id]
        ring
  · let F := fun t : ℝ => (4/3) * t ^ 3 + (-6) * t ^ 4 + (52/5) * t ^ 5 + (-8) * t ^ 6 + (16/7) * t ^ 7
    rw [shear_time_integral_antiderivative _ F (by unfold eulerShearProfileD; fun_prop)]
    · norm_num [F]
    · intro t
      convert (((((((hasDerivAt_id t).pow 3).const_mul (4/3)).add
          (((hasDerivAt_id t).pow 4).const_mul (-6))).add
          (((hasDerivAt_id t).pow 5).const_mul (52/5))).add
          (((hasDerivAt_id t).pow 6).const_mul (-8))).add
          (((hasDerivAt_id t).pow 7).const_mul (16/7))) using 1
      · funext y
        simp [F]
      · norm_num [eulerShearProfileD, id]
        ring
  · let F := fun t : ℝ => (4) * t ^ 1 + (-24) * t ^ 2 + (64) * t ^ 3 + (-72) * t ^ 4 + (144/5) * t ^ 5
    rw [shear_time_integral_antiderivative _ F (by unfold eulerShearProfileDD; fun_prop)]
    · norm_num [F]
    · intro t
      convert (((((((hasDerivAt_id t).pow 1).const_mul (4)).add
          (((hasDerivAt_id t).pow 2).const_mul (-24))).add
          (((hasDerivAt_id t).pow 3).const_mul (64))).add
          (((hasDerivAt_id t).pow 4).const_mul (-72))).add
          (((hasDerivAt_id t).pow 5).const_mul (144/5))) using 1
      · funext y
        simp [F]
      · norm_num [eulerShearProfileDD, id]
        ring

private theorem shear_memLp_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × EulerShearTorus → E} (hf : Continuous f) (p : ENNReal) :
    MemLp f p eulerShearSpaceTime := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ : IsCompact (univ : Set EulerShearTorus))).exists_bound_of_continuousOn
      (f := f) hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  change ∀ᵐ q ∂eulerShearTime.prod eulerShearHaar, ‖f q‖ ≤ C
  rw [Measure.ae_prod_iff_ae_ae (isClosed_le hf.norm continuous_const).measurableSet]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))]
    with t ht
  exact ae_of_all _ fun x => hC (t, x) ⟨Ioc_subset_Icc_self ht, mem_univ x⟩

private theorem shear_memLp_of_continuous_time {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 eulerShearTime := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))]
    with t ht
  exact hC t (Ioc_subset_Icc_self ht)

private theorem shear_fourier_mean (k : ℤ) :
    ∫ y, AddCircle.fourier k y ∂ν = if k = 0 then 1 else 0 := by
  have h := congrFun (AddCircle.fourierCoeff_fourier (T := 2 * Real.pi) k) 0
  simpa [AddCircle.fourierCoeff, Pi.single_apply, eq_comm] using h

private theorem shear_sine_fourier_expression (n : ℕ) (y : EulerShearAngle) :
    (eulerShearSine n y : ℂ) =
      (-Complex.I / 2) * (AddCircle.fourier (n : ℤ) y - AddCircle.fourier (-(n : ℤ)) y) := by
  rw [eulerShearSine, AddCircle.fourier_neg]
  have h : (-Complex.I / 2) = ⟨0, -(1 / 2)⟩ := by
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  rw [h]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]; ring

private theorem shear_sine_pairing (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    ∫ y, eulerShearSine n y * eulerShearSine m y ∂ν = if n = m then 1 / 2 else 0 := by
  have hind (k : ℤ) : Integrable (AddCircle.fourier (T := 2 * Real.pi) k) ν :=
    (AddCircle.fourier _).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal (μ := ν) (f := fun y => eulerShearSine n y * eulerShearSine m y)]
  simp_rw [Complex.ofReal_mul, shear_sine_fourier_expression]
  have hf (y : EulerShearAngle) :
      (-Complex.I / 2) * (AddCircle.fourier (n : ℤ) y - AddCircle.fourier (-(n : ℤ)) y) *
        ((-Complex.I / 2) * (AddCircle.fourier (m : ℤ) y - AddCircle.fourier (-(m : ℤ)) y)) =
      (-Complex.I / 2) ^ 2 *
        (AddCircle.fourier ((n : ℤ) + m) y - AddCircle.fourier ((n : ℤ) - m) y -
          AddCircle.fourier (-(n : ℤ) + m) y + AddCircle.fourier (-(n : ℤ) - m) y) := by
    simp only [sub_eq_add_neg, AddCircle.fourier_add]
    ring
  simp_rw [hf]
  let a := fun y : EulerShearAngle => AddCircle.fourier ((n : ℤ) + m) y
  let b := fun y : EulerShearAngle => AddCircle.fourier ((n : ℤ) - m) y
  let c := fun y : EulerShearAngle => AddCircle.fourier (-(n : ℤ) + m) y
  let d := fun y : EulerShearAngle => AddCircle.fourier (-(n : ℤ) - m) y
  have ha : Integrable a ν := hind _
  have hb : Integrable b ν := hind _
  have hc : Integrable c ν := hind _
  have hd : Integrable d ν := hind _
  have hI : (∫ y, a y - b y - c y + d y ∂ν) =
      (∫ y, a y ∂ν) - (∫ y, b y ∂ν) - (∫ y, c y ∂ν) + (∫ y, d y ∂ν) := by
    calc
      _ = (∫ y, a y - b y - c y ∂ν) + ∫ y, d y ∂ν := integral_add ((ha.sub hb).sub hc) hd
      _ = _ := by
        have habc : (∫ y, a y - b y - c y ∂ν) = (∫ y, a y - b y ∂ν) - ∫ y, c y ∂ν :=
          integral_sub (ha.sub hb) hc
        rw [habc, integral_sub ha hb]
  rw [integral_const_mul, hI]
  dsimp only [a, b, c, d]
  simp_rw [shear_fourier_mean]
  have hPlus : (n : ℤ) + m ≠ 0 := by omega
  have hMinus : -(n : ℤ) - m ≠ 0 := by omega
  by_cases h : n = m
  · subst m
    simp [hPlus, hMinus, neg_add_cancel]
    ring_nf
    norm_num [Complex.I_sq]
  · have hnm : (n : ℤ) - m ≠ 0 := by omega
    have hmn : -(n : ℤ) + m ≠ 0 := by omega
    simp [h, hPlus, hMinus, hnm, hmn]

private theorem shear_spatial_vertical_integral {f : EulerShearAngle → ℝ} :
    ∫ x, f x.2 ∂eulerShearHaar = ∫ y, f y ∂ν := by
  change (∫ x : EulerShearTorus, f x.2 ∂(Measure.prod ν ν)) = _
  have h : (∫ p : EulerShearTorus, (1 : ℝ) * f p.2 ∂(Measure.prod ν ν)) =
      (∫ _ : EulerShearAngle, (1 : ℝ) ∂ν) * ∫ y, f y ∂ν :=
    integral_prod_mul (fun _ => 1) f
  simpa using h

private theorem shear_pairing_torus (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    ∫ p, eulerShearSine n p.2 * eulerShearSine m p.2 ∂eulerShearHaar =
      if n = m then 1 / 2 else 0 :=
  shear_spatial_vertical_integral.trans (shear_sine_pairing n m hn hm)

private theorem shear_fubini_separated (f : ℝ → ℝ) (g : EulerShearTorus → ℝ) :
    ∫ q, f q.1 * g q.2 ∂eulerShearSpaceTime =
      (∫ t, f t ∂eulerShearTime) * (∫ p, g p ∂eulerShearHaar) :=
  integral_prod_mul f g

private theorem shear_norm_sq_integral (v : EulerShearVelocity) :
    ‖v‖ ^ 2 = ∫ q, ‖v q‖ ^ 2 ∂eulerShearSpaceTime := by
  rw [← real_inner_self_eq_norm_sq v, MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-- Exact normalized kinetic action for the true shear velocity. -/
theorem oscillatory_shear_kinetic_action (n : ℕ) (hn : 0 < n) (c : ℝ)
    (v : EulerShearVelocity)
    (hv : ∀ᵐ q ∂eulerShearSpaceTime, v q = eulerShearVelocityField n c q.1 q.2) :
    eulerShearKineticAction v = c ^ 2 / 210 := by
  have hForm : (∫ q, ‖v q‖ ^ 2 ∂eulerShearSpaceTime) =
      ∫ q, (c ^ 2 * eulerShearProfileD q.1 ^ 2) * eulerShearSine n q.2.2 ^ 2
        ∂eulerShearSpaceTime := by
    apply integral_congr_ae
    filter_upwards [hv] with q hq
    rw [hq, eulerShearVelocityField, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hSine : (∫ p, eulerShearSine n p.2 ^ 2 ∂eulerShearHaar) = 1 / 2 := by
    simpa [pow_two] using shear_pairing_torus n n hn hn
  rw [eulerShearKineticAction, shear_norm_sq_integral, hForm,
    shear_fubini_separated (fun t => c ^ 2 * eulerShearProfileD t ^ 2)
      (fun p => eulerShearSine n p.2 ^ 2),
    integral_const_mul, oscillatory_shear_profile_integrals.2.1, hSine]
  ring

private theorem shear_time_pairing_parts (g dg : ℝ → ℝ) (hg : Continuous g) (hdg : Continuous dg)
    (hDiff : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (dg t) t) :
    (∫ t, eulerShearProfileD t * dg t ∂eulerShearTime) =
      -∫ t, eulerShearProfileDD t * g t ∂eulerShearTime := by
  have hD : Continuous eulerShearProfileD := by unfold eulerShearProfileD; fun_prop
  have hDD : Continuous eulerShearProfileDD := by unfold eulerShearProfileDD; fun_prop
  rw [shear_time_integral, shear_time_integral]
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) hD.continuousOn hg.continuousOn
    (fun t _ => shear_profile_deriv₂ t)
    (fun t ht => hDiff t (by simpa using ht))
    (hDD.intervalIntegrable ..) (hdg.intervalIntegrable ..)
  norm_num [eulerShearProfileD] at hParts ⊢
  exact hParts

/-- The actual derivative of the kinetic action for any differentiable curve of velocity
fields whose tangent is the time derivative of the stated ambient variation. No endpoint
condition on the variation is needed because the base endpoint velocities vanish. -/
theorem oscillatory_shear_first_variation (n : ℕ) (c : ℝ)
    (velocity : ℝ → EulerShearVelocity) (dVelocity : EulerShearVelocity)
    (w dw : ℝ → EulerShearTorus → ℂ)
    (hW : Continuous (Function.uncurry w)) (hDW : Continuous (Function.uncurry dw))
    (hTime : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ p, HasDerivAt (fun r => w r p) (dw t p) t)
    (hVel : ∀ᵐ q ∂eulerShearSpaceTime, velocity 0 q = eulerShearVelocityField n c q.1 q.2)
    (hDVel : ∀ᵐ q ∂eulerShearSpaceTime, dVelocity q = dw q.1 q.2)
    (hDiff : HasDerivAt velocity dVelocity 0) :
    HasDerivAt (fun ε => eulerShearKineticAction (velocity ε)) (eulerShearVariation n c w) 0 := by
  have hDerivative : HasDerivAt (fun ε => eulerShearKineticAction (velocity ε))
      (inner ℝ (velocity 0) dVelocity) 0 := by
    unfold eulerShearKineticAction
    convert hDiff.norm_sq.div_const 2 using 1
    ring
  convert hDerivative using 1
  rw [MeasureTheory.L2.inner_def]
  have hInn :
      ∫ q, inner ℝ (velocity 0 q) (dVelocity q) ∂eulerShearSpaceTime =
        ∫ q, c * eulerShearProfileD q.1 * eulerShearSine n q.2.2 * (dw q.1 q.2).re
          ∂eulerShearSpaceTime := by
    apply integral_congr_ae
    filter_upwards [hVel, hDVel] with q hq hq'
    rw [hq, hq', eulerShearVelocityField]
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    ring
  rw [hInn, eulerShearVariation]
  let f₁ := fun q : ℝ × EulerShearTorus =>
    c * eulerShearProfileD q.1 * eulerShearSine n q.2.2 * (dw q.1 q.2).re
  let f₂ := fun q : ℝ × EulerShearTorus =>
    c * eulerShearProfileDD q.1 * eulerShearSine n q.2.2 * (w q.1 q.2).re
  have hS : Continuous (fun q : ℝ × EulerShearTorus => eulerShearSine n q.2.2) :=
    (shear_continuous_sine n).comp continuous_snd.snd
  have hF₁ : Continuous f₁ := by dsimp [f₁, eulerShearProfileD]; fun_prop
  have hF₂ : Continuous f₂ := by dsimp [f₂, eulerShearProfileDD]; fun_prop
  change -(∫ q, f₂ q ∂eulerShearSpaceTime) = ∫ q, f₁ q ∂eulerShearSpaceTime
  rw [eulerShearSpaceTime, integral_prod_symm f₂ ((shear_memLp_of_continuous hF₂ 1).integrable le_rfl),
    integral_prod_symm f₁ ((shear_memLp_of_continuous hF₁ 1).integrable le_rfl), ← integral_neg]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  have hTimeRe (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun r => (w r p).re) (dw t p).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hTime t ht p)
  have hParts := shear_time_pairing_parts (fun t => (w t p).re) (fun t => (dw t p).re)
    (Complex.continuous_re.comp (hW.comp (continuous_id.prodMk continuous_const)))
    (Complex.continuous_re.comp (hDW.comp (continuous_id.prodMk continuous_const))) hTimeRe
  dsimp only [f₁, f₂]
  rw [show (fun t => c * eulerShearProfileD t * eulerShearSine n p.2 * (dw t p).re) =
    (fun t => (c * eulerShearSine n p.2) * (eulerShearProfileD t * (dw t p).re)) by
      funext t; ring]
  rw [show (fun t => c * eulerShearProfileDD t * eulerShearSine n p.2 * (w t p).re) =
    (fun t => (c * eulerShearSine n p.2) * (eulerShearProfileDD t * (w t p).re)) by
      funext t; ring]
  rw [integral_const_mul, integral_const_mul, hParts]
  ring

/-- The same first variation expressed in ambient and right-translated coordinates. -/
theorem oscillatory_shear_right_variation (n : ℕ) (c : ℝ)
    (w : ℝ → EulerShearTorus → ℂ) (hW : Continuous (Function.uncurry w)) :
    eulerShearVariation n c (eulerShearRightTangent n c w) = eulerShearVariation n c w := by
  let f := fun q : ℝ × EulerShearTorus =>
    c * eulerShearProfileDD q.1 * eulerShearSine n q.2.2 * (w q.1 q.2).re
  let Ψ := fun q : ℝ × EulerShearTorus => (q.1, eulerShearMap n (-c) q.1 q.2)
  have hS : Continuous (fun q : ℝ × EulerShearTorus => eulerShearSine n q.2.2) :=
    (shear_continuous_sine n).comp continuous_snd.snd
  have hF : Continuous f := by dsimp [f, eulerShearProfileDD]; fun_prop
  have hΨ : Continuous Ψ := continuous_fst.prodMk (shear_map_continuous n (-c))
  change -(∫ q, (f ∘ Ψ) q ∂eulerShearSpaceTime) = -(∫ q, f q ∂eulerShearSpaceTime)
  rw [eulerShearSpaceTime, integral_prod (f ∘ Ψ) ((shear_memLp_of_continuous (hF.comp hΨ) 1).integrable le_rfl),
    integral_prod f ((shear_memLp_of_continuous hF 1).integrable le_rfl)]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro t
  exact MeasurePreserving.integral_comp (shear_haar n (-c) t)
    (shearHomeomorph n (-c) t).toMeasurableEquiv.measurableEmbedding (fun p => f (t, p))

private theorem shear_real_cauchy_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  let F := hf.toLp f
  let G := hg.toLp g
  have hFG : inner ℝ F G = ∫ x, f x * g x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
    simp [RCLike.inner_apply, mul_comm]
  have hF : ‖F‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq F, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hG : ‖G‖ ^ 2 = ∫ x, g x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq G, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [← hFG, ← hF, ← hG, ← mul_pow, ← sq_abs (inner ℝ F G)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm F G) _

/-- The weak dual bound against the native spacetime L² norm of an ambient tangent. -/
theorem oscillatory_shear_weak_variation_bound (n : ℕ) (hn : 0 < n) (c : ℝ)
    (w : ℝ → EulerShearTorus → ℂ) (hW : Continuous (Function.uncurry w)) :
    eulerShearVariation n c w ^ 2 ≤ (2 / 5) * c ^ 2 * eulerShearL2Sq w := by
  let a := fun q : ℝ × EulerShearTorus => c * eulerShearProfileDD q.1 * eulerShearSine n q.2.2
  let b := fun q : ℝ × EulerShearTorus => (w q.1 q.2).re
  have hS : Continuous (fun q : ℝ × EulerShearTorus => eulerShearSine n q.2.2) :=
    (shear_continuous_sine n).comp continuous_snd.snd
  have hA : Continuous a := by dsimp [a, eulerShearProfileDD]; fun_prop
  have hB : Continuous b := Complex.continuous_re.comp hW
  have hA2 : ∫ q, a q ^ 2 ∂eulerShearSpaceTime = (2 / 5) * c ^ 2 := by
    have hf (q : ℝ × EulerShearTorus) :
        a q ^ 2 = (c ^ 2 * eulerShearProfileDD q.1 ^ 2) * eulerShearSine n q.2.2 ^ 2 := by
      dsimp [a]
      ring
    simp_rw [hf]
    rw [shear_fubini_separated (fun t => c ^ 2 * eulerShearProfileDD t ^ 2)
      (fun p => eulerShearSine n p.2 ^ 2), integral_const_mul, oscillatory_shear_profile_integrals.2.2]
    have hMode : ∫ p, eulerShearSine n p.2 ^ 2 ∂eulerShearHaar = 1 / 2 := by
      simpa [pow_two] using shear_pairing_torus n n hn hn
    rw [hMode]
    ring
  have hB2 : (∫ q, b q ^ 2 ∂eulerShearSpaceTime) ≤ eulerShearL2Sq w := by
    apply integral_mono (shear_memLp_of_continuous hB 2).integrable_sq
      ((memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).1 (shear_memLp_of_continuous hW 2))
    intro q
    change (b q) ^ 2 ≤ ‖w q.1 q.2‖ ^ 2
    rw [← sq_abs (b q)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  change (-(∫ q, a q * b q ∂eulerShearSpaceTime)) ^ 2 ≤ _
  rw [neg_sq]
  refine (shear_real_cauchy_sq (shear_memLp_of_continuous hA 2)
    (shear_memLp_of_continuous hB 2)).trans ?_
  rw [hA2]
  exact mul_le_mul_of_nonneg_left hB2 (by positivity)

private theorem shear_fourier_im_pair (n : ℕ) (w : EulerShearTorus → ℂ) (hW : Continuous w) :
    (eulerShearFourierCoeff (fun p => (w p).re) (0, (n : ℤ))).im =
      -(∫ p, eulerShearSine n p.2 * (w p).re ∂eulerShearHaar) ∧
    (eulerShearFourierCoeff (fun p => (w p).re) (0, -(n : ℤ))).im =
      ∫ p, eulerShearSine n p.2 * (w p).re ∂eulerShearHaar := by
  have hint (k : ℤ) : Integrable (fun p : EulerShearTorus =>
      AddCircle.fourier k p.2 * ((w p).re : ℂ)) eulerShearHaar := by
    have hc := ((AddCircle.fourier (T := 2 * Real.pi) k).continuous.comp continuous_snd).mul
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hW))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · simp only [eulerShearFourierCoeff, neg_zero, AddCircle.fourier_zero, one_mul]
    have h := (integral_im (hint (-(n : ℤ)))).symm
    rw [← integral_neg]
    refine h.trans ?_
    apply integral_congr_ae
    apply ae_of_all
    intro p
    change (AddCircle.fourier (-(n : ℤ)) p.2 * ((w p).re : ℂ)).im =
      -(eulerShearSine n p.2 * (w p).re)
    rw [AddCircle.fourier_neg]
    simp [eulerShearSine, Complex.mul_im]
  · simp only [eulerShearFourierCoeff, neg_zero, neg_neg, AddCircle.fourier_zero, one_mul]
    have h := (integral_im (hint (n : ℤ))).symm
    simpa [eulerShearSine, Complex.mul_im] using h

private theorem shear_spatial_mode_bound (n : ℕ) (hn : 0 < n) (s : ℕ)
    (w : EulerShearTorus → ℂ) (hW : Continuous w)
    (hSum : Summable (eulerShearSobolevTerm s w)) :
    (∫ p, eulerShearSine n p.2 * (w p).re ∂eulerShearHaar) ^ 2 ≤
      eulerShearSpaceSobolevSq s w / (2 * (1 + (n : ℝ) ^ 2) ^ s) := by
  let kp : ℤ × ℤ := (0, n)
  let km : ℤ × ℤ := (0, -(n : ℤ))
  have hne : kp ≠ km := by
    intro h
    have he := congrArg Prod.snd h
    change (n : ℤ) = -(n : ℤ) at he
    omega
  have hP := hSum.sum_le_tsum {kp, km} (fun k _ => by unfold eulerShearSobolevTerm; positivity)
  rw [Finset.sum_pair hne] at hP
  let j := ∫ p, eulerShearSine n p.2 * (w p).re ∂eulerShearHaar
  let weight := (1 + (n : ℝ) ^ 2) ^ s
  have hWeight : 0 < weight := by dsimp [weight]; positivity
  have hIm := shear_fourier_im_pair n w hW
  have hMode (k : ℤ × ℤ) (hk : k = kp ∨ k = km) :
      weight * j ^ 2 ≤ eulerShearSobolevTerm s w k := by
    have hWt : (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ s = weight := by
      rcases hk with rfl | rfl <;> simp [kp, km, weight]
    have hImSq : (eulerShearFourierCoeff (fun p => (w p).re) k).im ^ 2 = j ^ 2 := by
      rcases hk with rfl | rfl
      · rw [show kp = (0, (n : ℤ)) from rfl, hIm.1, neg_sq]
      · exact congrArg (fun r : ℝ => r ^ 2) hIm.2
    rw [eulerShearSobolevTerm, hWt, ← hImSq]
    apply mul_le_mul_of_nonneg_left _ hWeight.le
    have hone := pow_le_pow_left₀ (abs_nonneg _)
      (Complex.abs_im_le_norm (eulerShearFourierCoeff (fun p => (w p).re) k)) 2
    rw [sq_abs] at hone
    exact hone.trans (le_add_of_nonneg_right (sq_nonneg _))
  apply (le_div_iff₀ (mul_pos two_pos hWeight)).2
  calc
    j ^ 2 * (2 * weight) = weight * j ^ 2 + weight * j ^ 2 := by ring
    _ ≤ _ := (add_le_add (hMode kp (Or.inl rfl)) (hMode km (Or.inr rfl))).trans hP

/-- The full two-dimensional Sobolev norm controls the pairing through its two vertical
Fourier modes at (0,n) and (0,-n), with the exact inverse Bessel weight. -/
theorem oscillatory_shear_strong_variation_bound (n : ℕ) (hn : 0 < n) (s : ℕ) (c : ℝ)
    (w : ℝ → EulerShearTorus → ℂ) (hW : Continuous (Function.uncurry w))
    (hSummable : ∀ᵐ t ∂eulerShearTime, Summable (eulerShearSobolevTerm s (w t)))
    (hFinite : Integrable (fun t => eulerShearSpaceSobolevSq s (w t)) eulerShearTime) :
    eulerShearVariation n c w ^ 2 ≤
      ((2 / 5) * c ^ 2 / (1 + (n : ℝ) ^ 2) ^ s) * eulerShearTimeSobolevSq s w := by
  let a := fun t => c * eulerShearProfileDD t
  let b := fun t => ∫ p, eulerShearSine n p.2 * (w t p).re ∂eulerShearHaar
  let weight := (1 + (n : ℝ) ^ 2) ^ s
  have hWeight : 0 < weight := by dsimp [weight]; positivity
  have hA : Continuous a := by dsimp [a, eulerShearProfileDD]; fun_prop
  have hS : Continuous (fun q : ℝ × EulerShearTorus => eulerShearSine n q.2.2) :=
    (shear_continuous_sine n).comp continuous_snd.snd
  let g := fun q : ℝ × EulerShearTorus => eulerShearSine n q.2.2 * (w q.1 q.2).re
  have hG : Continuous g := hS.mul (Complex.continuous_re.comp hW)
  have hB : AEStronglyMeasurable b eulerShearTime :=
    (shear_memLp_of_continuous hG 1).aestronglyMeasurable.integral_prod_right'
  have hBsq : ∀ᵐ t ∂eulerShearTime,
      b t ^ 2 ≤ eulerShearSpaceSobolevSq s (w t) / (2 * weight) := by
    filter_upwards [hSummable] with t ht
    exact shear_spatial_mode_bound n hn s (w t)
      (hW.comp (continuous_const.prodMk continuous_id)) ht
  have hMajor : Integrable (fun t => eulerShearSpaceSobolevSq s (w t) / (2 * weight)) eulerShearTime :=
    hFinite.div_const _
  have hBint : Integrable (fun t => b t ^ 2) eulerShearTime := by
    apply hMajor.mono' (hB.pow 2)
    filter_upwards [hBsq] with t ht
    change ‖b t ^ 2‖ ≤ _
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (b t))] using ht
  have hBintLe : (∫ t, b t ^ 2 ∂eulerShearTime) ≤ eulerShearTimeSobolevSq s w / (2 * weight) := by
    rw [eulerShearTimeSobolevSq, ← integral_div]
    exact integral_mono_ae hBint hMajor hBsq
  have hA2 : (∫ t, a t ^ 2 ∂eulerShearTime) = (4 / 5) * c ^ 2 := by
    simp_rw [a, mul_pow]
    rw [integral_const_mul, oscillatory_shear_profile_integrals.2.2]
    ring
  have hAG : Continuous (fun q : ℝ × EulerShearTorus => a q.1 * g q) :=
    (hA.comp continuous_fst).mul hG
  have hVar : eulerShearVariation n c w = -∫ t, a t * b t ∂eulerShearTime := by
    rw [eulerShearVariation]
    congr 1
    calc
      _ = (∫ q, a q.1 * g q ∂eulerShearSpaceTime) := by
        apply integral_congr_ae
        exact ae_of_all _ fun q => by dsimp [a, g]; ring
      _ = _ := ?_
    rw [eulerShearSpaceTime, integral_prod _ ((shear_memLp_of_continuous hAG 1).integrable le_rfl)]
    simp_rw [integral_const_mul]
    rfl
  rw [hVar, neg_sq]
  refine (shear_real_cauchy_sq (shear_memLp_of_continuous_time hA)
    ((memLp_two_iff_integrable_sq hB).2 hBint)).trans ?_
  rw [hA2]
  calc
    (4 / 5) * c ^ 2 * (∫ t, b t ^ 2 ∂eulerShearTime) ≤
        (4 / 5) * c ^ 2 * (eulerShearTimeSobolevSq s w / (2 * weight)) :=
      mul_le_mul_of_nonneg_left hBintLe (by positivity)
    _ = _ := by dsimp [weight]; ring

/-- The coefficients of the weak and strong squared dual estimates tend to zero for
the small-amplitude family, and the strong coefficient does so for unit amplitude. -/
theorem oscillatory_shear_dual_coefficients_tendsto (s : ℕ) (hs : 1 ≤ s) :
    Tendsto (fun n : ℕ => (2 / 5) * eulerShearSmallAmplitude n s ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      (2 / 5) * eulerShearSmallAmplitude n s ^ 2 / (1 + (n : ℝ) ^ 2) ^ s) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (2 / 5) / (1 + (n : ℝ) ^ 2) ^ s) atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPower (m : ℕ) (hm : 0 < m) :
      Tendsto (fun n : ℕ => (n : ℝ) ^ m) atTop atTop := (tendsto_pow_atTop hm.ne').comp hNat
  have hSmall : Tendsto (fun n : ℕ => eulerShearSmallAmplitude n s) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hPower s (by omega))
  have hWeight : Tendsto (fun n : ℕ => (1 + (n : ℝ) ^ 2) ^ s) atTop atTop :=
    (tendsto_pow_atTop (by omega : s ≠ 0)).comp
      (tendsto_const_nhds.add_atTop (hPower 2 (by omega)))
  have hInv : Tendsto (fun n : ℕ => ((1 + (n : ℝ) ^ 2) ^ s)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hWeight
  have hWeak : Tendsto (fun n : ℕ => (2 / 5) * eulerShearSmallAmplitude n s ^ 2) atTop (𝓝 0) := by
    simpa using (hSmall.pow 2).const_mul (2 / 5)
  refine ⟨hWeak, ?_, ?_⟩
  · simpa [div_eq_mul_inv] using hWeak.mul hInv
  · simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul ((2 : ℝ) * 5⁻¹)

private theorem shear_vertical_sine_coeff (n : ℕ) (k : ℤ × ℤ) :
    eulerShearFourierCoeff (fun p => eulerShearSine n p.2) k =
      if k.1 = 0 then (-Complex.I / 2) *
        ((if k.2 = (n : ℤ) then 1 else 0) - (if k.2 = -(n : ℤ) then 1 else 0)) else 0 := by
  let fx := AddCircle.fourier (T := 2 * Real.pi) (-k.1)
  let fy := fun y : EulerShearAngle =>
    AddCircle.fourier (-k.2) y * (eulerShearSine n y : ℂ)
  have hSep : eulerShearFourierCoeff (fun p => eulerShearSine n p.2) k =
      (∫ x, fx x ∂ν) * (∫ y, fy y ∂ν) := by
    unfold eulerShearFourierCoeff
    simp_rw [mul_assoc]
    exact integral_prod_mul fx fy
  have hInt (j : ℤ) : Integrable (AddCircle.fourier (T := 2 * Real.pi) j) ν :=
    (AddCircle.fourier _).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hY : (∫ y, fy y ∂ν) = (-Complex.I / 2) *
      ((if k.2 = (n : ℤ) then 1 else 0) - (if k.2 = -(n : ℤ) then 1 else 0)) := by
    have hPoint (y : EulerShearAngle) : fy y = (-Complex.I / 2) *
        (AddCircle.fourier (-k.2 + (n : ℤ)) y - AddCircle.fourier (-k.2 - (n : ℤ)) y) := by
      simp only [fy, shear_sine_fourier_expression, sub_eq_add_neg, AddCircle.fourier_add]
      ring
    simp_rw [hPoint]
    rw [integral_const_mul, integral_sub (hInt _) (hInt _), shear_fourier_mean, shear_fourier_mean]
    have hPlus : -k.2 + (n : ℤ) = 0 ↔ k.2 = (n : ℤ) := by omega
    have hMinus : -k.2 - (n : ℤ) = 0 ↔ k.2 = -(n : ℤ) := by omega
    simp only [hPlus, hMinus]
  rw [hSep, hY]
  change (∫ x, AddCircle.fourier (-k.1) x ∂ν) * _ = _
  rw [shear_fourier_mean]
  by_cases h : k.1 = 0 <;> simp [h]

private theorem shear_combination_coeff (n m : ℕ) (A B : ℝ) (k : ℤ × ℤ) :
    eulerShearFourierCoeff (fun p => A * eulerShearSine n p.2 - B * eulerShearSine m p.2) k =
      (A : ℂ) * eulerShearFourierCoeff (fun p => eulerShearSine n p.2) k -
      (B : ℂ) * eulerShearFourierCoeff (fun p => eulerShearSine m p.2) k := by
  let f := fun p : EulerShearTorus =>
    AddCircle.fourier (-k.1) p.1 * AddCircle.fourier (-k.2) p.2
  let g := fun (j : ℕ) (p : EulerShearTorus) => f p * (eulerShearSine j p.2 : ℂ)
  have hCont (j : ℕ) : Continuous (g j) :=
    (((AddCircle.fourier _).continuous.comp continuous_fst).mul
      ((AddCircle.fourier _).continuous.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp ((shear_continuous_sine j).comp continuous_snd))
  have hInt (j : ℕ) : Integrable (g j) eulerShearHaar :=
    (hCont j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ p, f p * ((A * eulerShearSine n p.2 - B * eulerShearSine m p.2 : ℝ) : ℂ)
      ∂eulerShearHaar) = (A : ℂ) * (∫ p, g n p ∂eulerShearHaar) -
    (B : ℂ) * (∫ p, g m p ∂eulerShearHaar)
  have hPoint (p : EulerShearTorus) :
      f p * ((A * eulerShearSine n p.2 - B * eulerShearSine m p.2 : ℝ) : ℂ) =
        (A : ℂ) * g n p - (B : ℂ) * g m p := by
    dsimp [g]
    push_cast
    ring
  simp_rw [hPoint]
  rw [integral_sub ((hInt n).const_mul _) ((hInt m).const_mul _), integral_const_mul, integral_const_mul]

private theorem shear_spatial_two_modes (s n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hnm : n ≠ m) (A B : ℝ) :
    let w := fun p : EulerShearTorus => ((A * eulerShearSine n p.2 - B * eulerShearSine m p.2 : ℝ) : ℂ)
    Summable (eulerShearSobolevTerm s w) ∧
      eulerShearSpaceSobolevSq s w =
        (A ^ 2 * (1 + (n : ℝ) ^ 2) ^ s + B ^ 2 * (1 + (m : ℝ) ^ 2) ^ s) / 2 := by
  classical
  let pₙ : ℤ × ℤ := (0, n)
  let qₙ : ℤ × ℤ := (0, -(n : ℤ))
  let pₘ : ℤ × ℤ := (0, m)
  let qₘ : ℤ × ℤ := (0, -(m : ℤ))
  let S : Finset (ℤ × ℤ) := {pₙ, qₙ, pₘ, qₘ}
  let w := fun p : EulerShearTorus =>
    ((A * eulerShearSine n p.2 - B * eulerShearSine m p.2 : ℝ) : ℂ)
  have hnmZ : (n : ℤ) ≠ (m : ℤ) := by exact_mod_cast hnm
  have hnn : (n : ℤ) ≠ -(n : ℤ) := by omega
  have hmm : (m : ℤ) ≠ -(m : ℤ) := by omega
  have hnM : (n : ℤ) ≠ -(m : ℤ) := by omega
  have hmN : (m : ℤ) ≠ -(n : ℤ) := by omega
  have hNM : -(n : ℤ) ≠ -(m : ℤ) := by omega
  have hValue (k : ℤ × ℤ) : eulerShearSobolevTerm s w k =
      (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ s *
        ‖(A : ℂ) * eulerShearFourierCoeff (fun p => eulerShearSine n p.2) k -
          (B : ℂ) * eulerShearFourierCoeff (fun p => eulerShearSine m p.2) k‖ ^ 2 := by
    have hzero : eulerShearFourierCoeff (fun _ => 0) k = 0 := by simp [eulerShearFourierCoeff]
    simp [eulerShearSobolevTerm, w, hzero, shear_combination_coeff]
  have hOutside (k : ℤ × ℤ) (hk : k ∉ S) : eulerShearSobolevTerm s w k = 0 := by
    rw [hValue, shear_vertical_sine_coeff, shear_vertical_sine_coeff]
    by_cases h0 : k.1 = 0
    · have hSign (j : ℤ) (hj : (0, j) ∈ S) : k.2 ≠ j := by
        intro h
        apply hk
        have he : k = (0, j) := Prod.ext h0 h
        simpa [he] using hj
      simp [h0, hSign (n : ℤ) (by simp [S, pₙ]), hSign (-(n : ℤ)) (by simp [S, qₙ]),
        hSign (m : ℤ) (by simp [S, pₘ]), hSign (-(m : ℤ)) (by simp [S, qₘ])]
    · simp [h0]
  change Summable (eulerShearSobolevTerm s w) ∧ _
  refine ⟨summable_of_ne_finset_zero hOutside, ?_⟩
  change (∑' k, eulerShearSobolevTerm s w k) = _
  rw [tsum_eq_sum hOutside]
  have h₁ : pₙ ∉ ({qₙ, pₘ, qₘ} : Finset (ℤ × ℤ)) := by
    simp [pₙ, qₙ, pₘ, qₘ, hnn, hnmZ, hnM]
  have h₂ : qₙ ∉ ({pₘ, qₘ} : Finset (ℤ × ℤ)) := by
    simp [qₙ, pₘ, qₘ, hmN.symm, hNM]
  have h₃ : pₘ ∉ ({qₘ} : Finset (ℤ × ℤ)) := by simp [pₘ, qₘ, hmm]
  rw [show S = insert pₙ (insert qₙ (insert pₘ {qₘ})) from rfl, Finset.sum_insert h₁,
    Finset.sum_insert h₂, Finset.sum_insert h₃, Finset.sum_singleton]
  simp [hValue, shear_vertical_sine_coeff, pₙ, qₙ, pₘ, qₘ, hnn, hnn.symm, hmm, hmm.symm, hnmZ,
    hnmZ.symm, hnM, hnM.symm, hmN, hmN.symm, hNM, hNM.symm]
  ring_nf
  rw [sq_abs, sq_abs]

/-- Distinct actual shear modes have the exact squared separation of their real periodic
lifts, both for displacements and for their time derivatives. -/
theorem oscillatory_shear_periodic_lift_separation (s n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hnm : n ≠ m) (c d : ℝ) :
    let W := c ^ 2 * (1 + (n : ℝ) ^ 2) ^ s + d ^ 2 * (1 + (m : ℝ) ^ 2) ^ s
    let q := fun t p => eulerShearDisplacement n c t p - eulerShearDisplacement m d t p
    let v := fun t p => eulerShearVelocityField n c t p - eulerShearVelocityField m d t p
    (∀ t, Summable (eulerShearSobolevTerm s (q t)) ∧ Summable (eulerShearSobolevTerm s (v t))) ∧
    eulerShearTimeSobolevSq s q = W / 1260 ∧
    eulerShearTimeSobolevSq s q + eulerShearTimeSobolevSq s v = 13 * W / 1260 := by
  let W := c ^ 2 * (1 + (n : ℝ) ^ 2) ^ s + d ^ 2 * (1 + (m : ℝ) ^ 2) ^ s
  let q := fun t p => eulerShearDisplacement n c t p - eulerShearDisplacement m d t p
  let v := fun t p => eulerShearVelocityField n c t p - eulerShearVelocityField m d t p
  have h (a : ℝ → ℝ) (t : ℝ) := shear_spatial_two_modes s n m hn hm hnm (c * a t) (d * a t)
  have hQ (t : ℝ) : Summable (eulerShearSobolevTerm s (q t)) ∧
      eulerShearSpaceSobolevSq s (q t) = (W / 2) * eulerShearProfile t ^ 2 := by
    simp only [q, eulerShearDisplacement, ← Complex.ofReal_sub]
    refine ⟨(h eulerShearProfile t).1, (h eulerShearProfile t).2.trans ?_⟩
    dsimp [W]
    ring
  have hV (t : ℝ) : Summable (eulerShearSobolevTerm s (v t)) ∧
      eulerShearSpaceSobolevSq s (v t) = (W / 2) * eulerShearProfileD t ^ 2 := by
    simp only [v, eulerShearVelocityField, ← Complex.ofReal_sub]
    refine ⟨(h eulerShearProfileD t).1, (h eulerShearProfileD t).2.trans ?_⟩
    dsimp [W]
    ring
  refine ⟨fun t => ⟨(hQ t).1, (hV t).1⟩, ?_, ?_⟩
  · change eulerShearTimeSobolevSq s q = W / 1260
    simp_rw [eulerShearTimeSobolevSq, fun t => (hQ t).2, integral_const_mul,
      oscillatory_shear_profile_integrals.1]
    ring
  · change eulerShearTimeSobolevSq s q + eulerShearTimeSobolevSq s v = 13 * W / 1260
    simp_rw [eulerShearTimeSobolevSq, fun t => (hQ t).2, fun t => (hV t).2, integral_const_mul,
      oscillatory_shear_profile_integrals.1, oscillatory_shear_profile_integrals.2.1]
    ring

private theorem shear_l2_spatial_two_modes (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hnm : n ≠ m) (A B : ℝ) :
    ∫ p : EulerShearTorus, (A * eulerShearSine n p.2 - B * eulerShearSine m p.2) ^ 2
      ∂eulerShearHaar = (A ^ 2 + B ^ 2) / 2 := by
  let f := fun p : EulerShearTorus => eulerShearSine n p.2
  let g := fun p : EulerShearTorus => eulerShearSine m p.2
  have hf : Continuous f := (shear_continuous_sine n).comp continuous_snd
  have hg : Continuous g := (shear_continuous_sine m).comp continuous_snd
  have hi (u : EulerShearTorus → ℝ) (hu : Continuous u) : Integrable u eulerShearHaar :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ p, (A * f p - B * g p) ^ 2 ∂eulerShearHaar = _
  have hex (p : EulerShearTorus) : (A * f p - B * g p) ^ 2 =
      A ^ 2 * (f p * f p) - (2 * A * B) * (f p * g p) + B ^ 2 * (g p * g p) := by ring
  simp_rw [hex]
  have ha : Integrable (fun p => A ^ 2 * (f p * f p)) eulerShearHaar :=
    hi _ ((hf.mul hf).const_mul _)
  have hab : Integrable (fun p => (2 * A * B) * (f p * g p)) eulerShearHaar :=
    hi _ ((hf.mul hg).const_mul _)
  have hb : Integrable (fun p => B ^ 2 * (g p * g p)) eulerShearHaar :=
    hi _ ((hg.mul hg).const_mul _)
  have hInt : (∫ p, A ^ 2 * (f p * f p) - (2 * A * B) * (f p * g p) +
      B ^ 2 * (g p * g p) ∂eulerShearHaar) =
      (∫ p, A ^ 2 * (f p * f p) ∂eulerShearHaar) -
        (∫ p, (2 * A * B) * (f p * g p) ∂eulerShearHaar) +
        (∫ p, B ^ 2 * (g p * g p) ∂eulerShearHaar) := by
    calc
      _ = (∫ p, A ^ 2 * (f p * f p) - (2 * A * B) * (f p * g p) ∂eulerShearHaar) +
          (∫ p, B ^ 2 * (g p * g p) ∂eulerShearHaar) := integral_add (ha.sub hab) hb
      _ = _ := by rw [integral_sub ha hab]
  rw [hInt]
  simp_rw [integral_const_mul]
  dsimp only [f, g]
  rw [shear_pairing_torus n n hn hn, shear_pairing_torus n m hn hm, shear_pairing_torus m m hm hm]
  simp [hnm]
  ring

private theorem shear_lift_l2 (a : ℝ → ℝ) (ha : Continuous a) (n m : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hnm : n ≠ m) (c d : ℝ) :
    eulerShearL2Sq (fun t p => ((c * a t * eulerShearSine n p.2 -
      d * a t * eulerShearSine m p.2 : ℝ) : ℂ)) =
      ((c ^ 2 + d ^ 2) / 2) * (∫ t, a t ^ 2 ∂eulerShearTime) := by
  let U := fun q : ℝ × EulerShearTorus =>
    (c * a q.1 * eulerShearSine n q.2.2 - d * a q.1 * eulerShearSine m q.2.2) ^ 2
  have hs (j : ℕ) : Continuous (fun q : ℝ × EulerShearTorus => eulerShearSine j q.2.2) :=
    (shear_continuous_sine j).comp continuous_snd.snd
  have hU : Continuous U := by
    dsimp [U]
    exact (((ha.comp continuous_fst).const_mul c).mul (hs n) |>.sub
      (((ha.comp continuous_fst).const_mul d).mul (hs m))).pow 2
  simp only [eulerShearL2Sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change (∫ x, U x ∂eulerShearSpaceTime) = _
  rw [eulerShearSpaceTime, integral_prod U ((shear_memLp_of_continuous hU 1).integrable le_rfl)]
  simp_rw [U, shear_l2_spatial_two_modes n m hn hm hnm]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by ring

private theorem shear_dist_unwrapped (n m : ℕ) (c d : ℝ) (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (p : EulerShearTorus) :
    dist (eulerShearMap n c t p) (eulerShearMap m d t p) =
      ‖eulerShearDisplacement n c t p - eulerShearDisplacement m d t p‖ := by
  let u := c * eulerShearProfile t * eulerShearSine n p.2
  let v := d * eulerShearProfile t * eulerShearSine m p.2
  have hProfile : 0 ≤ eulerShearProfile t ∧ eulerShearProfile t ≤ 1 / 16 := by
    rw [eulerShearProfile, ← mul_pow]
    refine ⟨sq_nonneg _, ?_⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have ht' : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    exact (pow_le_pow_left₀ h0 ht' 2).trans_eq (by norm_num)
  have hSine (j : ℕ) : |eulerShearSine j p.2| ≤ 1 := by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective p.2
    rw [← hy, shear_sine_coe]
    exact Real.abs_sin_le_one _
  have habs (j : ℕ) (z : ℝ) (hz : |z| ≤ 1) :
      |z * eulerShearProfile t * eulerShearSine j p.2| ≤ 1 / 16 := by
    simp only [abs_mul, abs_of_nonneg hProfile.1]
    have h := mul_le_mul (mul_le_mul hz hProfile.2 hProfile.1 zero_le_one) (hSine j)
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * (1 / 16))
    norm_num at h ⊢
    exact h
  have hDiff : |u - v| ≤ Real.pi := by
    have hBound := (abs_sub_le u 0 v).trans (add_le_add (by simpa [u] using habs n c hc)
      (by simpa [v, abs_neg, abs_sub_comm] using habs m d hd))
    linarith [Real.pi_gt_three]
  rw [Prod.dist_eq]
  change max (dist (p.1 + (u : EulerShearAngle)) (p.1 + (v : EulerShearAngle)))
    (dist p.2 p.2) = ‖(u : ℂ) - (v : ℂ)‖
  rw [dist_self, max_eq_left dist_nonneg, dist_eq_norm]
  rw [add_sub_add_left_eq_sub, ← AddCircle.coe_sub, ← Complex.ofReal_sub, Complex.norm_real]
  exact (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (mul_ne_zero two_ne_zero Real.pi_ne_zero)).2
    (by simpa [abs_of_pos (mul_pos two_pos Real.pi_pos)] using hDiff)

/-- The actual quotient metric has exactly the lifted L² separation at the small
physical displacements of the two families. The time derivatives have the stated
additional separation in the periodic lift. -/
theorem oscillatory_shear_torus_separation (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hnm : n ≠ m) (c d : ℝ) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    let q := fun t p => eulerShearDisplacement n c t p - eulerShearDisplacement m d t p
    let v := fun t p => eulerShearVelocityField n c t p - eulerShearVelocityField m d t p
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ p,
      dist (eulerShearMap n c t p) (eulerShearMap m d t p) = ‖q t p‖) ∧
    (∫ x, dist (eulerShearMap n c x.1 x.2) (eulerShearMap m d x.1 x.2) ^ 2
       ∂eulerShearSpaceTime) = (c ^ 2 + d ^ 2) / 1260 ∧
    eulerShearL2Sq q + eulerShearL2Sq v = 13 * (c ^ 2 + d ^ 2) / 1260 := by
  let q := fun t p => eulerShearDisplacement n c t p - eulerShearDisplacement m d t p
  let v := fun t p => eulerShearVelocityField n c t p - eulerShearVelocityField m d t p
  have hQ : eulerShearL2Sq q = (c ^ 2 + d ^ 2) / 1260 := by
    have h := shear_lift_l2 eulerShearProfile (by unfold eulerShearProfile; fun_prop) n m hn hm hnm c d
    rw [oscillatory_shear_profile_integrals.1] at h
    simp only [q, eulerShearDisplacement, ← Complex.ofReal_sub]
    rw [h]
    ring
  have hV : eulerShearL2Sq v = (c ^ 2 + d ^ 2) / 105 := by
    have h := shear_lift_l2 eulerShearProfileD (by unfold eulerShearProfileD; fun_prop) n m hn hm hnm c d
    rw [oscillatory_shear_profile_integrals.2.1] at h
    simp only [v, eulerShearVelocityField, ← Complex.ofReal_sub]
    rw [h]
    ring
  refine ⟨shear_dist_unwrapped n m c d hc hd, ?_, ?_⟩
  · have hEq : (∫ x, dist (eulerShearMap n c x.1 x.2) (eulerShearMap m d x.1 x.2) ^ 2
        ∂eulerShearSpaceTime) = eulerShearL2Sq q := by
      apply integral_congr_ae
      change ∀ᵐ x ∂eulerShearTime.prod eulerShearHaar, _ = _
      have hTime : ∀ᵐ x : ℝ × EulerShearTorus ∂eulerShearTime.prod eulerShearHaar,
          x.1 ∈ Icc (0 : ℝ) 1 := by
        rw [Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)]
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))]
          with t ht
        exact ae_of_all _ fun _ => Ioc_subset_Icc_self ht
      filter_upwards [hTime] with x hx
      rw [shear_dist_unwrapped n m c d hc hd x.1 hx x.2]
    exact hEq.trans hQ
  · change eulerShearL2Sq q + eulerShearL2Sq v = _
    rw [hQ, hV]
    ring

/-- The actual mode velocity represents an element of the kinetic Hilbert space. -/
theorem oscillatory_shear_velocity_in_l2 (n : ℕ) (c : ℝ) :
    ∃ v : EulerShearVelocity,
      ∀ᵐ q ∂eulerShearSpaceTime, v q = eulerShearVelocityField n c q.1 q.2 := by
  have hD : Continuous eulerShearProfileD := by unfold eulerShearProfileD; fun_prop
  have hs : Continuous (fun q : ℝ × EulerShearTorus => eulerShearSine n q.2.2) :=
    (shear_continuous_sine n).comp continuous_snd.snd
  let f := fun q : ℝ × EulerShearTorus => eulerShearVelocityField n c q.1 q.2
  have hf : Continuous f := Complex.continuous_ofReal.comp (((hD.comp continuous_fst).const_mul c).mul hs)
  have hMem := shear_memLp_of_continuous hf 2
  exact ⟨hMem.toLp f, hMem.coeFn_toLp⟩

private theorem shear_weight_scaled (n s : ℕ) (hn : 0 < n) :
    let W := eulerShearSmallAmplitude n s ^ 2 * (1 + (n : ℝ) ^ 2) ^ s
    1 ≤ W ∧ W ≤ (2 : ℝ) ^ s := by
  have hPower : 0 < (n : ℝ) ^ (2 * s) := pow_pos (by exact_mod_cast hn) _
  have hLow : (n : ℝ) ^ (2 * s) ≤ (1 + (n : ℝ) ^ 2) ^ s := by
    have h := PalaisSmaleFailure2DEuler.n_pow_2s_le_sobolevWeight n s
    simp only [PalaisSmaleFailure2DEuler.sobolevWeight, ← pow_two] at h
    exact_mod_cast h
  have hHigh : (1 + (n : ℝ) ^ 2) ^ s ≤ (2 : ℝ) ^ s * (n : ℝ) ^ (2 * s) := by
    have h := PalaisSmaleFailure2DEuler.sobolevWeight_le_two_pow_mul n s hn
    simp only [PalaisSmaleFailure2DEuler.sobolevWeight, ← pow_two] at h
    exact_mod_cast h
  have hW : eulerShearSmallAmplitude n s ^ 2 * (1 + (n : ℝ) ^ 2) ^ s =
      (1 + (n : ℝ) ^ 2) ^ s / (n : ℝ) ^ (2 * s) := by
    rw [eulerShearSmallAmplitude, inv_pow, pow_mul, pow_right_comm _ 2 s, div_eq_mul_inv, mul_comm]
  rw [hW]
  exact ⟨(le_div_iff₀ hPower).2 (by simpa using hLow), (div_le_iff₀ hPower).2 hHigh⟩

/-- The inverse-power family is bounded and separated in the periodic-lift Sobolev
path norms. The unit-amplitude family is separated by the actual torus L² metric. -/
theorem oscillatory_shear_family_bounds (s : ℕ) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hnm : n ≠ m) :
    let c := eulerShearSmallAmplitude n s
    let d := eulerShearSmallAmplitude m s
    let q := fun t p => eulerShearDisplacement n c t p - eulerShearDisplacement m d t p
    let v := fun t p => eulerShearVelocityField n c t p - eulerShearVelocityField m d t p
    eulerShearTimeSobolevSq s (eulerShearDisplacement n c) +
        eulerShearTimeSobolevSq s (eulerShearVelocityField n c) ≤ (13 / 1260) * (2 : ℝ) ^ s ∧
    1 / 630 ≤ eulerShearTimeSobolevSq s q ∧
    13 / 630 ≤ eulerShearTimeSobolevSq s q + eulerShearTimeSobolevSq s v ∧
    (∫ x, dist (eulerShearMap n 1 x.1 x.2) (eulerShearMap m 1 x.1 x.2) ^ 2
      ∂eulerShearSpaceTime) = 1 / 630 := by
  let c := eulerShearSmallAmplitude n s
  let d := eulerShearSmallAmplitude m s
  let A := c ^ 2 * (1 + (n : ℝ) ^ 2) ^ s
  let B := d ^ 2 * (1 + (m : ℝ) ^ 2) ^ s
  have hA : 1 ≤ A ∧ A ≤ (2 : ℝ) ^ s := shear_weight_scaled n s hn
  have hB : 1 ≤ B ∧ B ≤ (2 : ℝ) ^ s := shear_weight_scaled m s hm
  have hSep := oscillatory_shear_periodic_lift_separation s n m hn hm hnm c d
  have hNorm := (oscillatory_shear_periodic_lift_separation s n m hn hm hnm c 0).2.2
  simp only [eulerShearDisplacement, eulerShearVelocityField, zero_mul, Complex.ofReal_zero,
    sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hNorm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change eulerShearTimeSobolevSq s (eulerShearDisplacement n c) +
      eulerShearTimeSobolevSq s (eulerShearVelocityField n c) ≤ _
    change eulerShearTimeSobolevSq s (eulerShearDisplacement n c) +
      eulerShearTimeSobolevSq s (eulerShearVelocityField n c) = _ at hNorm
    rw [hNorm]
    change 13 * A / 1260 ≤ (13 / 1260) * (2 : ℝ) ^ s
    linarith [hA.2]
  · rw [hSep.2.1]
    change 1 / 630 ≤ (A + B) / 1260
    linarith [hA.1, hB.1]
  · rw [hSep.2.2]
    change 13 / 630 ≤ 13 * (A + B) / 1260
    linarith [hA.1, hB.1]
  · convert (oscillatory_shear_torus_separation n m hn hm hnm 1 1 (by norm_num) (by norm_num)).2.1
      using 1
    norm_num

private theorem shear_not_cauchy_of_uniform_sep (dSq : ℕ → ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hSep : ∀ i j : ℕ, i < j → δ ≤ dSq i j) : ¬ eulerShearCauchySq dSq := by
  intro hc
  obtain ⟨N, hN⟩ := hc δ hδ
  exact (not_lt_of_ge (hSep N (N + 1) (Nat.lt_succ_self N)))
    (hN N le_rfl (N + 1) (Nat.le_succ N))

/-- No positive, strictly increasing modal subsequence is Cauchy in any of the
specified separated path distances for the indicated family. -/
theorem oscillatory_shear_no_cauchy_subsequence (s : ℕ) (σ : ℕ → ℕ)
    (hσ : StrictMono σ) (hPos : ∀ i, 0 < σ i) :
    let c := fun i => eulerShearSmallAmplitude (σ i) s
    let q := fun i j t p =>
      eulerShearDisplacement (σ i) (c i) t p - eulerShearDisplacement (σ j) (c j) t p
    let v := fun i j t p =>
      eulerShearVelocityField (σ i) (c i) t p - eulerShearVelocityField (σ j) (c j) t p
    ¬ eulerShearCauchySq (fun i j => eulerShearTimeSobolevSq s (q i j)) ∧
    ¬ eulerShearCauchySq (fun i j =>
      eulerShearTimeSobolevSq s (q i j) + eulerShearTimeSobolevSq s (v i j)) ∧
    ¬ eulerShearCauchySq (fun i j =>
      ∫ x, dist (eulerShearMap (σ i) 1 x.1 x.2) (eulerShearMap (σ j) 1 x.1 x.2) ^ 2
        ∂eulerShearSpaceTime) := by
  refine ⟨?_, ?_, ?_⟩
  · apply shear_not_cauchy_of_uniform_sep _ (show 0 < (1 / 630 : ℝ) by norm_num)
    intro i j hij
    exact (oscillatory_shear_family_bounds s (σ i) (σ j) (hPos i) (hPos j) (hσ hij).ne).2.1
  · apply shear_not_cauchy_of_uniform_sep _ (show 0 < (13 / 630 : ℝ) by norm_num)
    intro i j hij
    exact (oscillatory_shear_family_bounds s (σ i) (σ j) (hPos i) (hPos j) (hσ hij).ne).2.2.1
  · apply shear_not_cauchy_of_uniform_sep _ (show 0 < (1 / 630 : ℝ) by norm_num)
    intro i j hij
    exact le_of_eq (oscillatory_shear_family_bounds s (σ i) (σ j) (hPos i) (hPos j) (hσ hij).ne).2.2.2.symm

/-- Both physical families have the exact kinetic actions. The small-amplitude family
has vanishing weak dual norm, and both have vanishing strong dual norm. The estimates
apply in either tangent coordinate system with its own norm. -/
theorem oscillatory_shear_family_actions_and_variations (s : ℕ) (hs : 1 ≤ s) :
    let c := fun n => eulerShearSmallAmplitude n s
    (∀ n : ℕ, 0 < n → ∃ small unit : EulerShearVelocity,
      (∀ᵐ q ∂eulerShearSpaceTime, small q = eulerShearVelocityField n (c n) q.1 q.2) ∧
      (∀ᵐ q ∂eulerShearSpaceTime, unit q = eulerShearVelocityField n 1 q.1 q.2) ∧
      eulerShearKineticAction small = (c n) ^ 2 / 210 ∧
      eulerShearKineticAction unit = 1 / 210) ∧
    Tendsto (fun n : ℕ => (c n) ^ 2 / 210) atTop (𝓝 0) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℝ → EulerShearTorus → ℂ,
      Continuous (Function.uncurry w) →
      eulerShearVariation n (c n) w ^ 2 ≤ ε * eulerShearL2Sq w) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℝ → EulerShearTorus → ℂ,
      Continuous (Function.uncurry w) →
      (∀ᵐ t ∂eulerShearTime, Summable (eulerShearSobolevTerm s (w t))) →
      Integrable (fun t => eulerShearSpaceSobolevSq s (w t)) eulerShearTime →
      eulerShearVariation n (c n) w ^ 2 ≤ ε * eulerShearTimeSobolevSq s w ∧
      eulerShearVariation n 1 w ^ 2 ≤ ε * eulerShearTimeSobolevSq s w) := by
  let c := fun n => eulerShearSmallAmplitude n s
  obtain ⟨hWeak, hSmall, hUnit⟩ := oscillatory_shear_dual_coefficients_tendsto s hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨small, hSmallVel⟩ := oscillatory_shear_velocity_in_l2 n (c n)
    obtain ⟨unit, hUnitVel⟩ := oscillatory_shear_velocity_in_l2 n 1
    refine ⟨small, unit, hSmallVel, hUnitVel, oscillatory_shear_kinetic_action n hn (c n) small hSmallVel, ?_⟩
    simpa using oscillatory_shear_kinetic_action n hn 1 unit hUnitVel
  · have h := hWeak.const_mul (1 / 84)
    convert h using 1
    · funext n
      dsimp [c]
      ring
    · norm_num
  · intro ε hε
    have hE : ∀ᶠ n : ℕ in atTop, (2 / 5) * (c n) ^ 2 < ε :=
      hWeak (Iio_mem_nhds hε)
    have hN : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    filter_upwards [hE, hN] with n hEn hNn w hW
    exact (oscillatory_shear_weak_variation_bound n hNn (c n) w hW).trans
      (mul_le_mul_of_nonneg_right hEn.le (integral_nonneg fun _ => sq_nonneg _))
  · intro ε hε
    have hSmallE : ∀ᶠ n : ℕ in atTop, (2 / 5) * (c n) ^ 2 / (1 + (n : ℝ) ^ 2) ^ s < ε :=
      hSmall (Iio_mem_nhds hε)
    have hUnitE : ∀ᶠ n : ℕ in atTop, (2 / 5) / (1 + (n : ℝ) ^ 2) ^ s < ε :=
      hUnit (Iio_mem_nhds hε)
    have hN : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    filter_upwards [hSmallE, hUnitE, hN] with n hSn hUn hNn w hW hSum hFin
    have hNorm : 0 ≤ eulerShearTimeSobolevSq s w :=
      integral_nonneg fun t => tsum_nonneg (fun k => by unfold eulerShearSobolevTerm; positivity)
    refine ⟨(oscillatory_shear_strong_variation_bound n hNn s (c n) w hW hSum hFin).trans
      (mul_le_mul_of_nonneg_right hSn.le hNorm), ?_⟩
    exact (oscillatory_shear_strong_variation_bound n hNn s 1 w hW hSum hFin).trans
      (mul_le_mul_of_nonneg_right (by simpa using hUn.le) hNorm)

end Coelestis.ContinuumMechanics
