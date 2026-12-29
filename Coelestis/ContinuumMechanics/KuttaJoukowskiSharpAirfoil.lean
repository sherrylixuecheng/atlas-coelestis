import Coelestis.ContinuumMechanics.KuttaJoukowski
import Stoodfast.Fields.Fluids.Airfoil
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# FL-12 · Kutta selection and pressure force on a Joukowski airfoil

For scale a > 0 and center Re c < 0, the circle of radius |a − c| passes through
the critical point a and encloses the other critical point −a. Its Joukowski image
has one sharp trailing edge at 2a. The map is injective on the closed exterior.

The conjugate free-stream velocity Q = U exp(−iα) corresponds to physical incidence α.
Circulation is counterclockwise-positive. Boundedness of the actual transformed
velocity forces Γ = 4π Im(Q(a − c)), which removes the trailing singularity.

Bernoulli pressure is integrated over the whole mapped contour. The velocity extends
continuously to the tip, where the contour tangent vanishes. The FL-12 contour formula
then gives the force via the first Laurent coefficient of the pulled-back integrand.
The symmetric lift coefficient uses the chord joining the mapped real endpoints and
agrees with the finite-thickness formula supplied by FL-31.

Catalogue id: FL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Set Asymptotics Bornology Topology MeasureTheory
open scoped ComplexConjugate

namespace Coelestis.ContinuumMechanics

/-- The actual Joukowski map and its derivative away from the pole. -/
def sharpAirfoilMap (a : ℝ) (z : ℂ) : ℂ := z + (a : ℂ) ^ 2 / z

def sharpAirfoilJacobian (a : ℝ) (z : ℂ) : ℂ := 1 - (a : ℂ) ^ 2 / z ^ 2

/-- The preimage cylinder passes through the trailing critical point. -/
def sharpAirfoilRadius (a : ℝ) (c : ℂ) : ℝ := ‖(a : ℂ) - c‖

def sharpAirfoilExterior (a : ℝ) (c : ℂ) : Set ℂ :=
  {z | sharpAirfoilRadius a c < ‖z - c‖}

def sharpAirfoilClosedExterior (a : ℝ) (c : ℂ) : Set ℂ :=
  {z | sharpAirfoilRadius a c ≤ ‖z - c‖}

/-- Conjugate free-stream velocity at physical incidence α. -/
def sharpAirfoilIncidence (U α : ℝ) : ℂ := (U : ℂ) * Complex.exp (-(α : ℂ) * I)

/-- Shifted-cylinder complex velocity with counterclockwise-positive circulation. -/
def sharpAirfoilCylinderVelocity (a : ℝ) (c Q : ℂ) (Γ : ℝ) (z : ℂ) : ℂ :=
  Q - conj Q * (sharpAirfoilRadius a c : ℂ) ^ 2 / (z - c) ^ 2 +
    (Γ : ℂ) / (2 * (Real.pi : ℂ) * I * (z - c))

/-- The chain-rule conjugate velocity of the airfoil, evaluated at its preimage. -/
def sharpAirfoilQuotientVelocity (a : ℝ) (c Q : ℂ) (Γ : ℝ) (z : ℂ) : ℂ :=
  sharpAirfoilCylinderVelocity a c Q Γ z / sharpAirfoilJacobian a z

/-- The circulation selected by the removable singularity at the trailing edge. -/
def sharpAirfoilKuttaCirculation (a : ℝ) (c Q : ℂ) : ℝ :=
  4 * Real.pi * (Q * ((a : ℂ) - c)).im

/-- The regular velocity after canceling the common zero. -/
def sharpAirfoilRegularVelocity (a : ℝ) (c Q : ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * (Q * (z - c) + conj (Q * ((a : ℂ) - c))) / ((z - c) ^ 2 * (z + a))

/-- The physical conjugate velocity on the image of the closed exterior. -/
def sharpAirfoilVelocity (a : ℝ) (c Q : ℂ) (w : ℂ) : ℂ :=
  sharpAirfoilRegularVelocity a c Q
    (Function.invFunOn (sharpAirfoilMap a) (sharpAirfoilClosedExterior a c) w)

/-- Counterclockwise traversal of the body contour in the physical plane. -/
def sharpAirfoilContour (a : ℝ) (c : ℂ) (θ : ℝ) : ℂ :=
  sharpAirfoilMap a (circleMap c (sharpAirfoilRadius a c) θ)

def sharpAirfoilContourTangent (a : ℝ) (c : ℂ) (θ : ℝ) : ℂ :=
  sharpAirfoilJacobian a (circleMap c (sharpAirfoilRadius a c) θ) *
    (circleMap 0 (sharpAirfoilRadius a c) θ * I)

/-- Bernoulli pressure and the pressure force on the whole mapped contour. -/
def sharpAirfoilPressure (a : ℝ) (c Q : ℂ) (ρ pInf : ℝ) (w : ℂ) : ℝ :=
  pInf + ρ / 2 * (‖Q‖ ^ 2 - ‖sharpAirfoilVelocity a c Q w‖ ^ 2)

def sharpAirfoilForce (a : ℝ) (c Q : ℂ) (ρ pInf : ℝ) : ℂ :=
  pressureForceOnContour (sharpAirfoilPressure a c Q ρ pInf)
    (sharpAirfoilContour a c) (sharpAirfoilContourTangent a c) 0 (2 * Real.pi)

/-- The chord used for the symmetric body joins the mapped real endpoints. -/
def sharpAirfoilChord (a : ℝ) (c : ℂ) : ℝ :=
  ‖sharpAirfoilMap a a - sharpAirfoilMap a (2 * c - a)‖

private theorem sharp_radius_pos {a : ℝ} {c : ℂ} (ha : 0 < a) (hc : c.re < 0) :
    0 < sharpAirfoilRadius a c := by
  apply norm_pos_iff.mpr
  intro h
  have hr := congrArg Complex.re (sub_eq_zero.mp h)
  simp only [Complex.ofReal_re] at hr
  linarith

private theorem sharp_minus_critical_inside {a : ℝ} {c : ℂ} (ha : 0 < a) (hc : c.re < 0) :
    -(a : ℂ) ∉ sharpAirfoilClosedExterior a c := by
  intro h
  have hh := pow_le_pow_left₀ (norm_nonneg ((a : ℂ) - c)) h 2
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im] at hh
  nlinarith [mul_neg_of_pos_of_neg ha hc]

private theorem sharp_zero_inside {a : ℝ} {c : ℂ} (ha : 0 < a) (hc : c.re < 0) :
    (0 : ℂ) ∉ sharpAirfoilClosedExterior a c := by
  intro h
  have hh := pow_le_pow_left₀ (norm_nonneg ((a : ℂ) - c)) h 2
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im] at hh
  nlinarith [mul_neg_of_pos_of_neg ha hc, sq_nonneg a]

private theorem sharp_center_inside {a : ℝ} {c : ℂ} (hR : 0 < sharpAirfoilRadius a c) :
    c ∉ sharpAirfoilClosedExterior a c := by
  intro h
  change sharpAirfoilRadius a c ≤ ‖c - c‖ at h
  simp only [sub_self, norm_zero] at h
  exact not_le_of_gt hR h

private theorem sharp_inversion_identity (a : ℝ) (c z : ℂ) (hz : z ≠ 0) :
    (Complex.normSq ((a : ℂ) ^ 2 / z - c) - Complex.normSq ((a : ℂ) - c)) *
        Complex.normSq z +
      a ^ 2 * (Complex.normSq (z - c) - Complex.normSq ((a : ℂ) - c)) =
    2 * a * c.re * Complex.normSq (z - a) := by
  have hNz : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  rw [Complex.normSq_sub ((a : ℂ) ^ 2 / z) c, Complex.normSq_div, map_pow,
    Complex.normSq_ofReal]
  simp only [div_eq_mul_inv]
  rw [Complex.inv_def z]
  simp only [pow_two, Complex.normSq_sub, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    neg_mul, mul_neg, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
  have hNz' : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
    simpa only [Complex.normSq_apply, pow_two] using hNz
  simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im]
  field_simp [hNz', pow_two]
  <;> ring

private theorem sharp_closedExterior_injective {a : ℝ} {c : ℂ} (ha : 0 < a) (hc : c.re < 0) :
    Set.InjOn (sharpAirfoilMap a) (sharpAirfoilClosedExterior a c) := by
  intro z hz w hw h
  have hz0 : z ≠ 0 := fun hz' => sharp_zero_inside ha hc (hz' ▸ hz)
  have hw0 : w ≠ 0 := fun hw' => sharp_zero_inside ha hc (hw' ▸ hw)
  by_cases heq : z = w
  · exact heq
  have hfact : (z - w) * (z * w - (a : ℂ) ^ 2) = 0 := by
    unfold sharpAirfoilMap at h
    field_simp [hz0, hw0] at h
    linear_combination h
  have hzW := (sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr heq)))
  have hwEq : w = (a : ℂ) ^ 2 / z := (eq_div_iff hz0).2 (by simpa [mul_comm] using hzW)
  have hInversion := sharp_inversion_identity a c z hz0
  have hzNonneg : 0 ≤ Complex.normSq (z - c) - Complex.normSq ((a : ℂ) - c) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hwNonneg : 0 ≤ Complex.normSq ((a : ℂ) ^ 2 / z - c) - Complex.normSq ((a : ℂ) - c) := by
    rw [← hwEq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hLeft := add_nonneg (mul_nonneg hwNonneg (Complex.normSq_nonneg z))
    (mul_nonneg (sq_nonneg a) hzNonneg)
  have hza : z = (a : ℂ) := by
    by_contra hza
    have hRight : 2 * a * c.re * Complex.normSq (z - a) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hc)
        (Complex.normSq_pos.mpr (sub_ne_zero.mpr hza))
    linarith
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [hwEq, hza]
  field_simp

private theorem sharp_map_hasDerivAt (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sharpAirfoilMap a) (sharpAirfoilJacobian a z) z := by
  convert (hasDerivAt_id z).add (((hasDerivAt_id z).inv hz).const_mul ((a : ℂ) ^ 2)) using 1
  · funext w
    simp [sharpAirfoilMap, div_eq_mul_inv]
  · simp [sharpAirfoilJacobian, id, div_eq_mul_inv, inv_pow]
    ring

private theorem sharp_jacobian_zero (a : ℝ) (c z : ℂ) (ha : 0 < a) (hc : c.re < 0)
    (hz : z ∈ sharpAirfoilClosedExterior a c) :
    sharpAirfoilJacobian a z = 0 ↔ z = a := by
  have hz0 : z ≠ 0 := fun h => sharp_zero_inside ha hc (h ▸ hz)
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  constructor
  · intro h
    unfold sharpAirfoilJacobian at h
    field_simp [hz0] at h
    have hf : (z - (a : ℂ)) * (z + a) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hf with h | h
    · exact sub_eq_zero.mp h
    · have he : z = -(a : ℂ) := eq_neg_of_add_eq_zero_left h
      exact (sharp_minus_critical_inside ha hc (he ▸ hz)).elim
  · rintro rfl
    simp [sharpAirfoilJacobian, haC]

private theorem sharp_circle_mem (a : ℝ) (c : ℂ) (θ : ℝ) :
    circleMap c (sharpAirfoilRadius a c) θ ∈ sharpAirfoilClosedExterior a c := by
  have hs := circleMap_mem_sphere c (norm_nonneg ((a : ℂ) - c)) θ
  rw [Metric.mem_sphere, dist_eq_norm] at hs
  exact hs.symm.le

private theorem sharp_map_tip (a : ℝ) (ha : 0 < a) : sharpAirfoilMap a a = 2 * (a : ℂ) := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold sharpAirfoilMap
  field_simp
  <;> ring

/-- The Joukowski map is regular off its trailing point on the closed exterior.
The image contour has zero tangent exactly at the sharp edge. -/
theorem sharp_airfoil_geometry (a : ℝ) (c : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    0 < sharpAirfoilRadius a c ∧
    (a : ℂ) ∈ sharpAirfoilClosedExterior a c ∧
    -(a : ℂ) ∉ sharpAirfoilClosedExterior a c ∧
    0 ∉ sharpAirfoilClosedExterior a c ∧
    Set.InjOn (sharpAirfoilMap a) (sharpAirfoilClosedExterior a c) ∧
    (∀ z ∈ sharpAirfoilClosedExterior a c, HasDerivAt (sharpAirfoilMap a)
      (sharpAirfoilJacobian a z) z ∧ (sharpAirfoilJacobian a z = 0 ↔ z = a)) ∧
    sharpAirfoilContour a c 0 = sharpAirfoilContour a c (2 * Real.pi) ∧
    (∀ θ, HasDerivAt (sharpAirfoilContour a c) (sharpAirfoilContourTangent a c θ) θ ∧
      (sharpAirfoilContourTangent a c θ = 0 ↔ sharpAirfoilContour a c θ = 2 * (a : ℂ))) := by
  have hR := sharp_radius_pos ha hc
  have hA : (a : ℂ) ∈ sharpAirfoilClosedExterior a c := by
    change ‖(a : ℂ) - c‖ ≤ ‖(a : ℂ) - c‖
    exact le_rfl
  have hInj := sharp_closedExterior_injective ha hc
  refine ⟨hR, hA, sharp_minus_critical_inside ha hc, sharp_zero_inside ha hc, hInj, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨sharp_map_hasDerivAt a (fun h => sharp_zero_inside ha hc (h ▸ hz)),
      sharp_jacobian_zero a c z ha hc hz⟩
  · exact congrArg (sharpAirfoilMap a) (by simpa using
      ((periodic_circleMap c (sharpAirfoilRadius a c)) 0).symm)
  · intro θ
    let z := circleMap c (sharpAirfoilRadius a c) θ
    have hz : z ∈ sharpAirfoilClosedExterior a c := sharp_circle_mem a c θ
    have hz0 : z ≠ 0 := fun h => sharp_zero_inside ha hc (h ▸ hz)
    have hd := (sharp_map_hasDerivAt a hz0).scomp θ
      (hasDerivAt_circleMap c (sharpAirfoilRadius a c) θ)
    have hTang : circleMap 0 (sharpAirfoilRadius a c) θ * I ≠ 0 := by
      apply mul_ne_zero _ Complex.I_ne_zero
      intro h
      have hn := norm_circleMap_zero (sharpAirfoilRadius a c) θ
      rw [h, norm_zero, abs_of_pos hR] at hn
      linarith
    refine ⟨?_, ?_⟩
    · change HasDerivAt (sharpAirfoilMap a ∘ circleMap c (sharpAirfoilRadius a c))
        (sharpAirfoilJacobian a z * (circleMap 0 (sharpAirfoilRadius a c) θ * I)) θ
      simpa only [smul_eq_mul, mul_comm] using hd
    change sharpAirfoilJacobian a z * (circleMap 0 (sharpAirfoilRadius a c) θ * I) = 0 ↔
      sharpAirfoilMap a z = 2 * (a : ℂ)
    rw [mul_eq_zero, or_iff_left hTang, sharp_jacobian_zero a c z ha hc hz, ← sharp_map_tip a ha]
    exact ⟨fun h => congrArg _ h, fun h => hInj hz hA h⟩

private theorem sharp_map_sub_tip (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    sharpAirfoilMap a z - 2 * (a : ℂ) = (z - a) ^ 2 / z := by
  unfold sharpAirfoilMap
  field_simp
  <;> ring

/-- Both sides have the same limiting secant ray at the trailing edge. -/
theorem sharp_airfoil_trailing_secant (a : ℝ) (c : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    Tendsto (fun t : ℝ => (sharpAirfoilMap a
      (c + ((a : ℂ) - c) * Complex.exp ((t : ℂ) * I)) - 2 * (a : ℂ)) / (t : ℂ) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-((a : ℂ) - c) ^ 2 / (a : ℂ))) := by
  let z := fun t : ℝ => c + ((a : ℂ) - c) * Complex.exp ((t : ℂ) * I)
  let A : ℂ := (a : ℂ) - c
  have hz0 : z 0 = (a : ℂ) := by simp [z]
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd : HasDerivAt z (A * I) 0 := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id 0)
    simpa [A, z] using (((h.mul_const I).cexp.const_mul A).const_add c)
  have hZ : Tendsto z (𝓝[≠] (0 : ℝ)) (𝓝 (a : ℂ)) := by
    simpa only [hz0] using (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hs : Tendsto (fun t : ℝ => (z t - a) / (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 (A * I)) := by
    apply hd.tendsto_slope.congr'
    apply Filter.Eventually.of_forall
    intro t
    rw [slope_def_module, hz0, sub_zero, Complex.real_smul, Complex.ofReal_inv]
    change _ = (z t - a) / (t : ℂ)
    rw [div_eq_mul_inv, mul_comm]
  have hLim := (hs.pow 2).div hZ haC
  have hLast : (A * I) ^ 2 / (a : ℂ) = -(A ^ 2) / (a : ℂ) := by
    rw [mul_pow, Complex.I_sq, mul_neg, mul_one]
  rw [hLast] at hLim
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hZ.eventually_ne haC] with t ht hz
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  change ((z t - a) / (t : ℂ)) ^ 2 / z t =
    (sharpAirfoilMap a (z t) - 2 * (a : ℂ)) / (t : ℂ) ^ 2
  rw [sharp_map_sub_tip a hz]
  field_simp

private theorem sharp_radius_square (a : ℝ) (c : ℂ) :
    (sharpAirfoilRadius a c : ℂ) ^ 2 = ((a : ℂ) - c) * conj ((a : ℂ) - c) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sharpAirfoilRadius]

private theorem sharp_gamma_coefficient (a : ℝ) (c Q : ℂ) :
    (sharpAirfoilKuttaCirculation a c Q : ℂ) / (2 * (Real.pi : ℂ) * I) =
      conj (Q * ((a : ℂ) - c)) - Q * ((a : ℂ) - c) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero)).2
  have h (x : ℂ) : (conj x - x) * (2 * (Real.pi : ℂ) * I) = ((4 * Real.pi * x.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring
  exact (h _).symm

private theorem sharp_cylinder_selected_factor (a : ℝ) (c Q z : ℂ) (hz : z ≠ c) :
    sharpAirfoilCylinderVelocity a c Q (sharpAirfoilKuttaCirculation a c Q) z =
      (z - (a : ℂ)) * (Q * (z - c) + conj (Q * ((a : ℂ) - c))) / (z - c) ^ 2 := by
  have hv : (sharpAirfoilKuttaCirculation a c Q : ℂ) / (2 * (Real.pi : ℂ) * I * (z - c)) =
      (conj (Q * ((a : ℂ) - c)) - Q * ((a : ℂ) - c)) / (z - c) := by
    rw [← div_div, sharp_gamma_coefficient]
  rw [sharpAirfoilCylinderVelocity, hv, sharp_radius_square, map_mul]
  field_simp [sub_ne_zero.mpr hz]
  <;> ring

private theorem sharp_regular_mul_jac (a : ℝ) (c Q z : ℂ)
    (hz : z ≠ 0) (hzc : z ≠ c) (hm : z ≠ -(a : ℂ)) :
    sharpAirfoilRegularVelocity a c Q z * sharpAirfoilJacobian a z =
      sharpAirfoilCylinderVelocity a c Q (sharpAirfoilKuttaCirculation a c Q) z := by
  rw [sharp_cylinder_selected_factor a c Q z hzc]
  unfold sharpAirfoilRegularVelocity sharpAirfoilJacobian
  field_simp [hz, sub_ne_zero.mpr hzc, show z + a ≠ 0 by
    intro h; exact hm (eq_neg_of_add_eq_zero_left h)]
  <;> ring

private theorem sharp_cylinder_zero_iff (a : ℝ) (c Q : ℂ) (Γ : ℝ)
    (ha : 0 < a) (hc : c.re < 0) :
    sharpAirfoilCylinderVelocity a c Q Γ a = 0 ↔ Γ = sharpAirfoilKuttaCirculation a c Q := by
  let A : ℂ := (a : ℂ) - c
  let G := sharpAirfoilKuttaCirculation a c Q
  have hA : A ≠ 0 := norm_pos_iff.mp (sharp_radius_pos ha hc)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hG : sharpAirfoilCylinderVelocity a c Q G a = 0 := by
    rw [sharp_cylinder_selected_factor a c Q a (sub_ne_zero.mp hA), sub_self, zero_mul, zero_div]
  constructor
  · intro h
    have heq : (Γ : ℂ) / (2 * (Real.pi : ℂ) * I * A) = (G : ℂ) / (2 * (Real.pi : ℂ) * I * A) := by
      simp only [sharpAirfoilCylinderVelocity] at h hG
      dsimp [A]
     
      linear_combination h - hG
    field_simp [hA, hπ, Complex.I_ne_zero] at heq
    exact Complex.ofReal_injective heq
  · rintro rfl
    exact hG

private theorem sharp_radial_exterior {a t : ℝ} {c : ℂ} (ha : 0 < a) (hc : c.re < 0)
    (ht : 0 < t) : ((a + t : ℝ) : ℂ) ∈ sharpAirfoilExterior a c := by
  change ‖(a : ℂ) - c‖ < ‖((a + t : ℝ) : ℂ) - c‖
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [mul_pos ha ht, mul_neg_of_pos_of_neg ht hc, sq_pos_of_pos ht]

private theorem sharp_exterior_filter_neBot (a : ℝ) (c : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    NeBot (𝓝[sharpAirfoilExterior a c] (a : ℂ)) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  refine ⟨((a + ε / 2 : ℝ) : ℂ), sharp_radial_exterior ha hc (by positivity), ?_⟩
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [show a - (a + ε / 2) = -(ε / 2) by ring, abs_neg, abs_of_pos (by positivity)]
  linarith

private theorem sharp_regular_at_tip (a : ℝ) (c Q : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    sharpAirfoilRegularVelocity a c Q a =
      (((a * (Q * ((a : ℂ) - c)).re : ℝ) : ℂ) / ((a : ℂ) - c) ^ 2) := by
  let A : ℂ := (a : ℂ) - c
  have hA : A ≠ 0 := norm_pos_iff.mp (sharp_radius_pos ha hc)
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h2a : (a : ℂ) + a ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero haC
  have hRe : Q * A + conj (Q * A) = (2 * (Q * A).re : ℝ) := by
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, two_mul] <;> ring
  change (a : ℂ) ^ 2 * (Q * A + conj (Q * A)) / (A ^ 2 * ((a : ℂ) + a)) =
    (((a * (Q * A).re : ℝ) : ℂ) / A ^ 2)
  rw [hRe]
  push_cast
  field_simp [hA, h2a]
  <;> ring

private theorem sharp_regular_differentiableAt (a : ℝ) (c Q z : ℂ) (hzc : z ≠ c)
    (hm : z ≠ -(a : ℂ)) : DifferentiableAt ℂ (sharpAirfoilRegularVelocity a c Q) z := by
  have hZ : DifferentiableAt ℂ (fun x : ℂ => x) z := differentiableAt_id
  have hA : DifferentiableAt ℂ (fun x : ℂ => x + a) z := hZ.add_const (a : ℂ)
  have hC : DifferentiableAt ℂ (fun x : ℂ => x - c) z := hZ.sub_const c
  have hN : DifferentiableAt ℂ (fun x : ℂ => x ^ 2 * (Q * (x - c) + conj (Q * ((a : ℂ) - c)))) z :=
    (hZ.pow 2).mul ((hC.const_mul Q).add_const _)
  have hD : DifferentiableAt ℂ (fun x : ℂ => (x - c) ^ 2 * (x + a)) z :=
    (hC.pow 2).mul hA
  exact hN.div hD (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hzc))
    fun h => hm (eq_neg_of_add_eq_zero_left h))

private theorem sharp_cylinder_differentiableAt (a : ℝ) (c Q : ℂ) (Γ : ℝ) (z : ℂ)
    (hzc : z ≠ c) : DifferentiableAt ℂ (sharpAirfoilCylinderVelocity a c Q Γ) z := by
  let B : ℂ := (Γ : ℂ) / (2 * (Real.pi : ℂ) * I)
  let D : ℂ := conj Q * (sharpAirfoilRadius a c : ℂ) ^ 2
  have hInv : DifferentiableAt ℂ (fun x : ℂ => (x - c)⁻¹) z :=
    ((hasDerivAt_id z).sub_const c |>.inv (sub_ne_zero.mpr hzc)).differentiableAt
  have hConst : DifferentiableAt ℂ (fun _ : ℂ => Q) z := differentiableAt_const Q
  have hExpr : DifferentiableAt ℂ
      (fun x : ℂ => Q - D * ((x - c)⁻¹) ^ 2 + B * (x - c)⁻¹) z :=
    (hConst.sub ((hInv.pow 2).const_mul D)).add (hInv.const_mul B)
  have hEq (x : ℂ) : Q - D * ((x - c)⁻¹) ^ 2 + B * (x - c)⁻¹ =
      sharpAirfoilCylinderVelocity a c Q Γ x := by
    rw [sharpAirfoilCylinderVelocity, ← div_div]
    simp only [B, D, div_eq_mul_inv, inv_pow]
  simpa only [hEq] using hExpr


private theorem sharp_bounded_quotient_zero {X : Type*} {L : Filter X} [NeBot L]
    (f g : X → ℂ) (F : ℂ) (hNe : ∀ᶠ x in L, g x ≠ 0)
    (hf : Tendsto f L (𝓝 F)) (hg : Tendsto g L (𝓝 0))
    (hB : (fun x => f x / g x) =O[L] fun _ => (1 : ℂ)) : F = 0 := by
  have hProd := hB.mul (isBigO_refl g L)
  have hZero : Tendsto (fun x => (f x / g x) * g x) L (𝓝 0) :=
    hProd.trans_tendsto (by simpa using hg)
  have hEq : (fun x => (f x / g x) * g x) =ᶠ[L] f :=
    hNe.mono fun x hx => div_mul_cancel₀ _ hx
  exact tendsto_nhds_unique hf (hZero.congr' hEq)

set_option maxHeartbeats 1100000 in
/-- Local boundedness is equivalent to the unique Kutta circulation. The regularization
and finite trailing-edge velocity are explicit. -/
theorem sharp_airfoil_kutta_selection (a : ℝ) (c Q : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    (∀ Γ : ℝ, ((sharpAirfoilQuotientVelocity a c Q Γ) =O[
        𝓝[sharpAirfoilExterior a c] (a : ℂ)] fun _ => (1 : ℂ)) ↔
      Γ = sharpAirfoilKuttaCirculation a c Q) ∧
    (∀ z ∈ sharpAirfoilExterior a c,
      sharpAirfoilQuotientVelocity a c Q (sharpAirfoilKuttaCirculation a c Q) z =
        sharpAirfoilRegularVelocity a c Q z) ∧
    Tendsto (sharpAirfoilQuotientVelocity a c Q (sharpAirfoilKuttaCirculation a c Q))
      (𝓝[sharpAirfoilExterior a c] (a : ℂ))
      (𝓝 (((a * (Q * ((a : ℂ) - c)).re : ℝ) : ℂ) / ((a : ℂ) - c) ^ 2)) := by
  let s := sharpAirfoilExterior a c
  let G := sharpAirfoilKuttaCirculation a c Q
  have hPos := sharp_radius_pos ha hc
  have hA : (a : ℂ) ≠ c := sub_ne_zero.mp (norm_pos_iff.mp hPos)
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have htipExt (z : ℂ) (hz : z ∈ s) : sharpAirfoilJacobian a z ≠ 0 := by
    have hClosed : z ∈ sharpAirfoilClosedExterior a c :=
      le_of_lt (show sharpAirfoilRadius a c < ‖z - c‖ from hz)
    intro h
    have hza := (sharp_jacobian_zero a c z ha hc hClosed).1 h
    subst z
    exact (lt_irrefl _) (show sharpAirfoilRadius a c < ‖(a : ℂ) - c‖ from hz)
  have hRegular (z : ℂ) (hz : z ∈ s) :
      sharpAirfoilQuotientVelocity a c Q G z = sharpAirfoilRegularVelocity a c Q z := by
    have hClosed : z ∈ sharpAirfoilClosedExterior a c :=
      le_of_lt (show sharpAirfoilRadius a c < ‖z - c‖ from hz)
    unfold sharpAirfoilQuotientVelocity
    apply (div_eq_iff (htipExt z hz)).2
    exact (sharp_regular_mul_jac a c Q z (fun h => sharp_zero_inside ha hc (h ▸ hClosed))
      (fun h => sharp_center_inside hPos (by simpa only [h] using hClosed))
      (fun h => sharp_minus_critical_inside ha hc (h ▸ hClosed))).symm
  have hEq : sharpAirfoilRegularVelocity a c Q =ᶠ[𝓝[s] (a : ℂ)]
      sharpAirfoilQuotientVelocity a c Q G :=
    (show ∀ᶠ z in 𝓝[s] (a : ℂ), z ∈ s from self_mem_nhdsWithin).mono
      fun z hz => (hRegular z hz).symm
  have hAtA : (a : ℂ) ∈ sharpAirfoilClosedExterior a c := by
    change ‖(a : ℂ) - c‖ ≤ ‖(a : ℂ) - c‖
    exact le_rfl
  have hRegDiff := sharp_regular_differentiableAt a c Q a hA
    (fun h => sharp_minus_critical_inside ha hc (h ▸ hAtA))
  have hLimit : Tendsto (sharpAirfoilQuotientVelocity a c Q G) (𝓝[s] (a : ℂ))
      (𝓝 (sharpAirfoilRegularVelocity a c Q a)) :=
    (hRegDiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq
  refine ⟨?_, hRegular, by simpa only [sharp_regular_at_tip a c Q ha hc] using hLimit⟩
  intro Γ
  constructor
  · intro hB
    letI := sharp_exterior_filter_neBot a c ha hc
    have hJ : Tendsto (sharpAirfoilJacobian a) (𝓝[s] (a : ℂ)) (𝓝 0) := by
      have hId : Tendsto (fun z : ℂ => z) (𝓝[s] (a : ℂ)) (𝓝 (a : ℂ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hD : Tendsto (fun z : ℂ => z ^ 2) (𝓝[s] (a : ℂ)) (𝓝 ((a : ℂ) ^ 2)) := hId.pow 2
      have hN : Tendsto (fun _ : ℂ => (a : ℂ) ^ 2) (𝓝[s] (a : ℂ)) (𝓝 ((a : ℂ) ^ 2)) :=
        tendsto_const_nhds
      have hOne : Tendsto (fun _ : ℂ => (1 : ℂ)) (𝓝[s] (a : ℂ)) (𝓝 1) := tendsto_const_nhds
      change Tendsto (fun z : ℂ => 1 - (a : ℂ) ^ 2 / z ^ 2) (𝓝[s] (a : ℂ)) (𝓝 0)
      simpa only [Pi.div_apply, div_self (pow_ne_zero 2 haC), sub_self] using
        hOne.sub (hN.div hD (pow_ne_zero 2 haC))
    have hNe : ∀ᶠ z in 𝓝[s] (a : ℂ), sharpAirfoilJacobian a z ≠ 0 :=
      (show ∀ᶠ z in 𝓝[s] (a : ℂ), z ∈ s from self_mem_nhdsWithin).mono htipExt
    have hRaw : Tendsto (sharpAirfoilCylinderVelocity a c Q Γ) (𝓝[s] (a : ℂ))
        (𝓝 (sharpAirfoilCylinderVelocity a c Q Γ a)) :=
      (sharp_cylinder_differentiableAt a c Q Γ a hA).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    exact (sharp_cylinder_zero_iff a c Q Γ ha hc).1
      (sharp_bounded_quotient_zero _ _ _ hNe hRaw hJ hB)
  · rintro rfl
    exact hLimit.isBigO_one ℂ

private theorem sharp_analytic_tail {f : ℂ → ℂ} {D : ℂ}
    (hf : AnalyticAt ℂ f 0) (hd : HasDerivAt f D 0) :
    (fun z => f z⁻¹ - (f 0 + D * z⁻¹)) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹ := by
  obtain ⟨p, hp⟩ := hf
  have h1 : (p 1 fun _ => (1 : ℂ)) = D := hp.hasDerivAt.unique hd
  have hLin (z : ℂ) : (p 1 fun _ => z) = D * z := by
    have h := (p 1).toMultilinearMap.map_smul_univ (fun _ => z) (fun _ => (1 : ℂ))
    simpa [h1, smul_eq_mul, mul_comm] using h
  have hPart (z : ℂ) : p.partialSum 2 z = f 0 + D * z := by
    unfold FormalMultilinearSeries.partialSum
    rw [Finset.sum_range_succ, Finset.sum_range_one, hp.coeff_zero, hLin]
  have h := (hp.isBigO_sub_partialSum_pow 2).comp_tendsto
    (tendsto_inv₀_cobounded : Tendsto (Inv.inv : ℂ → ℂ) (cobounded ℂ) (𝓝 0))
  obtain ⟨C, hC⟩ := isBigO_iff.mp h
  apply isBigO_iff.mpr
  refine ⟨C, hC.mono fun z hz => ?_⟩
  simpa [Function.comp_def, hPart, norm_inv, norm_pow, inv_pow] using hz

private def sharpFarKernel (a : ℝ) (c Q B : ℂ) (t : ℂ) : ℂ :=
  (Q + B * t - conj Q * (sharpAirfoilRadius a c : ℂ) ^ 2 * t ^ 2) ^ 2 /
    (1 - (a : ℂ) ^ 2 * t ^ 2 / (1 + c * t) ^ 2)

private theorem sharp_far_analytic (a : ℝ) (c Q B : ℂ) :
    AnalyticAt ℂ (sharpFarKernel a c Q B) 0 := by
  have hT : AnalyticAt ℂ (fun t : ℂ => t) 0 := analyticAt_id
  have hD : AnalyticAt ℂ (fun t : ℂ => (1 + c * t) ^ 2) 0 :=
    ((analyticAt_const (v := (1 : ℂ))).add ((analyticAt_const (v := c)).mul hT)).pow 2
  have hS : AnalyticAt ℂ (fun t : ℂ => (a : ℂ) ^ 2 * t ^ 2) 0 :=
    (analyticAt_const (v := (a : ℂ) ^ 2)).mul (hT.pow 2)
  have hSmall : AnalyticAt ℂ (fun t : ℂ => (a : ℂ) ^ 2 * t ^ 2 / (1 + c * t) ^ 2) 0 :=
    hS.div hD (by simp)
  have hN : AnalyticAt ℂ (fun t : ℂ =>
      Q + B * t - conj Q * (sharpAirfoilRadius a c : ℂ) ^ 2 * t ^ 2) 0 :=
    ((analyticAt_const (v := Q)).add ((analyticAt_const (v := B)).mul hT)).sub
      ((analyticAt_const (v := conj Q * (sharpAirfoilRadius a c : ℂ) ^ 2)).mul (hT.pow 2))
  exact (hN.pow 2).div ((analyticAt_const (v := (1 : ℂ))).sub hSmall) (by simp)

private theorem sharp_far_derivative (a : ℝ) (c Q B : ℂ) :
    HasDerivAt (sharpFarKernel a c Q B) (2 * Q * B) 0 := by
  have hT : HasDerivAt (fun t : ℂ => t) 1 0 := hasDerivAt_id 0
  have hPow : HasDerivAt (fun t : ℂ => t ^ 2) 0 0 := by
    convert hT.pow 2 using 1 <;> norm_num
  have hDen := (hT.const_mul c).const_add 1
  have hBody : HasDerivAt (fun t : ℂ => (a : ℂ) ^ 2 * t ^ 2 / (1 + c * t) ^ 2) 0 0 := by
    convert (hPow.const_mul ((a : ℂ) ^ 2)).div (hDen.pow 2) (by simp) using 1 <;> simp
  have hNum : HasDerivAt
      (fun t : ℂ => Q + B * t - conj Q * (sharpAirfoilRadius a c : ℂ) ^ 2 * t ^ 2) B 0 := by
    convert ((hT.const_mul B).const_add Q).sub
      (hPow.const_mul (conj Q * (sharpAirfoilRadius a c : ℂ) ^ 2)) using 1 <;> simp
  have hN2 : HasDerivAt
      (fun t : ℂ => (Q + B * t - conj Q * (sharpAirfoilRadius a c : ℂ) ^ 2 * t ^ 2) ^ 2)
      (2 * Q * B) 0 := by
    convert hNum.pow 2 using 1 <;> simp
  have hD1 : HasDerivAt (fun t : ℂ => 1 - (a : ℂ) ^ 2 * t ^ 2 / (1 + c * t) ^ 2) 0 0 := by
    simpa using hBody.const_sub 1
  unfold sharpFarKernel
  convert hN2.div hD1 (by simp) using 1 <;> simp

private theorem sharp_centered_exterior (a : ℝ) (c z : ℂ) (hz : sharpAirfoilRadius a c ≤ ‖z‖) :
    z + c ∈ sharpAirfoilClosedExterior a c := by
  simpa [sharpAirfoilClosedExterior] using hz

private theorem sharp_cylinder_tail_centered (a : ℝ) (c Q : ℂ) (Γ : ℝ) :
    (fun z => sharpAirfoilCylinderVelocity a c Q Γ (z + c) -
      (Q + ((Γ : ℂ) / (2 * (Real.pi : ℂ) * I)) * z⁻¹)) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹ := by
  refine ((isBigO_refl (fun z : ℂ => (z ^ 2)⁻¹) (cobounded ℂ)).const_mul_left
    (-(conj Q * (sharpAirfoilRadius a c : ℂ) ^ 2))).congr_left fun z => ?_
  simp only [sharpAirfoilCylinderVelocity, add_sub_cancel_right]
  rw [← div_div]
  simp only [div_eq_mul_inv]
  ring

private theorem sharp_pressure_tail_centered (a : ℝ) (c Q : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    (fun z => sharpAirfoilRegularVelocity a c Q (z + c) *
      sharpAirfoilCylinderVelocity a c Q (sharpAirfoilKuttaCirculation a c Q) (z + c) -
      (Q ^ 2 + (2 * Q * ((sharpAirfoilKuttaCirculation a c Q : ℂ) /
        (2 * (Real.pi : ℂ) * I))) * z⁻¹)) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹ := by
  let B := (sharpAirfoilKuttaCirculation a c Q : ℂ) / (2 * (Real.pi : ℂ) * I)
  let f := sharpFarKernel a c Q B
  have hF0 : f 0 = Q ^ 2 := by simp [f, sharpFarKernel]
  have hTail := sharp_analytic_tail (sharp_far_analytic a c Q B) (sharp_far_derivative a c Q B)
  change (fun z => f z⁻¹ - (f 0 + (2 * Q * B) * z⁻¹)) =O[cobounded ℂ]
    (fun z => (z ^ 2)⁻¹) at hTail
  rw [hF0] at hTail
  refine hTail.congr' ?_ (Filter.EventuallyEq.rfl)
  filter_upwards [eventually_cobounded_le_norm (sharpAirfoilRadius a c + 1)] with z hz
  have hzLarge : sharpAirfoilRadius a c < ‖z‖ := by linarith
  have hClosed : z + c ∈ sharpAirfoilClosedExterior a c := sharp_centered_exterior a c z hzLarge.le
  have hZ0 : z ≠ 0 := by
    intro h
    simp [h] at hzLarge
    exact (not_lt_of_ge (norm_nonneg _)) hzLarge
  have hZC0 : z + c ≠ 0 := fun h => sharp_zero_inside ha hc (h ▸ hClosed)
  have hZA : z + c ≠ (a : ℂ) := by
    intro h
    have hh : sharpAirfoilRadius a c < ‖z + c - c‖ := by simpa using hzLarge
    rw [h, sharpAirfoilRadius] at hh
    exact (lt_irrefl _) hh
  have hZM : z + c ≠ -(a : ℂ) := fun h => sharp_minus_critical_inside ha hc (h ▸ hClosed)
  have hJ : sharpAirfoilJacobian a (z + c) ≠ 0 := fun h =>
    hZA ((sharp_jacobian_zero a c (z + c) ha hc hClosed).1 h)
  have hDiv : (a : ℂ) ^ 2 * z⁻¹ ^ 2 / (1 + c * z⁻¹) ^ 2 = (a : ℂ) ^ 2 / (z + c) ^ 2 := by
    have hzInv : 1 + c * z⁻¹ ≠ 0 := by
      intro h
      apply hZC0
      field_simp [hZ0] at h
      linear_combination h
    field_simp [hZ0, hZC0, hzInv]
    <;> ring
  have hV : Q + B * z⁻¹ - conj Q * (sharpAirfoilRadius a c : ℂ) ^ 2 * z⁻¹ ^ 2 =
      sharpAirfoilCylinderVelocity a c Q (sharpAirfoilKuttaCirculation a c Q) (z + c) := by
    simp only [sharpAirfoilCylinderVelocity, add_sub_cancel_right, B]
    rw [← div_div]
    simp only [div_eq_mul_inv, inv_pow]
    ring
  change f z⁻¹ - _ = _
  dsimp only [f, sharpFarKernel]
  rw [hDiv, hV]
  change _ ^ 2 / sharpAirfoilJacobian a (z + c) - _ = _
  rw [← sharp_regular_mul_jac a c Q (z + c) hZC0 (by simpa) hZM]
  dsimp only [B]
  field_simp [hJ]
  <;> ring

private theorem sharp_velocity_trace (a : ℝ) (c Q : ℂ) (ha : 0 < a) (hc : c.re < 0) (θ : ℝ) :
    sharpAirfoilVelocity a c Q (sharpAirfoilContour a c θ) =
      sharpAirfoilRegularVelocity a c Q (circleMap c (sharpAirfoilRadius a c) θ) := by
  unfold sharpAirfoilVelocity sharpAirfoilContour
  rw [(sharp_closedExterior_injective ha hc).leftInvOn_invFunOn (sharp_circle_mem a c θ)]

private theorem sharp_cylinder_streamline (a : ℝ) (c Q : ℂ) (Γ : ℝ) (θ : ℝ)
    (hR : 0 < sharpAirfoilRadius a c) :
    (sharpAirfoilCylinderVelocity a c Q Γ (circleMap c (sharpAirfoilRadius a c) θ) *
      (circleMap 0 (sharpAirfoilRadius a c) θ * I)).im = 0 := by
  let R := sharpAirfoilRadius a c
  let s := circleMap 0 R θ
  have hS : ‖s‖ = R := by
    rw [show s = circleMap 0 R θ from rfl, norm_circleMap_zero, abs_of_pos hR]
  have hs0 : s ≠ 0 := norm_pos_iff.mp (hS.symm ▸ hR)
  have hS2 : (R : ℂ) ^ 2 = s * conj s := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hS, Complex.ofReal_pow]
  have hShift : circleMap c R θ = s + c := by simp [s, circleMap, add_comm]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hReal :
      sharpAirfoilCylinderVelocity a c Q Γ (circleMap c R θ) * (s * I) =
      I * (Q * s - conj (Q * s)) + ((Γ / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [hShift]
    simp only [sharpAirfoilCylinderVelocity, add_sub_cancel_right, show sharpAirfoilRadius a c = R from rfl,
      hS2, map_mul, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hs0, hπ, Complex.I_ne_zero]
    <;> ring
  change (sharpAirfoilCylinderVelocity a c Q Γ (circleMap c R θ) * (s * I)).im = 0
  rw [hReal]
  simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.conj_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im]
  ring

private theorem sharp_surface_pullback (a : ℝ) (c Q : ℂ) (ha : 0 < a) (hc : c.re < 0) (θ : ℝ) :
    sharpAirfoilVelocity a c Q (sharpAirfoilContour a c θ) * sharpAirfoilContourTangent a c θ =
      sharpAirfoilCylinderVelocity a c Q (sharpAirfoilKuttaCirculation a c Q)
        (circleMap c (sharpAirfoilRadius a c) θ) * (circleMap 0 (sharpAirfoilRadius a c) θ * I) := by
  let z := circleMap c (sharpAirfoilRadius a c) θ
  have hz : z ∈ sharpAirfoilClosedExterior a c := sharp_circle_mem a c θ
  rw [sharp_velocity_trace a c Q ha hc]
  unfold sharpAirfoilContourTangent
  rw [← mul_assoc, sharp_regular_mul_jac a c Q z
    (fun h => sharp_zero_inside ha hc (h ▸ hz))
    (fun h => sharp_center_inside (sharp_radius_pos ha hc) (h ▸ hz))
    (fun h => sharp_minus_critical_inside ha hc (h ▸ hz))]

set_option maxHeartbeats 1200000 in
/-- Integrating over the actual body gives its circulation and its oriented pressure force. -/
theorem sharp_airfoil_pressure_force (a : ℝ) (c Q : ℂ) (ρ pInf : ℝ)
    (ha : 0 < a) (hc : c.re < 0) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, sharpAirfoilVelocity a c Q (sharpAirfoilContour a c θ) *
        sharpAirfoilContourTangent a c θ) = (sharpAirfoilKuttaCirculation a c Q : ℂ) ∧
    sharpAirfoilForce a c Q ρ pInf = -I * (ρ : ℂ) * sharpAirfoilKuttaCirculation a c Q * conj Q := by
  let R := sharpAirfoilRadius a c
  let G := sharpAirfoilKuttaCirculation a c Q
  let V := sharpAirfoilCylinderVelocity a c Q G
  let W := sharpAirfoilVelocity a c Q
  let Wreg := sharpAirfoilRegularVelocity a c Q
  let γ := sharpAirfoilContour a c
  let γ' := sharpAirfoilContourTangent a c
  let B : ℂ := (G : ℂ) / (2 * (Real.pi : ℂ) * I)
  let f := fun z : ℂ => V (z + c)
  let g := fun z : ℂ => Wreg (z + c) * V (z + c)
  have hR := sharp_radius_pos ha hc
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hDiffV (z : ℂ) (hz : z ∈ sharpAirfoilClosedExterior a c) : DifferentiableAt ℂ V z :=
    sharp_cylinder_differentiableAt a c Q G z (fun h => sharp_center_inside hR (by simpa only [h] using hz))
  have hDiffReg (z : ℂ) (hz : z ∈ sharpAirfoilClosedExterior a c) : DifferentiableAt ℂ Wreg z :=
    sharp_regular_differentiableAt a c Q z
      (fun h => sharp_center_inside hR (by simpa only [h] using hz))
      (fun h => sharp_minus_critical_inside ha hc (h ▸ hz))
  have hDiffF : DifferentiableOn ℂ f {z | R ≤ ‖z‖} := by
    intro z hz
    exact ((hDiffV (z + c) (sharp_centered_exterior a c z hz)).comp z
      ((differentiableAt_id (x := z)).add_const c)).differentiableWithinAt
  have hDiffG : DifferentiableOn ℂ g {z | R ≤ ‖z‖} := by
    intro z hz
    exact (((hDiffReg (z + c) (sharp_centered_exterior a c z hz)).mul
      (hDiffV (z + c) (sharp_centered_exterior a c z hz))).comp z
      ((differentiableAt_id (x := z)).add_const c)).differentiableWithinAt
  have hFInt := circleIntegral_of_tail (A := Q) (B := B) hR hDiffF (sharp_cylinder_tail_centered a c Q G)
  have hGInt := circleIntegral_of_tail (A := Q ^ 2) (B := 2 * Q * B) hR hDiffG
    (sharp_pressure_tail_centered a c Q ha hc)
  have hPull (θ : ℝ) : W (γ θ) * γ' θ = V (circleMap c R θ) * (circleMap 0 R θ * I) :=
    sharp_surface_pullback a c Q ha hc θ
  have hShift (θ : ℝ) : circleMap c R θ = circleMap 0 R θ + c := by simp [circleMap, add_comm]
  have hTrace (θ : ℝ) : W (γ θ) = Wreg (circleMap c R θ) := sharp_velocity_trace a c Q ha hc θ
  have hCirculation : (∫ θ in (0 : ℝ)..2 * Real.pi, W (γ θ) * γ' θ) =
      ∮ z in C(0, R), f z := by
    simp_rw [hPull, hShift, circleIntegral, deriv_circleMap, smul_eq_mul, f]
    congr 1
    funext θ
    ring
  have hPressureInt : (∫ θ in (0 : ℝ)..2 * Real.pi, W (γ θ) ^ 2 * γ' θ) =
      ∮ z in C(0, R), g z := by
    rw [circleIntegral]
    apply intervalIntegral.integral_congr
    intro θ _
    calc
      W (γ θ) ^ 2 * γ' θ = W (γ θ) * (W (γ θ) * γ' θ) := by ring
      _ = _ := by
        dsimp only
        rw [hPull, hTrace, hShift, deriv_circleMap]
        simp only [g, smul_eq_mul]
        ring
  have hGeom := sharp_airfoil_geometry a c ha hc
  have hDeriv (θ : ℝ) : HasDerivAt γ (γ' θ) θ := (hGeom.2.2.2.2.2.2.2 θ).1
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun θ => (hDeriv θ).continuousAt
  have hγ' : Continuous γ' := by
    have hCirc : Continuous (circleMap c R) := continuous_circleMap c R
    have hTan : Continuous (fun t : ℝ => circleMap 0 R t * I) :=
      (continuous_circleMap 0 R).mul continuous_const
    have hNZ (θ : ℝ) : circleMap c R θ ≠ 0 := fun h =>
      sharp_zero_inside ha hc (h ▸ sharp_circle_mem a c θ)
    have hOne : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
    have hNum : Continuous (fun _ : ℝ => (a : ℂ) ^ 2) := continuous_const
    have hDen : Continuous (fun θ : ℝ => (circleMap c R θ) ^ 2) := hCirc.pow 2
    have hFrac : Continuous (fun θ : ℝ => (a : ℂ) ^ 2 / (circleMap c R θ) ^ 2) :=
      hNum.div hDen fun θ => pow_ne_zero 2 (hNZ θ)
    have hJac : Continuous (fun θ : ℝ => sharpAirfoilJacobian a (circleMap c R θ)) := hOne.sub hFrac
    exact hJac.mul hTan
  have hWV : Continuous (fun θ : ℝ => W (γ θ)) := by
    rw [show (fun θ => W (γ θ)) = (fun θ => Wreg (circleMap c R θ)) from funext hTrace]
    exact continuous_iff_continuousAt.mpr fun θ =>
      (hDiffReg _ (sharp_circle_mem a c θ)).continuousAt.comp (continuous_circleMap c R).continuousAt
  have hBlasius := blasius_contour (s := ∅) (ρ := ρ) (U := ‖Q‖) (pInf := pInf)
    (a := (0 : ℝ)) (b := 2 * Real.pi) (γ := γ) (γ' := γ') (W := W)
    (p := sharpAirfoilPressure a c Q ρ pInf) Real.two_pi_pos.le Set.countable_empty
    hGeom.2.2.2.2.2.2.1 hγ.continuousOn (fun θ _ => hDeriv θ)
    (hγ'.intervalIntegrable _ _) (((hWV.pow 2).mul hγ').intervalIntegrable _ _)
    (fun θ _ => by rw [hPull]; exact sharp_cylinder_streamline a c Q G θ hR)
    (fun _ _ => rfl)
  constructor
  · change (∫ θ in (0 : ℝ)..2 * Real.pi, W (γ θ) * γ' θ) = (G : ℂ)
    rw [hCirculation, hFInt]
    dsimp [B]
    field_simp [hπ, Complex.I_ne_zero]
  · change pressureForceOnContour (sharpAirfoilPressure a c Q ρ pInf) γ γ' 0 (2 * Real.pi) = _
    rw [hBlasius, blasiusContourForce, hPressureInt, hGInt]
    have hResidue : 2 * (Real.pi : ℂ) * I * (2 * Q * B) = 2 * Q * (G : ℂ) := by
      dsimp [B]
      field_simp [hπ, Complex.I_ne_zero]
      <;> ring
    rw [hResidue]
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring

private theorem sharp_symmetric_gamma (a b U α : ℝ) :
    sharpAirfoilKuttaCirculation a ((-b : ℝ) : ℂ) (sharpAirfoilIncidence U α) =
      -4 * Real.pi * (a + b) * U * Real.sin α := by
  have hi : (Complex.exp (-(α : ℂ) * I)).im = -Real.sin α := by
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hQi : (sharpAirfoilIncidence U α).im = -U * Real.sin α := by
    simp only [sharpAirfoilIncidence, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, add_zero, zero_mul, hi]
    ring
  simp [sharpAirfoilKuttaCirculation, Complex.mul_im, Complex.sub_re, Complex.sub_im, hQi]
  <;> ring

private theorem sharp_symmetric_chord (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    sharpAirfoilChord a ((-b : ℝ) : ℂ) =
      a * (2 + (1 + 2 * (b / a)) * (1 + 1 / (1 + 2 * (b / a)) ^ 2)) := by
  let k := a + 2 * b
  have hk : 0 < k := by dsimp [k]; positivity
  have hD : 0 < 1 + 2 * (b / a) := by positivity
  have hneg : 2 * ((-b : ℝ) : ℂ) - a = -((k : ℝ) : ℂ) := by
    simp only [k, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg]
    ring
  have hMap : sharpAirfoilMap a (-((k : ℝ) : ℂ)) = ((-(k + a ^ 2 / k) : ℝ) : ℂ) := by
    unfold sharpAirfoilMap
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hk.ne']
    <;> ring
  rw [sharpAirfoilChord, hneg, sharp_map_tip a ha, hMap]
  have hReal : 2 * (a : ℂ) - ((-(k + a ^ 2 / k) : ℝ) : ℂ) = ((2 * a + k + a ^ 2 / k : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  dsimp [k] at *
  field_simp [ha.ne', hk.ne', hD.ne']
  <;> ring

/-- The symmetric body has zero streamwise drag. Its signed, chord-normalized lift
matches the supplied exact finite-thickness expression. -/
theorem sharp_airfoil_symmetric_lift (a b U α ρ pInf : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hU : 0 < U) (hρ : 0 < ρ) :
    let c : ℂ := (-b : ℝ)
    let Q := sharpAirfoilIncidence U α
    let F := sharpAirfoilForce a c Q ρ pInf
    (F * Q).re = 0 ∧
    (F * Q).im / U = 4 * Real.pi * ρ * U ^ 2 * (a + b) * Real.sin α ∧
    ((F * Q).im / U) / (ρ / 2 * U ^ 2 * sharpAirfoilChord a c) =
      Stoodfast.Fields.Fluids.Airfoil.liftCoeff α (b / a) 0 := by
  let c : ℂ := (-b : ℝ)
  let Q := sharpAirfoilIncidence U α
  let F := sharpAirfoilForce a c Q ρ pInf
  have hc : c.re < 0 := by simpa [c]
  have hQ : ‖Q‖ = U := by
    dsimp only [Q]
    rw [sharpAirfoilIncidence, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hU,
      ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hQ2 : conj Q * Q = (U : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hQ, Complex.ofReal_pow]
  have hRot : F * Q = -I * (ρ * sharpAirfoilKuttaCirculation a c Q * U ^ 2 : ℝ) := by
    dsimp only [F]
    rw [(sharp_airfoil_pressure_force a c Q ρ pInf ha hc).2]
    calc
      _ = -I * (ρ : ℂ) * sharpAirfoilKuttaCirculation a c Q * (conj Q * Q) := by ring
      _ = _ := by rw [hQ2]; push_cast; ring
  have hLift : (F * Q).im / U = 4 * Real.pi * ρ * U ^ 2 * (a + b) * Real.sin α := by
    rw [hRot]
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add, neg_one_mul, c, Q, sharp_symmetric_gamma]
    field_simp [hU.ne']
    <;> ring
  change (F * Q).re = 0 ∧ _ ∧ _
  refine ⟨by rw [hRot]; simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_self], hLift, ?_⟩
  rw [hLift, sharp_symmetric_chord a b ha hb]
  have hE : 0 < 1 + b / a := by positivity
  have hD : 0 < 1 + 2 * (b / a) := by positivity
  have hN : 0 < 2 + (1 + 2 * (b / a)) * (1 + 1 / (1 + 2 * (b / a)) ^ 2) := by positivity
  simp only [Stoodfast.Fields.Fluids.Airfoil.liftCoeff, zero_div, Real.arctan_zero, add_zero,
    zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, Real.sqrt_sq hE.le, Real.sqrt_sq hN.le]
  field_simp [hU.ne', hρ.ne', ha.ne', hN.ne', hD.ne']
  <;> ring

end Coelestis.ContinuumMechanics
