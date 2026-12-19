import Coelestis.QuantumFieldTheory.QEDPolarizationSpinTrace
import Coelestis.QuantumFieldTheory.QEDRadialPolarizationSubtraction

/-!
# QF-13 draft · Off-diagonal Euclidean reduction of the massless vacuum polarization

Two distinct spatial current directions eliminate the metric terms in the even
Dirac trace. The resulting polynomial is independent of the loop-energy
coordinate. In the shifted Euclidean integral the mixed coordinate moment
vanishes by reflection of one coordinate of the centered ball. The remaining
scalar uses the four-dimensional Lebesgue radial density `π²u du` in squared
radius `u`, with loop measure `d⁴ℓ/(2π)⁴`.

The Euclidean denominators and the shifted routing are the starting point of the
integration. The scalar convention is the coefficient of `|q|²δᵢⱼ−qᵢqⱼ`
with the squared charge factored out. The off-diagonal calculation gives that
coefficient when a transverse covariant tensor decomposition is available.
This file does not establish that decomposition for the centered cutoff, justify
shifting a divergent integral, prove a Wick rotation, or derive the physical
charge-renormalization prescription.
-/

set_option autoImplicit false

open Coelestis.ParticlePhysics MeasureTheory Filter Set
open scoped Lorentz.Vector Topology

namespace Coelestis.QuantumFieldTheory

/-- Real even Dirac numerator for the two spatial basis currents. -/
noncomputable def qedOffDiagonalTrace (i j : Fin 3) (l q : Lorentz.Vector) (x : ℝ) : ℝ :=
  let J := partonSlash (Lorentz.Vector.basis (Sum.inr i))
  let K := partonSlash (Lorentz.Vector.basis (Sum.inr j))
  ((qedShiftedPolarizationTrace (partonSlash l) (partonSlash q) J K x +
    qedShiftedPolarizationTrace (-partonSlash l) (partonSlash q) J K x) / 2).re

/-- Distinct spatial indices remove both metric contractions. -/
theorem qed_offDiagonal_trace {i j : Fin 3} (hij : i ≠ j) (l q : Lorentz.Vector) (x : ℝ) :
    qedOffDiagonalTrace i j l q x =
      8 * (l (Sum.inr i) * l (Sum.inr j) - x * (1 - x) * q (Sum.inr i) * q (Sum.inr j)) := by
  dsimp only [qedOffDiagonalTrace]
  rw [qed_polarization_dirac_trace]
  norm_num [Lorentz.Vector.minkowskiProduct_basis_left,
    Lorentz.Vector.minkowskiProduct_basis_right, Lorentz.Vector.basis_apply, hij,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
  ring

/-- Shifted Euclidean numerator integral with loop measure `d⁴ℓ/(2π)⁴`.
For the physical massless spacelike case, `D` is the Feynman denominator. -/
noncomputable def qedEuclideanOffDiagonalComponent (i j : Fin 3) (q : Lorentz.Vector)
    (x D Λ : ℝ) : ℝ :=
  (∫ l in Metric.ball (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)) (Real.sqrt Λ),
    qedOffDiagonalTrace i j ((Lorentz.Vector.equivEuclid 3).symm l) q x /
      (‖l‖ ^ 2 + D) ^ 2) / (2 * Real.pi) ^ 4

/-- Divide by the off-diagonal component of the transverse tensor. -/
noncomputable def qedEuclideanOffDiagonalScalar (i j : Fin 3) (q : Lorentz.Vector)
    (x D Λ : ℝ) : ℝ :=
  qedEuclideanOffDiagonalComponent i j q x D Λ / (-(q (Sum.inr i) * q (Sum.inr j)))

set_option maxHeartbeats 800000 in
private lemma qed_integral_squared_radius (f : ℝ → ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (∫ l in Metric.ball (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)) (Real.sqrt Λ), f (‖l‖ ^ 2)) =
      Real.pi ^ 2 * ∫ u in (0 : ℝ)..Λ, u * f u := by
  let E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)
  let R := Real.sqrt Λ
  let g (r : ℝ) := f (r ^ 2)
  let G := (Iio R).indicator g
  have hDim : Module.finrank ℝ E = 2 * 2 := by simp [E]
  have hVol : (volume : Measure E).real (Metric.ball 0 1) = Real.pi ^ 2 / 2 := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even hDim]
    norm_num [ENNReal.toReal_ofReal, show 0 ≤ Real.pi ^ 2 / 2 by positivity]
  have hRadial :
      (∫ l in Metric.ball (0 : E) R, g ‖l‖) =
        (2 * Real.pi ^ 2) * ∫ r in Ioo (0 : ℝ) R, r ^ 3 * g r := by
    rw [← integral_indicator measurableSet_ball]
    have hLeft :
        (Metric.ball (0 : E) R).indicator (fun l => g ‖l‖) = fun l => G ‖l‖ := by
      funext l
      simp [G, Set.indicator, Metric.mem_ball, dist_zero_right]
    rw [hLeft, integral_fun_norm_addHaar (μ := (volume : Measure E)), hDim, hVol]
    norm_num only [Nat.reduceMul, Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    rw [← mul_assoc, show (4 : ℝ) * (Real.pi ^ 2 / 2) = 2 * Real.pi ^ 2 by ring]
    congr 1
    have hIntegrand : (fun r : ℝ => r ^ 3 * G r) =
        (Iio R).indicator (fun r : ℝ => r ^ 3 * g r) := by
      funext r
      by_cases hr : r < R <;> simp [G, Set.indicator, hr]
    rw [hIntegrand, setIntegral_indicator measurableSet_Iio]
    rfl
  change (∫ l in Metric.ball (0 : E) R, g ‖l‖) = _
  rw [hRadial, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (Real.sqrt_nonneg Λ), ← intervalIntegral.integral_const_mul]
  have hSub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := R) (f := fun r : ℝ => r ^ 2) (f' := fun r => 2 * r)
    (g := fun u => u * f u)
    ((continuous_id.pow 2).continuousOn : ContinuousOn (fun r : ℝ => r ^ 2) (uIcc 0 R))
    (fun r _ => by
      convert (hasDerivAt_id r).pow 2 using 1
      · rfl
      · norm_num [id])
    (fun r hr => by
      have hr₀ : 0 ≤ r := by
        rw [min_eq_left (Real.sqrt_nonneg Λ)] at hr
        exact hr.1.le
      positivity)
  rw [zero_pow (by decide : 2 ≠ 0), Real.sq_sqrt hΛ] at hSub
  rw [← hSub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  unfold g Function.comp
  ring

private lemma qed_integral_mixed_moment {i j : Fin 3} (hij : i ≠ j) (D Λ : ℝ) :
    (∫ l in Metric.ball (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)) (Real.sqrt Λ),
      l (Sum.inr i) * l (Sum.inr j) / (‖l‖ ^ 2 + D) ^ 2) = 0 := by
  let E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)
  let s := Metric.ball (0 : E) (Real.sqrt Λ)
  let f (l : E) := l (Sum.inr i) * l (Sum.inr j) / (‖l‖ ^ 2 + D) ^ 2
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.piLpCongrRight 2
    (fun k => if k = Sum.inr i then LinearIsometryEquiv.neg ℝ
      else LinearIsometryEquiv.refl ℝ ℝ)
  have hPreimage : e ⁻¹' s = s := by
    ext l
    simp [s, Metric.mem_ball, dist_zero_right]
  have hOdd (l : E) : f (e l) = -f l := by
    have hEi : e l (Sum.inr i) = -l (Sum.inr i) := by
      unfold e
      rw [LinearIsometryEquiv.piLpCongrRight_apply]
      change (if ((Sum.inr i : Fin 1 ⊕ Fin 3) = Sum.inr i) then LinearIsometryEquiv.neg ℝ
        else LinearIsometryEquiv.refl ℝ ℝ) (l (Sum.inr i)) = _
      simp
    have hEj : e l (Sum.inr j) = l (Sum.inr j) := by
      unfold e
      rw [LinearIsometryEquiv.piLpCongrRight_apply]
      change (if ((Sum.inr j : Fin 1 ⊕ Fin 3) = Sum.inr i) then LinearIsometryEquiv.neg ℝ
        else LinearIsometryEquiv.refl ℝ ℝ) (l (Sum.inr j)) = _
      simp [Ne.symm hij]
    simp [f, hEi, hEj, neg_mul, neg_div]
  have hIntegral := e.measurePreserving.setIntegral_preimage_emb
    e.toHomeomorph.measurableEmbedding f s
  rw [hPreimage] at hIntegral
  simp only [hOdd, integral_neg] at hIntegral
  change (∫ l in s, f l) = 0
  linarith

set_option maxHeartbeats 800000 in
/-- The centered Euclidean off-diagonal integral has trace factor eight,
angular factor `π²` in squared radius, and loop factor `(2π)⁻⁴`. -/
theorem qed_euclidean_offDiagonal_scalar {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hq : q (Sum.inr i) * q (Sum.inr j) ≠ 0)
    (x : ℝ) {D Λ : ℝ} (hD : 0 < D) (hΛ : 0 ≤ Λ) :
    qedEuclideanOffDiagonalScalar i j q x D Λ =
      (1 / (2 * Real.pi ^ 2)) * (x * (1 - x) * qedRadialPolarization D Λ) := by
  have hMixed (l : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)) :
      qedOffDiagonalTrace i j ((Lorentz.Vector.equivEuclid 3).symm l) q x =
        8 * (l (Sum.inr i) * l (Sum.inr j) -
          x * (1 - x) * (q (Sum.inr i) * q (Sum.inr j))) := by
    rw [qed_offDiagonal_trace hij]
    rw [mul_assoc (x * (1 - x))]
    rfl
  let E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)
  let w := x * (1 - x)
  let Q := q (Sum.inr i) * q (Sum.inr j)
  let R := Real.sqrt Λ
  let g (l : E) := ((‖l‖ ^ 2 + D) ^ 2)⁻¹
  let m (l : E) := l (Sum.inr i) * l (Sum.inr j)
  have hG : Continuous g :=
    (((continuous_norm.pow 2).add continuous_const).pow 2).inv₀
      (fun l => pow_ne_zero 2 (add_pos_of_nonneg_of_pos (sq_nonneg ‖l‖) hD).ne')
  have hM : Continuous m := (PiLp.continuous_apply 2 _ (Sum.inr i)).mul (PiLp.continuous_apply 2 _ (Sum.inr j))
  have hIntG : IntegrableOn g (Metric.ball (0 : E) R) :=
    (hG.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)).mono_set Metric.ball_subset_closedBall
  have hIntMG : IntegrableOn (fun l => m l * g l) (Metric.ball (0 : E) R) :=
    ((hM.mul hG).continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)).mono_set
      Metric.ball_subset_closedBall
  have hSplit : (∫ l in Metric.ball (0 : E) R,
      qedOffDiagonalTrace i j ((Lorentz.Vector.equivEuclid 3).symm l) q x /
        (‖l‖ ^ 2 + D) ^ 2) =
        8 * ((∫ l in Metric.ball (0 : E) R, m l * g l) -
          w * Q * ∫ l in Metric.ball (0 : E) R, g l) := by
    rw [← integral_const_mul (w * Q),
      ← integral_sub hIntMG (hIntG.const_mul (w * Q)), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with l
    rw [hMixed]
    simp only [g, m, w, Q, div_eq_mul_inv]
    ring
  unfold qedEuclideanOffDiagonalScalar qedEuclideanOffDiagonalComponent
  rw [hSplit, show (∫ l in Metric.ball (0 : E) R, m l * g l) = 0 by
    simpa only [m, g, ← div_eq_mul_inv] using qed_integral_mixed_moment hij D Λ]
  rw [show (∫ l in Metric.ball (0 : E) R, g l) = Real.pi ^ 2 * qedRadialPolarization D Λ by
    simpa only [qedRadialPolarization, ← div_eq_mul_inv] using
      (qed_integral_squared_radius (fun u => ((u + D) ^ 2)⁻¹) hΛ)]
  change (8 * (0 - w * Q * (Real.pi ^ 2 * qedRadialPolarization D Λ)) /
    (2 * Real.pi) ^ 4) / (-Q) = _
  field_simp [Q, hq, Real.pi_ne_zero]
  ring

/-- If the component belongs to a tensor with the specified transverse form,
the resulting scalar is its transverse form factor. -/
theorem qed_euclidean_transverse_form_factor {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hq : q (Sum.inr i) * q (Sum.inr j) ≠ 0)
    (x : ℝ) {D Λ : ℝ} (hD : 0 < D) (hΛ : 0 ≤ Λ) (P : ℝ)
    (hTransverse : qedEuclideanOffDiagonalComponent i j q x D Λ =
      -(q (Sum.inr i) * q (Sum.inr j)) * P) :
    P = (1 / (2 * Real.pi ^ 2)) * (x * (1 - x) * qedRadialPolarization D Λ) := by
  have h := qed_euclidean_offDiagonal_scalar hij q hq x hD hΛ
  rw [qedEuclideanOffDiagonalScalar, hTransverse, mul_comm _ P,
    mul_div_cancel_right₀ _ (neg_ne_zero.mpr hq)] at h
  exact h

/-- For two nonzero
spatial momentum projections of squared magnitudes `1` and `exp(2t)`,
the common-cutoff subtraction gives the existing polarization logarithm. -/
theorem qed_euclidean_offDiagonal_subtraction_limit {i j : Fin 3} (hij : i ≠ j)
    (q₀ q₁ : Lorentz.Vector) (hq₀ : q₀ (Sum.inr i) * q₀ (Sum.inr j) ≠ 0)
    (hq₁ : q₁ (Sum.inr i) * q₁ (Sum.inr j) ≠ 0)
    (t : ℝ) (hSize₀ : ‖q₀.spatialPart‖ ^ 2 = 1)
    (hSize₁ : ‖q₁.spatialPart‖ ^ 2 = Real.exp (2 * t)) :
    Tendsto (fun n : ℕ => ∫ x in Ioo (0 : ℝ) 1,
      qedEuclideanOffDiagonalScalar i j q₀ x (‖q₀.spatialPart‖ ^ 2 * (x * (1 - x))) ((n : ℝ) + 1) -
      qedEuclideanOffDiagonalScalar i j q₁ x (‖q₁.spatialPart‖ ^ 2 * (x * (1 - x))) ((n : ℝ) + 1))
      atTop (𝓝 (qedPolarizationLog t)) := by
  refine (qed_massless_polarization_cutoff_limit t).congr' ?_
  filter_upwards with n
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hw : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hΛ : 0 ≤ (n : ℝ) + 1 := by positivity
  rw [hSize₀, hSize₁, one_mul, qed_euclidean_offDiagonal_scalar hij q₀ hq₀ x hw hΛ,
    qed_euclidean_offDiagonal_scalar hij q₁ hq₁ x (mul_pos (Real.exp_pos _) hw) hΛ]
  ring

end Coelestis.QuantumFieldTheory
