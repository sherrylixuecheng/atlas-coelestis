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

/-- The centered Euclidean off-diagonal integral has trace factor eight,
angular factor `π²` in squared radius, and loop factor `(2π)⁻⁴`. -/
theorem qed_euclidean_offDiagonal_scalar {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hq : q (Sum.inr i) * q (Sum.inr j) ≠ 0)
    (x : ℝ) {D Λ : ℝ} (hD : 0 < D) (hΛ : 0 ≤ Λ) :
    qedEuclideanOffDiagonalScalar i j q x D Λ =
      (1 / (2 * Real.pi ^ 2)) * (x * (1 - x) * qedRadialPolarization D Λ) := by
  have hTrace (l : Lorentz.Vector) :
      qedMassiveOffDiagonalTrace i j l q x 0 = qedOffDiagonalTrace i j l q x := by
    simp [qedMassiveOffDiagonalTrace, qedOffDiagonalTrace, qedMassiveShiftedPolarizationTrace,
      qedShiftedPolarizationTrace]
  simpa only [qedMassiveEuclideanOffDiagonalScalar, qedEuclideanOffDiagonalScalar,
    qedEuclideanOffDiagonalComponent, hTrace] using
    (qed_massive_euclidean_offDiagonal_scalar hij q hq x 0 hD hΛ)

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
