import Coelestis.CondensedMatter.AndersonSingleSiteResolvent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# CD-07 · Single-site spectral averaging of the finite-volume resolvent

For the convention (H − z)⁻¹ with positive imaginary part of z, the inverse
diagonal Green function has negative imaginary part. Taking that sign and the
invertibility of the single-site perturbations as explicit hypotheses, the
diagonal imaginary part is a translated Cauchy kernel of integral π. A
nonnegative single-site density bounded by M consequently gives an average
at most Mπ. This establishes a resolvent averaging estimate in finite volume.
Almost-sure localization and spatial decay in the spectrum remain open.
-/

set_option autoImplicit false
open MeasureTheory
open scoped Matrix

namespace Coelestis.CondensedMatter

/-- Integrability and total mass of the positive single-site resolvent kernel. -/
theorem anderson_single_site_kernel_mass (w : ℂ) (hw : w.im < 0) :
    Integrable (fun t : ℝ => ((w + (t : ℂ))⁻¹).im) ∧
      (∫ t : ℝ, ((w + (t : ℂ))⁻¹).im) = Real.pi := by
  let b := -w.im
  have hb : 0 < b := neg_pos.mpr hw
  let q := fun t : ℝ => (1 + (b⁻¹ * t) ^ 2)⁻¹
  have hker (t : ℝ) : ((w + (t : ℂ))⁻¹).im = b⁻¹ * q (t + w.re) := by
    simp only [Complex.inv_im, Complex.normSq_apply, Complex.add_im, Complex.ofReal_im,
      add_zero, Complex.add_re, Complex.ofReal_re]
    change -w.im / ((w.re + t) * (w.re + t) + w.im * w.im) =
      b⁻¹ * (1 + (b⁻¹ * (t + w.re)) ^ 2)⁻¹
    have ha : (w.re + t) * (w.re + t) + w.im * w.im ≠ 0 := by
      have hsq := sq_pos_of_ne_zero hw.ne
      nlinarith [sq_nonneg (w.re + t)]
    have hq : 1 + (b⁻¹ * (t + w.re)) ^ 2 ≠ 0 := by positivity
    change b / ((w.re + t) * (w.re + t) + w.im * w.im) = _
    have hb' : w.im = -b := (neg_neg w.im).symm
    rw [hb'] at ha ⊢
    field_simp [hb.ne', ha, hq]
    <;> ring
  simp_rw [hker]
  have hqint : Integrable q := integrable_inv_one_add_mul_sq (inv_ne_zero hb.ne')
  constructor
  · exact (hqint.comp_add_right w.re).const_mul b⁻¹
  · rw [integral_const_mul, integral_add_right_eq_self q w.re]
    change b⁻¹ * (∫ t : ℝ, (1 + (b⁻¹ * t) ^ 2)⁻¹) = Real.pi
    rw [integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hb)]
    field_simp [hb.ne']

/-- The finite-volume diagonal imaginary part has exact unweighted average
and a bound against every measurable bounded nonnegative density. -/
theorem anderson_single_site_spectral_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ι) (hA : IsUnit A.det)
    (hB : ∀ t : ℝ, IsUnit (A + Matrix.single k k (t : ℂ)).det)
    (hw : ((A⁻¹ k k)⁻¹).im < 0)
    (ρ : ℝ → ℝ) (M : ℝ) (hρ : Measurable ρ)
    (hρ₀ : ∀ t, 0 ≤ ρ t) (hρM : ∀ t, ρ t ≤ M) :
    let G := fun t : ℝ => ((A + Matrix.single k k (t : ℂ))⁻¹ k k).im
    (∫ t, G t) = Real.pi ∧ (∫ t, ρ t * G t) ≤ M * Real.pi := by
  let w := (A⁻¹ k k)⁻¹
  let K := fun t : ℝ => ((w + (t : ℂ))⁻¹).im
  have hDiag : A⁻¹ k k ≠ 0 := by
    intro h
    rw [h, inv_zero, Complex.zero_im] at hw
    exact (lt_irrefl _ hw)
  have heq (t : ℝ) : ((A + Matrix.single k k (t : ℂ))⁻¹ k k).im = K t := by
    rw [anderson_single_site_resolvent_diagonal A k (t : ℂ) hA (hB t) hDiag]
  obtain ⟨hi, hm⟩ := anderson_single_site_kernel_mass w hw
  have hK (t : ℝ) : 0 ≤ K t := by
    change 0 ≤ ((w + (t : ℂ))⁻¹).im
    rw [Complex.inv_im, Complex.add_im, Complex.ofReal_im, add_zero]
    exact div_nonneg (neg_nonneg.mpr hw.le) (Complex.normSq_nonneg _)
  have hbound (t : ℝ) : ρ t * K t ≤ M * K t :=
    mul_le_mul_of_nonneg_right (hρM t) (hK t)
  have hiM : Integrable (fun t => M * K t) := hi.const_mul M
  have hiρ : Integrable (fun t => ρ t * K t) :=
    hiM.mono_nonneg (hρ.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (ae_of_all _ fun t => mul_nonneg (hρ₀ t) (hK t)) (ae_of_all _ hbound)
  dsimp only
  simp_rw [heq]
  refine ⟨hm, ?_⟩
  calc
    _ ≤ ∫ t, M * K t := integral_mono hiρ hiM hbound
    _ = M * Real.pi := by rw [integral_const_mul, hm]

end Coelestis.CondensedMatter
