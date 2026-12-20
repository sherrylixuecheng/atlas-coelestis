import Coelestis.CondensedMatter.AndersonSpectralAveraging

/-!
# CD-07 · Restricted spectral-window averaging

The finite-volume single-site spectral averaging estimate remains valid after
restricting the disorder integral to any measurable window.  This is a useful
finite-volume input for fractional-moment and multiscale arguments.
-/

set_option autoImplicit false
open MeasureTheory
open scoped Matrix

namespace Coelestis.CondensedMatter

/-- A nonnegative bounded single-site density has mass at most `M * π` on
any measurable spectral window when tested against the diagonal resolvent
kernel. -/
theorem anderson_single_site_spectral_window_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ι) (hA : IsUnit A.det)
    (hB : ∀ t : ℝ, IsUnit (A + Matrix.single k k (t : ℂ)).det)
    (hw : ((A⁻¹ k k)⁻¹).im < 0)
    (ρ : ℝ → ℝ) (M : ℝ) (hρ : Measurable ρ)
    (hρ₀ : ∀ t, 0 ≤ ρ t) (hρM : ∀ t, ρ t ≤ M)
    (s : Set ℝ) (hs : MeasurableSet s) :
    let G := fun t : ℝ => ((A + Matrix.single k k (t : ℂ))⁻¹ k k).im
    (∫ t in s, ρ t * G t) ≤ M * Real.pi := by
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
    hiM.mono_set hs
      (ae_of_all _ fun t => mul_nonneg (hρ₀ t) (hK t))
      (ae_of_all _ hbound)
  have hrestricted : (∫ t in s, ρ t * K t) ≤ ∫ t in s, M * K t := by
    exact MeasureTheory.integral_mono_measure (μ := Measure.restrict volume s)
      hiρ.restrict hiM.restrict (ae_of_all _ hbound)
  calc
    (∫ t in s, ρ t * G t) = ∫ t in s, ρ t * K t := by simp_rw [heq]
    _ ≤ ∫ t in s, M * K t := hrestricted
    _ ≤ ∫ t, M * K t := by
      exact MeasureTheory.integral_mono_measure_restrict hs (ae_of_all _ (by positivity))
    _ = M * Real.pi := by rw [integral_const_mul, hm]

end Coelestis.CondensedMatter
