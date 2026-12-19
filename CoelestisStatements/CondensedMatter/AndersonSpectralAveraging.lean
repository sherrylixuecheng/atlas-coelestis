import CoelestisStatements.CondensedMatter.AndersonSingleSiteResolvent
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
  sorry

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
  sorry

end Coelestis.CondensedMatter
