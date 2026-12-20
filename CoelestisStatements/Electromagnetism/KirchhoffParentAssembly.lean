import CoelestisStatements.Electromagnetism.KirchhoffScreenFresnel
import CoelestisStatements.Electromagnetism.KirchhoffExactScreenAssembly

/-!
# EL-10 · Finite-box Kirchhoff-to-Fresnel assembly

This file combines the finite-box Kirchhoff representation, the aperture
approximation estimate, and the paraxial Fresnel estimate.  The additional
zero-trace hypothesis makes the five-face remainder vanish, so the resulting
bound is directly on the field minus the Fresnel aperture field.  The theorem
is the finite-box, normal-incidence version of EL-10.  It does not assert a
half-space radiation limit or an oblique-incidence formula.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Real Set
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The finite-box Kirchhoff diffraction estimate with the omitted-face
remainder removed when all five omitted face traces vanish.
Human reference: Kirchhoff's scalar diffraction construction and its Fresnel
paraxial limit are discussed in Born--Wolf, *Principles of Optics*,
https://doi.org/10.1017/CBO9781139644181. -/
theorem kirchhoff_parent_fresnel_error (k z S : ℝ) (hz : 0 < z)
    (u : E3 → ℂ) (x : ScreenPlane) (a b : Fin 3 → ℝ) (hu : ContDiff ℝ 2 u)
    (hx0 : a 0 < x 0 ∧ x 0 < b 0) (hx1 : a 1 < x 1 ∧ x 1 < b 1)
    (hzb : a 2 + z < b 2)
    (hHelmholtz : ∀ y : E3, (∀ i, y i ∈ Icc (a i) (b i)) →
      kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0)
    (hZero : ∀ i c, c = a i ∨ c = b i →
      kirchhoffFaceTraceBound k u (screenPoint3 (a 2 + z) x) a b i c = 0)
    (A : Set ScreenPlane) (hA : MeasurableSet A) (hAR : A ⊆ screenRect a b)
    (Ui : ScreenPlane → ℂ) (hUi : IntegrableOn Ui A)
    (hAperture : ∀ᵐ r ∂volume.restrict A, ‖x - r‖ ^ 2 ≤ S) :
    ‖u (screenPoint3 (a 2 + z) x) - kirchhoffFresnelField k z A Ui x‖ ≤
      1 / (4 * π) *
          ((|k| + 1 / z) * (1 / z) *
              (∫ r in screenRect a b, ‖u (screenPoint3 (a 2) r) - A.indicator Ui r‖) +
            1 / z * ∫ r in screenRect a b,
              ‖kirchhoffPartial3 u 2 (screenPoint3 (a 2) r) -
                A.indicator (fun r => Complex.I * k * Ui r) r‖) +
        1 / (4 * π) * kirchhoffFresnelBound k z S * ∫ r in A, ‖Ui r‖ := by
  have h := kirchhoff_box_fresnel_error k z S hz u x a b hu hx0 hx1 hzb
    hHelmholtz A hA hAR Ui hUi hAperture
  have hExact := kirchhoff_exact_screen_of_zero_omitted_trace k z hz u x a b hu hx0 hx1 hzb
    hHelmholtz hZero
  have hRep := kirchhoff_box_screen_representation k z hz u x a b hu hx0 hx1 hzb hHelmholtz
  have hR : kirchhoffScreenRemainder k u (screenPoint3 (a 2 + z) x) a b = 0 := by
    calc
      kirchhoffScreenRemainder k u (screenPoint3 (a 2 + z) x) a b =
          (kirchhoffField k z (screenRect a b)
            (fun r => u (screenPoint3 (a 2) r))
            (fun r => kirchhoffPartial3 u 2 (screenPoint3 (a 2) r)) x +
            kirchhoffScreenRemainder k u (screenPoint3 (a 2 + z) x) a b) -
            kirchhoffField k z (screenRect a b)
              (fun r => u (screenPoint3 (a 2) r))
              (fun r => kirchhoffPartial3 u 2 (screenPoint3 (a 2) r)) x := by ring
      _ = u (screenPoint3 (a 2 + z) x) -
          kirchhoffField k z (screenRect a b)
            (fun r => u (screenPoint3 (a 2) r))
            (fun r => kirchhoffPartial3 u 2 (screenPoint3 (a 2) r)) x := by rw [← hRep]
      _ = 0 := by rw [hExact]; ring
  simpa [hR] using h

end Coelestis.Electromagnetism
