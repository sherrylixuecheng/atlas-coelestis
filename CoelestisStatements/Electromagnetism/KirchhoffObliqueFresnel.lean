import CoelestisStatements.Electromagnetism.KirchhoffScreenFresnel

/-!
# EL-10 · Fresnel limit of the Kirchhoff integral at oblique incidence

Scalar, monochromatic diffraction in `ℝ³`, real wavenumber `k`, screen plane `x₂ = c`, observation
point at height `z > 0` above it, as in `Electromagnetism.KirchhoffScreenFresnel` (EL-63). That
module proves the Fresnel limit of the Kirchhoff screen integral only at normal incidence, where
the incident data satisfy `∂Uᵢ/∂x₂ = ik Uᵢ`. Here the incident data satisfy `∂Uᵢ/∂x₂ = ikγ Uᵢ`
with a real direction cosine `|γ| ≤ 1`. For an incident plane wave `e^{ik d·y}` with unit
direction `d`, `γ = d₂ = cos θ`, with `θ` the angle of incidence measured from the screen normal.

Results.

1. *Oblique Fresnel limit* (`kirchhoffField_fresnel_error_oblique`). The Kirchhoff field of data
   `Uᵢ`, `ikγ Uᵢ` on an aperture of squared transverse radius at most `S` about `x` differs from
   `((1 + γ)/2)` times the Fresnel field `kirchhoffFresnelField` by at most
   `(1/4π) · kirchhoffFresnelBound k z S · ‖Uᵢ‖_{L¹(A)}`, the same bound as at normal incidence.
   The factor `(1 + cos θ)/2` is the Fresnel–Kirchhoff inclination factor at paraxial observation
   (`cos(n, s) → 1`). At `γ = 1` the statement is EL-63's `kirchhoffField_fresnel_error`.
2. *Plane-wave form* (`kirchhoffField_fresnel_error_planeWave`). The aperture data are the exact
   traces of the plane wave `planeWave3 k d` and of its `x₂`-derivative on the screen, with
   `d₀² + d₁² + d₂² = 1`; the inclination factor is `(1 + d₂)/2` and the bound involves the
   aperture area. The derivative trace is computed in `kirchhoffPartial3_planeWave3`.
3. *Chain from the box* (`kirchhoff_box_fresnel_error_oblique`): for a Helmholtz solution in the
   box, `|u(x₀) - ((1+γ)/2)·Fresnel field - five-face remainder|` is at most the aperture
   approximation error (EL-63.5) plus the oblique paraxial error of 1.

Proof sketch. With `P` the paraxial phase and `N = (-ik + 1/z) P / z` the paraxial normal kernel,
`∂G - ikγ G + (1+γ) ik P/z = (∂G - N) - ikγ (G - P/z) + P/z²`; the three terms are bounded by
`kirchhoff_paraxial_normal_error`, `|k||γ| ≤ |k|` times `kirchhoffGreen_paraxial_error`, and
`1/z²`. The plane-wave derivative is the chain rule for `exp` of a linear form.

Not covered: the oblique Fraunhofer (shifted Fourier transform) step, a bound for `|γ| > 1`
(evanescent data), Rayleigh–Sommerfeld kernels, general smooth domains, vector diffraction.

Catalogue: EL-10 (draft module, imports EL-63's `KirchhoffScreenFresnel`).
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Real Set
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The scalar plane wave `e^{ik (d₀ y₀ + d₁ y₁ + d₂ y₂)}` of wavenumber `k` and direction `d`. -/
noncomputable def planeWave3 (k : ℝ) (d : Fin 3 → ℝ) (y : E3) : ℂ :=
  diffractionPhase (k * (d 0 * y 0 + d 1 * y 1 + d 2 * y 2))

/-- The plane wave has unit modulus. -/
theorem norm_planeWave3 (k : ℝ) (d : Fin 3 → ℝ) (y : E3) : ‖planeWave3 k d y‖ = 1 := by
  sorry

/-- The `x₂`-derivative of the plane wave is `ik d₂` times the plane wave. -/
theorem kirchhoffPartial3_planeWave3 (k : ℝ) (d : Fin 3 → ℝ) (y : E3) :
    kirchhoffPartial3 (planeWave3 k d) 2 y = Complex.I * k * d 2 * planeWave3 k d y := by
  sorry

/-- **Fresnel limit of the Kirchhoff integral at oblique incidence.** For incident data with
`∂Uᵢ = ikγ Uᵢ`, `|γ| ≤ 1`, on an aperture within squared transverse distance `S` of `x`, the
Kirchhoff field differs from `(1 + γ)/2` times the Fresnel field by at most
`(1/4π) · kirchhoffFresnelBound k z S · ‖Uᵢ‖_{L¹(A)}`. -/
theorem kirchhoffField_fresnel_error_oblique (k z S γ : ℝ) (hz : 0 < z) (hγ : |γ| ≤ 1)
    (A : Set ScreenPlane) (U : ScreenPlane → ℂ) (x : ScreenPlane) (hU : IntegrableOn U A)
    (hAperture : ∀ᵐ r ∂volume.restrict A, ‖x - r‖ ^ 2 ≤ S) :
    ‖kirchhoffField k z A U (fun r => Complex.I * k * γ * U r) x -
        (((1 + γ) / 2 : ℝ) : ℂ) * kirchhoffFresnelField k z A U x‖ ≤
      1 / (4 * π) * kirchhoffFresnelBound k z S * ∫ r in A, ‖U r‖ := by
  sorry

/-- **Oblique plane-wave incidence.** If the aperture data are the traces on the screen `x₂ = c`
of a unit-direction plane wave `e^{ik d·y}` and of its `x₂`-derivative, the Kirchhoff field
differs from `(1 + d₂)/2` times the Fresnel field of the trace by at most
`(1/4π) · kirchhoffFresnelBound k z S` times the aperture area. -/
theorem kirchhoffField_fresnel_error_planeWave (k z S c : ℝ) (hz : 0 < z) (d : Fin 3 → ℝ)
    (hd : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1) (A : Set ScreenPlane) (hAfin : volume A ≠ ⊤)
    (x : ScreenPlane) (hAperture : ∀ᵐ r ∂volume.restrict A, ‖x - r‖ ^ 2 ≤ S) :
    ‖kirchhoffField k z A (fun r => planeWave3 k d (screenPoint3 c r))
          (fun r => kirchhoffPartial3 (planeWave3 k d) 2 (screenPoint3 c r)) x -
        (((1 + d 2) / 2 : ℝ) : ℂ) *
          kirchhoffFresnelField k z A (fun r => planeWave3 k d (screenPoint3 c r)) x‖ ≤
      1 / (4 * π) * kirchhoffFresnelBound k z S * volume.real A := by
  sorry

/-- **From the box integral to the Fresnel kernel at oblique incidence.** For a Helmholtz solution
in the box and oblique Kirchhoff data (`∂Uᵢ = ikγ Uᵢ`, `|γ| ≤ 1`) on the aperture, the field at
`x₀` minus `(1+γ)/2` times the Fresnel field and minus the five-face remainder is bounded by the
aperture-approximation error plus the oblique paraxial error. -/
theorem kirchhoff_box_fresnel_error_oblique (k z S γ : ℝ) (hz : 0 < z) (hγ : |γ| ≤ 1)
    (u : E3 → ℂ) (x : ScreenPlane) (a b : Fin 3 → ℝ) (hu : ContDiff ℝ 2 u)
    (hx0 : a 0 < x 0 ∧ x 0 < b 0) (hx1 : a 1 < x 1 ∧ x 1 < b 1) (hzb : a 2 + z < b 2)
    (hHelmholtz : ∀ y : E3, (∀ i, y i ∈ Icc (a i) (b i)) →
      kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0)
    (A : Set ScreenPlane) (hA : MeasurableSet A) (hAR : A ⊆ screenRect a b)
    (Ui : ScreenPlane → ℂ) (hUi : IntegrableOn Ui A)
    (hAperture : ∀ᵐ r ∂volume.restrict A, ‖x - r‖ ^ 2 ≤ S) :
    ‖u (screenPoint3 (a 2 + z) x) - (((1 + γ) / 2 : ℝ) : ℂ) * kirchhoffFresnelField k z A Ui x -
        kirchhoffScreenRemainder k u (screenPoint3 (a 2 + z) x) a b‖ ≤
      1 / (4 * π) *
          ((|k| + 1 / z) * (1 / z) *
              (∫ r in screenRect a b, ‖u (screenPoint3 (a 2) r) - A.indicator Ui r‖) +
            1 / z * ∫ r in screenRect a b,
              ‖kirchhoffPartial3 u 2 (screenPoint3 (a 2) r) -
                A.indicator (fun r => Complex.I * k * γ * Ui r) r‖) +
        1 / (4 * π) * kirchhoffFresnelBound k z S * ∫ r in A, ‖Ui r‖ := by
  sorry

end Coelestis.Electromagnetism
