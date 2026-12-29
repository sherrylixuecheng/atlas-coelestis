import Coelestis.Electromagnetism.KirchhoffScreenFresnel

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
  unfold planeWave3 diffractionPhase
  exact Complex.norm_exp_I_mul_ofReal _

/-- The `x₂`-derivative of the plane wave is `ik d₂` times the plane wave. -/
theorem kirchhoffPartial3_planeWave3 (k : ℝ) (d : Fin 3 → ℝ) (y : E3) :
    kirchhoffPartial3 (planeWave3 k d) 2 y = Complex.I * k * d 2 * planeWave3 k d y := by
  set ℓ : E3 →L[ℝ] ℝ := k • (d 0 • EuclideanSpace.proj (0 : Fin 3) +
    d 1 • EuclideanSpace.proj (1 : Fin 3) + d 2 • EuclideanSpace.proj (2 : Fin 3)) with hℓ
  have hlin : HasFDerivAt (fun y : E3 => ((ℓ y : ℝ) : ℂ)) (Complex.ofRealCLM.comp ℓ) y :=
    (Complex.ofRealCLM.comp ℓ).hasFDerivAt
  have hI := hlin.const_mul Complex.I
  have hexp := hI.cexp
  have hfun : planeWave3 k d = fun y : E3 => Complex.exp (Complex.I * ((ℓ y : ℝ) : ℂ)) := by
    funext y
    simp [planeWave3, diffractionPhase, hℓ, mul_add]
  unfold kirchhoffPartial3
  rw [hfun, hexp.fderiv]
  simp [hℓ]
  ring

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
  have hdU : IntegrableOn (fun r => Complex.I * k * γ * U r) A := hU.const_mul _
  have hI1 := integrableOn_kirchhoffIntegrand k hz U _ x A hU hdU
  have hPc : Continuous (kirchhoffParaxialPhase k z x) := by
    unfold kirchhoffParaxialPhase diffractionPhase
    fun_prop
  have hPn : ∀ r, ‖kirchhoffParaxialPhase k z x r‖ = 1 := fun r =>
    Complex.norm_exp_I_mul_ofReal _
  have hI2 : IntegrableOn (fun r => kirchhoffParaxialPhase k z x r * U r) A :=
    hU.bdd_mul hPc.aestronglyMeasurable (Filter.Eventually.of_forall fun r => (hPn r).le)
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := -((1 + γ) * Complex.I * k) / z with hc
  have hI3 : IntegrableOn (fun r => U r * (c * kirchhoffParaxialPhase k z x r)) A := by
    have h := hI2.const_mul c
    refine h.congr (ae_of_all _ fun r => ?_)
    simp only
    ring
  have hF : (((1 + γ) / 2 : ℝ) : ℂ) * kirchhoffFresnelField k z A U x =
      ((1 / (4 * π) : ℝ) : ℂ) * ∫ r in A, U r * (c * kirchhoffParaxialPhase k z x r) := by
    rw [kirchhoffFresnelField, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [hc]
    push_cast
    field_simp
    ring
  have hdiff : kirchhoffField k z A U (fun r => Complex.I * k * γ * U r) x -
      (((1 + γ) / 2 : ℝ) : ℂ) * kirchhoffFresnelField k z A U x =
      ((1 / (4 * π) : ℝ) : ℂ) * ∫ r in A, U r *
        ((kirchhoffGreenNormalDeriv k z x r - kirchhoffParaxialNormal k z x r) -
          Complex.I * k * γ * (kirchhoffGreen k z x r - kirchhoffParaxialPhase k z x r / z) +
          kirchhoffParaxialPhase k z x r / z ^ 2) := by
    rw [kirchhoffField, hF]
    push_cast
    rw [← mul_sub, ← integral_sub hI1 hI3]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [kirchhoffIntegrand, kirchhoffParaxialNormal, hc]
    field_simp
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    mul_assoc (1 / (4 * π))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hU.norm.const_mul _) ?_
  filter_upwards [hAperture] with r hr
  rw [norm_mul, mul_comm (kirchhoffFresnelBound k z S)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hN := kirchhoff_paraxial_normal_error k z x r hz
  dsimp only at hN
  have hG := kirchhoffGreen_paraxial_error k z x r hz
  have hPz : ‖kirchhoffParaxialPhase k z x r / (z : ℂ) ^ 2‖ = 1 / z ^ 2 := by
    rw [norm_div, hPn, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz.le]
  have hIk : ‖Complex.I * (k : ℂ) * (γ : ℂ)‖ ≤ |k| := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    calc |k| * |γ| ≤ |k| * 1 := mul_le_mul_of_nonneg_left hγ (abs_nonneg k)
      _ = |k| := mul_one _
  calc _ ≤ ‖kirchhoffGreenNormalDeriv k z x r - kirchhoffParaxialNormal k z x r‖ +
        ‖Complex.I * (k : ℂ) * (γ : ℂ)‖ *
          ‖kirchhoffGreen k z x r - kirchhoffParaxialPhase k z x r / z‖ +
        ‖kirchhoffParaxialPhase k z x r / (z : ℂ) ^ 2‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_mul]
    _ ≤ ‖kirchhoffGreenNormalDeriv k z x r - kirchhoffParaxialNormal k z x r‖ +
        |k| * ‖kirchhoffGreen k z x r - kirchhoffParaxialPhase k z x r / z‖ +
        ‖kirchhoffParaxialPhase k z x r / (z : ℂ) ^ 2‖ := by
        gcongr
    _ ≤ kirchhoffFresnelBound k z (‖x - r‖ ^ 2) := by
        rw [hPz, kirchhoffFresnelBound]
        exact add_le_add (add_le_add hN (mul_le_mul_of_nonneg_left hG (abs_nonneg k))) le_rfl
    _ ≤ kirchhoffFresnelBound k z S := by
        unfold kirchhoffFresnelBound
        gcongr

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
  have hγ : |d 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2 + 1),
      sq_nonneg (d 2 - 1)]
  have hPc : Continuous fun r => planeWave3 k d (screenPoint3 c r) := by
    unfold planeWave3 diffractionPhase screenPoint3
    fun_prop
  have hU : IntegrableOn (fun r => planeWave3 k d (screenPoint3 c r)) A := by
    have h1 : IntegrableOn (fun _ : ScreenPlane => (1 : ℂ)) A := integrableOn_const hAfin
    exact (h1.bdd_mul hPc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => (norm_planeWave3 k d _).le)).congr
      (ae_of_all _ fun r => by simp)
  have hdU : (fun r => kirchhoffPartial3 (planeWave3 k d) 2 (screenPoint3 c r)) =
      fun r => Complex.I * k * d 2 * planeWave3 k d (screenPoint3 c r) := by
    funext r
    exact kirchhoffPartial3_planeWave3 k d _
  have hmain := kirchhoffField_fresnel_error_oblique k z S (d 2) hz hγ A _ x hU hAperture
  rw [hdU]
  refine hmain.trans (le_of_eq ?_)
  congr 1
  simp only [norm_planeWave3]
  rw [setIntegral_const, smul_eq_mul, mul_one]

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
  have h1 := kirchhoff_aperture_approximation_error k z hz u x a b hu hx0 hx1 hzb hHelmholtz A hA
    hAR Ui (fun r => Complex.I * k * γ * Ui r) hUi (hUi.const_mul _)
  have h2 := kirchhoffField_fresnel_error_oblique k z S γ hz hγ A Ui x hUi hAperture
  refine le_trans (le_of_eq_of_le ?_ (norm_add_le _ _)) (add_le_add h1 h2)
  congr 1
  ring

end Coelestis.Electromagnetism
