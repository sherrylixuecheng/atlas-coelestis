import Coelestis.Electromagnetism.KirchhoffScreenFresnel

/-!
# Tests for EL-10 · From the Kirchhoff box integral to the Fresnel kernel

* Known answers: two points above one another on parallel planes are `|c - c'|` apart; the lifted
  screen point has height `c`; the Fresnel field of an empty aperture is zero; with a point-like
  aperture (`S = 0`) the Fresnel kernel bound reduces to the near-field term `1/z²`.
* Witness: the constant solution `u = c` of `Δu = 0` (`k = 0`) in the cube `[-1, 1]³`, the
  observation point `(0, 0, -1/2)` (height `z = 1/2` above the screen face `x₂ = -1`), the whole
  screen rectangle as aperture with unit incident data, and `S = 2` satisfy every hypothesis of
  `kirchhoff_box_fresnel_error` together.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.KirchhoffScreenFresnelTest

open MeasureTheory Set Coelestis.Electromagnetism

local notation "E3" => EuclideanSpace ℝ (Fin 3)

example (c c' : ℝ) (r : ScreenPlane) : ‖screenPoint3 c r - screenPoint3 c' r‖ = |c - c'| := by
  rw [norm_screenPoint3_sub, sub_self, norm_zero]
  simp [Real.sqrt_sq_eq_abs]

example (c : ℝ) (r : ScreenPlane) : screenPoint3 c r 2 = c := by
  simp [screenPoint3]

example (k z : ℝ) (U : ScreenPlane → ℂ) (x : ScreenPlane) :
    kirchhoffFresnelField k z ∅ U x = 0 := by
  simp [kirchhoffFresnelField]

example (k z : ℝ) : kirchhoffFresnelBound k z 0 = 1 / z ^ 2 := by
  simp [kirchhoffFresnelBound]

private theorem laplacian_const (c : ℂ) (x : E3) : kirchhoffLaplacian3 (fun _ => c) x = 0 := by
  simp [kirchhoffLaplacian3]

/-- The cube `[-1, 1]³`. -/
private def lo : Fin 3 → ℝ := fun _ => -1
/-- The cube `[-1, 1]³`. -/
private def hi : Fin 3 → ℝ := fun _ => 1

private theorem aperture_radius :
    ∀ᵐ r ∂volume.restrict (screenRect lo hi), ‖(0 : ScreenPlane) - r‖ ^ 2 ≤ 2 := by
  refine (ae_restrict_iff' (measurableSet_screenRect lo hi)).2 (ae_of_all _ fun r hr => ?_)
  have h0 := hr.1 0
  have h0' := hr.2 0
  have h1 := hr.1 1
  have h1' := hr.2 1
  simp only [lo, hi, Function.comp_apply] at h0 h0' h1 h1'
  rw [zero_sub, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

private theorem unit_integrableOn : IntegrableOn (fun _ : ScreenPlane => (1 : ℂ)) (screenRect lo hi) :=
  integrableOn_const (isCompact_screenRect lo hi).measure_lt_top.ne

/-- Witness: all hypotheses of `kirchhoff_box_fresnel_error` hold together for a constant
Helmholtz solution (`k = 0`) in the cube, unit incident data on the full screen rectangle. -/
private theorem witness (c : ℂ) :
    ‖(fun _ : E3 => c) (screenPoint3 (lo 2 + 1 / 2) 0) -
        kirchhoffFresnelField 0 (1 / 2) (screenRect lo hi) (fun _ => 1) 0 -
        kirchhoffScreenRemainder 0 (fun _ => c) (screenPoint3 (lo 2 + 1 / 2) 0) lo hi‖ ≤
      1 / (4 * Real.pi) *
          ((|(0 : ℝ)| + 1 / (1 / 2)) * (1 / (1 / 2)) *
              (∫ r in screenRect lo hi,
                ‖(fun _ : E3 => c) (screenPoint3 (lo 2) r) -
                  (screenRect lo hi).indicator (fun _ => (1 : ℂ)) r‖) +
            1 / (1 / 2) * ∫ r in screenRect lo hi,
              ‖kirchhoffPartial3 (fun _ : E3 => c) 2 (screenPoint3 (lo 2) r) -
                (screenRect lo hi).indicator
                  (fun r => Complex.I * ((0 : ℝ) : ℂ) * (fun _ => (1 : ℂ)) r) r‖) +
        1 / (4 * Real.pi) * kirchhoffFresnelBound 0 (1 / 2) 2 *
          ∫ r in screenRect lo hi, ‖(fun _ : ScreenPlane => (1 : ℂ)) r‖ :=
  kirchhoff_box_fresnel_error 0 (1 / 2) 2 (by norm_num) (fun _ => c) 0 lo hi contDiff_const
    (by simp [lo, hi]) (by simp [lo, hi]) (by norm_num [lo, hi])
    (fun y _ => by simp [laplacian_const]) (screenRect lo hi) (measurableSet_screenRect lo hi)
    subset_rfl (fun _ => 1) unit_integrableOn aperture_radius

/-! ### Non-degenerate witness: a plane wave `e^{i k y_j}` with `k ≠ 0` -/

/-- Laplacian of `exp ∘ φ` for a real-linear phase `φ`: `Δ e^{φ} = (Σᵢ φ(eᵢ)²) e^{φ}`. -/
private theorem laplacian_cexp (φ : E3 →L[ℝ] ℂ) (x : E3) :
    kirchhoffLaplacian3 (fun y => Complex.exp (φ y)) x =
      (∑ i : Fin 3, φ (EuclideanSpace.single i 1) ^ 2) * Complex.exp (φ x) := by
  have h1 : ∀ y, fderiv ℝ (fun y => Complex.exp (φ y)) y = Complex.exp (φ y) • φ :=
    fun y => (φ.hasFDerivAt.cexp).fderiv
  have h2 : ∀ v : E3, fderiv ℝ (fun y => Complex.exp (φ y) * φ v) x =
      φ v • Complex.exp (φ x) • φ :=
    fun v => ((φ.hasFDerivAt.cexp).mul_const (φ v)).fderiv
  simp only [kirchhoffLaplacian3, h1, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The phase `y ↦ i k y_j` as a real-linear map. -/
private noncomputable def phase (k : ℝ) (j : Fin 3) : E3 →L[ℝ] ℂ :=
  (Complex.I * k) • (Complex.ofRealCLM.comp (EuclideanSpace.proj j))

private theorem phase_apply (k : ℝ) (j : Fin 3) (y : E3) :
    phase k j y = Complex.I * k * (y j : ℂ) := by
  simp [phase]

/-- Known answer: the plane wave `e^{i k y_j}` solves `Δu + k²u = 0` everywhere. -/
private theorem helmholtz_planeWave (k : ℝ) (j : Fin 3) (x : E3) :
    kirchhoffLaplacian3 (fun y => Complex.exp (phase k j y)) x +
      (k : ℂ) ^ 2 * Complex.exp (phase k j x) = 0 := by
  rw [laplacian_cexp]
  have hsum : (∑ i : Fin 3, phase k j (EuclideanSpace.single i 1) ^ 2) = -(k : ℂ) ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp [phase_apply, mul_pow]
    · intro i _ hij
      simp [phase_apply, hij.symm]
    · simp
  rw [hsum]
  ring

private theorem contDiff_planeWave (k : ℝ) (j : Fin 3) :
    ContDiff ℝ 2 (fun y => Complex.exp (phase k j y)) :=
  Complex.contDiff_exp.comp (phase k j).contDiff

/-- The normally incident plane wave `e^{i y₂}` (`k = 1`). -/
private noncomputable def wave : E3 → ℂ := fun y => Complex.exp (phase 1 2 y)

/-- Known answer: on the screen face `x₂ = -1` the wave has the constant trace `e^{-i}`. -/
private theorem wave_trace (r : ScreenPlane) : wave (screenPoint3 (lo 2) r) = Complex.exp (-Complex.I) := by
  simp [wave, phase_apply, screenPoint3, lo]

/-- Witness with an oscillating solution (`k = 1`): the plane wave `e^{i y₂}` travelling along
the screen normal in the cube `[-1, 1]³`, observed at `(0, 0, -1/2)`, with Kirchhoff data equal to
its exact trace `e^{-i}` on the whole screen rectangle. All hypotheses of
`kirchhoff_box_fresnel_error` hold together with a non-zero wavenumber. -/
example :
    ‖wave (screenPoint3 (lo 2 + 1 / 2) 0) -
        kirchhoffFresnelField 1 (1 / 2) (screenRect lo hi) (fun _ => Complex.exp (-Complex.I)) 0 -
        kirchhoffScreenRemainder 1 wave (screenPoint3 (lo 2 + 1 / 2) 0) lo hi‖ ≤
      1 / (4 * Real.pi) *
          ((|(1 : ℝ)| + 1 / (1 / 2)) * (1 / (1 / 2)) *
              (∫ r in screenRect lo hi,
                ‖wave (screenPoint3 (lo 2) r) -
                  (screenRect lo hi).indicator (fun _ => Complex.exp (-Complex.I)) r‖) +
            1 / (1 / 2) * ∫ r in screenRect lo hi,
              ‖kirchhoffPartial3 wave 2 (screenPoint3 (lo 2) r) -
                (screenRect lo hi).indicator
                  (fun r => Complex.I * ((1 : ℝ) : ℂ) *
                    (fun _ => Complex.exp (-Complex.I)) r) r‖) +
        1 / (4 * Real.pi) * kirchhoffFresnelBound 1 (1 / 2) 2 *
          ∫ r in screenRect lo hi, ‖(fun _ : ScreenPlane => Complex.exp (-Complex.I)) r‖ :=
  kirchhoff_box_fresnel_error 1 (1 / 2) 2 (by norm_num) wave 0 lo hi (contDiff_planeWave 1 2)
    (by simp [lo, hi]) (by simp [lo, hi]) (by norm_num [lo, hi])
    (fun y _ => helmholtz_planeWave 1 2 y) (screenRect lo hi) (measurableSet_screenRect lo hi)
    subset_rfl (fun _ => Complex.exp (-Complex.I))
    (integrableOn_const (isCompact_screenRect lo hi).measure_lt_top.ne) aperture_radius

end Coelestis.Electromagnetism.KirchhoffScreenFresnelTest
