import Mathlib
import Coelestis.Electromagnetism.KirchhoffBoxRepresentation
import Coelestis.Electromagnetism.KirchhoffObliquityError

/-!
# EL-10 · From the Kirchhoff box integral to the Fresnel kernel

Scalar, monochromatic diffraction in `ℝ³` (`EuclideanSpace ℝ (Fin 3)`, Lebesgue measure), real
wavenumber `k`. The screen is the bottom face `x₂ = a₂` of a box `B = [a, b]`; the observation
point is `x₀ = (x, a₂ + z)` with `z > 0` and `x` inside the transverse rectangle
`R = [a₀,b₀]×[a₁,b₁]` (`screenRect`). Points of the screen plane are written `r ∈ ℝ²`
(`ScreenPlane`) and lifted to `ℝ³` by `screenPoint3 c r = (r, c)`.

Results, in the order of the argument.

1. *Screen kernel* (`kirchhoffGreen3_screenPoint3`, `kirchhoffPartial3_green_screenPoint3`).
   On the plane at height `z` below `x₀`, the outgoing Green function `e^{ik|y-x₀|}/(4π|y-x₀|)`
   and its `x₂`-derivative are `1/(4π)` times the screen-plane kernels `kirchhoffGreen` and
   `kirchhoffGreenNormalDeriv` of EL-22 (`e^{iks}/s` and `(ik - 1/s)(e^{iks}/s)(-z/s)`,
   `s = √(|x-r|² + z²)`; the factor `-z/s` is the obliquity factor).
2. *Screen form of the box integral* (`kirchhoff_box_screen_representation`). For `u` `C²` on
   `ℝ³` solving `Δu + k²u = 0` on `B`, Kirchhoff's integral theorem on the box (EL-61) reads
   `u(x₀) = kirchhoffField k z R U ∂₂U x + (five other faces)`, where `U`, `∂₂U` are the exact
   traces of `u` and `∂u/∂x₂` on the screen face and `kirchhoffField` is
   `(1/4π) ∫_R (U ∂G/∂n - G ∂U/∂n)`. The other faces are kept as the explicit quantity
   `kirchhoffScreenRemainder`; nothing is assumed about them.
3. *Kirchhoff aperture approximation, with its error* (`kirchhoff_aperture_approximation_error`).
   Kirchhoff's boundary values put given incident data `Uᵢ`, `∂Uᵢ` on a measurable aperture
   `A ⊆ R` and zero on the opaque part of the screen. The theorem does **not** assume the true
   traces equal these values (for a Helmholtz solution they cannot, except trivially, by unique
   continuation). It bounds `|u(x₀) - kirchhoffField k z A Uᵢ ∂Uᵢ x - remainder|` by
   `(1/4π)[(|k| + 1/z)(1/z) ‖U - 1_A Uᵢ‖_{L¹(R)} + (1/z) ‖∂₂U - 1_A ∂Uᵢ‖_{L¹(R)}]`.
4. *Paraxial (Fresnel) limit* (`kirchhoffField_fresnel_error`). For normally incident data
   `∂Uᵢ = ik Uᵢ` on an aperture of squared transverse radius at most `S` about `x`, the Kirchhoff
   field differs from the Fresnel field `(e^{ikz}/(iλz)) ∫_A e^{ik|x-r|²/(2z)} Uᵢ`
   (`kirchhoffFresnelField`, `k = 2π/λ`) by at most `(1/4π) · kirchhoffFresnelBound k z S · ‖Uᵢ‖_{L¹(A)}`.
   The bound collects the obliquity error (`S/(2z²)` per power of `z/s`), the quadratic-phase
   error `|k|S²/(8z³)` and the near-field term `1/z²` of the normal derivative that the Fresnel
   kernel drops; relative to the leading `|k|/z` it is small when `S ≪ z²`, `k S² ≪ z³` and
   `kz ≫ 1`. `kirchhoffFresnelField_eq_fresnelField` identifies the target with
   `fresnelField` of EL-44 (`e^{ikz}` times the paraxial kernel with `a = k/(2z)`), so EL-44's
   Fraunhofer step applies to it.
5. *Chain* (`kirchhoff_box_fresnel_error`): `|u(x₀) - Fresnel field - remainder|` is at most the
   sum of the two error terms in 3 and 4.

Version chosen: the Fresnel–Kirchhoff boundary integral (both `U` and `∂U/∂n` prescribed),
not the Rayleigh–Sommerfeld forms; normal incidence for the paraxial step.

Proof sketch. (1) `‖(r, c) - (x, c+z)‖ = √(|x-r|² + z²)`, and the derivative along `e₂` is
computed on the line `t ↦ (r, c+t)` by the chain rule for `√(ρ² + (t-z)²)` and uniqueness of
derivatives. (2) Transport the bottom-face integral from `Fin 2 → ℝ` to `ScreenPlane` by the
volume-preserving `WithLp.toLp`, then use (1) pointwise; the other five faces are rearranged by
`ring`. (3) Rewrite the aperture field as an integral over `R` of the integrand with indicator
data, subtract by linearity (traces of a `C²` field are continuous on the compact rectangle,
hence integrable) and bound `|G| ≤ 1/z`, `|∂G| ≤ (|k| + 1/z)/z`. (4) Write the kernel difference
as `(∂G - N) - ik(G - P/z) + P/z²` with `P` the paraxial phase and `N` the paraxial normal
kernel, and use the drafts `paraxial_obliquity_power_error` (`n = 1`) and
`kirchhoff_paraxial_normal_error`.

Not covered: general smooth domains and curved screens; the size of the five-face remainder (an
unbounded screen with a radiation condition would be needed to drop it); oblique incidence and
general `∂Uᵢ`; Rayleigh–Sommerfeld kernels; vector diffraction; complex `k`.

Catalogue: EL-10 (draft module toward the Kirchhoff aperture approximation and the Fresnel
kernel). Uses the out-of-build drafts `Electromagnetism.ParaxialKernelError` and
`Electromagnetism.KirchhoffObliquityError`.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Real Set
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The point `(r, c)` of `ℝ³` on the plane `x₂ = c`. -/
noncomputable def screenPoint3 (c : ℝ) (r : ScreenPlane) : E3 :=
  WithLp.toLp 2 (Fin.insertNth 2 c (WithLp.ofLp r))

/-- Distance between points on two parallel planes: `‖(r, c) - (x, c')‖ = √(|x-r|² + (c-c')²)`. -/
theorem norm_screenPoint3_sub (c c' : ℝ) (r x : ScreenPlane) :
    ‖screenPoint3 c r - screenPoint3 c' x‖ = Real.sqrt (‖x - r‖ ^ 2 + (c - c') ^ 2) := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  congr 1
  rw [Fin.sum_univ_succAbove _ 2]
  simp [screenPoint3, Fin.sum_univ_two, sq_abs]
  ring

/-- Moving `(r, c)` along `e₂` by `t` gives `(r, c + t)`. -/
theorem screenPoint3_add_single (c t : ℝ) (r : ScreenPlane) :
    screenPoint3 c r + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = screenPoint3 (c + t) r := by
  ext i
  fin_cases i <;> simp [screenPoint3] <;> rfl

/-- On the screen plane, the outgoing Green function of `ℝ³` is `1/(4π)` times the screen kernel
`e^{iks}/s` with `s = screenDist z x r`. -/
theorem kirchhoffGreen3_screenPoint3 (k z c : ℝ) (x r : ScreenPlane) :
    kirchhoffGreen3 k (screenPoint3 c r - screenPoint3 (c + z) x) =
      kirchhoffGreen k z x r / (4 * π) := by
  rw [kirchhoffGreen3, norm_screenPoint3_sub, show (c - (c + z)) ^ 2 = z ^ 2 by ring,
    kirchhoffGreen, ← screenDist]
  push_cast
  rw [div_div]
  ring_nf

/-- On the screen plane, the `x₂`-derivative of the outgoing Green function is `1/(4π)` times
the normal-derivative kernel `(ik - 1/s)(e^{iks}/s)(-z/s)` of the screen plane. -/
theorem kirchhoffPartial3_green_screenPoint3 (k z c : ℝ) (x r : ScreenPlane) (hz : 0 < z) :
    kirchhoffPartial3 (fun y => kirchhoffGreen3 k (y - screenPoint3 (c + z) x)) 2
        (screenPoint3 c r) = kirchhoffGreenNormalDeriv k z x r / (4 * π) := by
  have hs0pos : 0 < screenDist z x r := hz.trans_le (le_screenDist hz x r)
  have hne : screenPoint3 c r - screenPoint3 (c + z) x ≠ 0 := by
    intro h
    have := norm_screenPoint3_sub c (c + z) r x
    rw [h, norm_zero, show (c - (c + z)) ^ 2 = z ^ 2 by ring, ← screenDist] at this
    linarith
  have h1 : DifferentiableAt ℝ (kirchhoffGreen3 k)
      (screenPoint3 c r - screenPoint3 (c + z) x) :=
    (contDiffAt_kirchhoffGreen3 k hne).differentiableAt (by norm_num)
  have hdiff : DifferentiableAt ℝ (fun y => kirchhoffGreen3 k (y - screenPoint3 (c + z) x))
      (screenPoint3 c r) :=
    DifferentiableAt.comp (g := kirchhoffGreen3 k) (f := fun y => y - screenPoint3 (c + z) x)
      (screenPoint3 c r) h1 (differentiableAt_id.sub_const _)
  have hl : HasDerivAt (fun t : ℝ => screenPoint3 c r + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add (screenPoint3 c r)
  have hline := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hfs : ((fun y => kirchhoffGreen3 k (y - screenPoint3 (c + z) x)) ∘
        fun t : ℝ => screenPoint3 c r + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      fun t : ℝ => Complex.exp (Complex.I * k * ((Real.sqrt (‖x - r‖ ^ 2 + (t - z) ^ 2) : ℝ) : ℂ)) /
        (4 * π * ((Real.sqrt (‖x - r‖ ^ 2 + (t - z) ^ 2) : ℝ) : ℂ)) := by
    funext t
    simp only [Function.comp_apply, screenPoint3_add_single, kirchhoffGreen3,
      norm_screenPoint3_sub, show c + t - (c + z) = t - z by ring]
  rw [hfs] at hline
  have hs0' : Real.sqrt (‖x - r‖ ^ 2 + (0 - z) ^ 2) = screenDist z x r := by
    rw [screenDist]; ring_nf
  have hsd : HasDerivAt (fun t : ℝ => Real.sqrt (‖x - r‖ ^ 2 + (t - z) ^ 2))
      (-z / screenDist z x r) 0 := by
    have hin : HasDerivAt (fun t : ℝ => ‖x - r‖ ^ 2 + (t - z) ^ 2) (2 * (0 - z)) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).sub_const z).pow 2).const_add (‖x - r‖ ^ 2)
    have hpos : ‖x - r‖ ^ 2 + (0 - z) ^ 2 ≠ 0 := by
      have : 0 < (0 - z) ^ 2 := by nlinarith
      positivity
    have := hin.sqrt hpos
    convert this using 1
    rw [hs0']
    field_simp
    ring
  have hsC := hsd.ofReal_comp
  have hnum := (hsC.const_mul (Complex.I * k)).cexp
  have hden := hsC.const_mul (4 * (π : ℂ))
  have hs0C : ((screenDist z x r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0pos.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hden0 : 4 * (π : ℂ) * ((Real.sqrt (‖x - r‖ ^ 2 + (0 - z) ^ 2) : ℝ) : ℂ) ≠ 0 := by
    rw [hs0']; exact mul_ne_zero (mul_ne_zero (by norm_num) hπ) hs0C
  have hq := hnum.div hden hden0
  have huniq := hline.unique hq
  rw [kirchhoffPartial3, huniq, hs0', kirchhoffGreenNormalDeriv, kirchhoffGreen]
  push_cast
  field_simp
  ring


/-- The screen rectangle: transverse cross-section `[a₀,b₀]×[a₁,b₁]` of the box, as a subset of
the screen plane. -/
def screenRect (a b : Fin 3 → ℝ) : Set ScreenPlane :=
  WithLp.ofLp ⁻¹' Icc (a ∘ (2 : Fin 3).succAbove) (b ∘ (2 : Fin 3).succAbove)

/-- The screen rectangle is compact. -/
theorem isCompact_screenRect (a b : Fin 3 → ℝ) : IsCompact (screenRect a b) :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isCompact_preimage.2 isCompact_Icc

/-- The screen rectangle is measurable. -/
theorem measurableSet_screenRect (a b : Fin 3 → ℝ) : MeasurableSet (screenRect a b) :=
  (isCompact_screenRect a b).isClosed.measurableSet

/-- Flux of the Kirchhoff integrand through the face `xᵢ = c` of the box `[a, b]`. -/
noncomputable def kirchhoffBoxFace (k : ℝ) (u : E3 → ℂ) (x₀ : E3) (a b : Fin 3 → ℝ) (i : Fin 3)
    (c : ℝ) : ℂ :=
  ∫ w in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - x₀)) u i
      (WithLp.toLp 2 (Fin.insertNth i c w))

/-- Contribution of the five faces other than the screen face `x₂ = a₂`. -/
noncomputable def kirchhoffScreenRemainder (k : ℝ) (u : E3 → ℂ) (x₀ : E3) (a b : Fin 3 → ℝ) : ℂ :=
  (kirchhoffBoxFace k u x₀ a b 0 (b 0) - kirchhoffBoxFace k u x₀ a b 0 (a 0)) +
    (kirchhoffBoxFace k u x₀ a b 1 (b 1) - kirchhoffBoxFace k u x₀ a b 1 (a 1)) +
    kirchhoffBoxFace k u x₀ a b 2 (b 2)

/-- The bottom-face term of Kirchhoff's box integral (outward normal `-e₂`) is the Kirchhoff
screen integral `(1/4π) ∫_R (U ∂G/∂n - G ∂U/∂n)` of the exact traces of `u` and `∂₂u`. -/
theorem kirchhoff_box_screen_face (k z : ℝ) (hz : 0 < z) (u : E3 → ℂ) (x : ScreenPlane)
    (a b : Fin 3 → ℝ) :
    -kirchhoffBoxFace k u (screenPoint3 (a 2 + z) x) a b 2 (a 2) =
      kirchhoffField k z (screenRect a b) (fun r => u (screenPoint3 (a 2) r))
        (fun r => kirchhoffPartial3 u 2 (screenPoint3 (a 2) r)) x := by
  rw [kirchhoffField, screenRect, ← (PiLp.volume_preserving_toLp (Fin 2)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]
  rw [kirchhoffBoxFace, ← integral_neg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun w _ => ?_
  change -kirchhoffGreenFlux3 _ u 2 (screenPoint3 (a 2) (WithLp.toLp 2 w)) = _
  rw [kirchhoffGreenFlux3, kirchhoffGreen3_screenPoint3,
    kirchhoffPartial3_green_screenPoint3 k z (a 2) x _ hz, kirchhoffIntegrand]
  ring


/-- **Kirchhoff's integral theorem in screen form.** For `u` `C²` solving the Helmholtz equation on
the box, the field at `x₀ = (x, a₂ + z)` is the Kirchhoff screen integral of its own traces on
the face `x₂ = a₂` plus the explicit contribution of the five other faces. -/
theorem kirchhoff_box_screen_representation (k z : ℝ) (hz : 0 < z) (u : E3 → ℂ)
    (x : ScreenPlane) (a b : Fin 3 → ℝ) (hu : ContDiff ℝ 2 u)
    (hx0 : a 0 < x 0 ∧ x 0 < b 0) (hx1 : a 1 < x 1 ∧ x 1 < b 1) (hzb : a 2 + z < b 2)
    (hHelmholtz : ∀ y : E3, (∀ i, y i ∈ Icc (a i) (b i)) →
      kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0) :
    u (screenPoint3 (a 2 + z) x) =
      kirchhoffField k z (screenRect a b) (fun r => u (screenPoint3 (a 2) r))
          (fun r => kirchhoffPartial3 u 2 (screenPoint3 (a 2) r)) x +
        kirchhoffScreenRemainder k u (screenPoint3 (a 2 + z) x) a b := by
  have hInside : ∀ i, a i < screenPoint3 (a 2 + z) x i ∧ screenPoint3 (a 2 + z) x i < b i := by
    intro i
    fin_cases i
    · exact hx0
    · exact hx1
    · simp only [screenPoint3]
      refine ⟨?_, ?_⟩ <;> simp <;> linarith
  have h := kirchhoff_box_representation k u (screenPoint3 (a 2 + z) x) a b hu hInside hHelmholtz
  rw [Fin.sum_univ_three] at h
  rw [← kirchhoff_box_screen_face k z hz, kirchhoffScreenRemainder]
  simp only [kirchhoffBoxFace]
  rw [h]
  ring

/-- Integrability of the Kirchhoff integrand on a set, for boundary data integrable there. -/
theorem integrableOn_kirchhoffIntegrand (k : ℝ) {z : ℝ} (hz : 0 < z) (U dU : ScreenPlane → ℂ)
    (x : ScreenPlane) (S : Set ScreenPlane) (hU : IntegrableOn U S) (hdU : IntegrableOn dU S) :
    IntegrableOn (kirchhoffIntegrand k z U dU x) S := by
  unfold kirchhoffIntegrand
  refine Integrable.sub ?_ ?_
  · exact hU.mul_bdd (continuous_kirchhoffGreenNormalDeriv k hz x).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_kirchhoffGreenNormalDeriv_le hz x))
  · exact hdU.bdd_mul (continuous_kirchhoffGreen k hz x).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_kirchhoffGreen_le hz x))

/-- Kirchhoff's boundary values (data `U`, `dU` on the aperture `A`, zero on the rest of a
larger screen `S ⊇ A`) give the same field as integrating over the aperture alone. -/
theorem kirchhoffField_indicator (k z : ℝ) {A S : Set ScreenPlane} (hA : MeasurableSet A)
    (hAS : A ⊆ S) (U dU : ScreenPlane → ℂ) (x : ScreenPlane) :
    kirchhoffField k z S (A.indicator U) (A.indicator dU) x = kirchhoffField k z A U dU x := by
  have hpt : kirchhoffIntegrand k z (A.indicator U) (A.indicator dU) x =
      A.indicator (kirchhoffIntegrand k z U dU x) := by
    funext r
    by_cases hr : r ∈ A <;> simp [kirchhoffIntegrand, hr]
  rw [kirchhoffField, kirchhoffField, hpt, setIntegral_indicator hA, Set.inter_eq_right.2 hAS]

/-- **Kirchhoff's aperture approximation with an explicit error.** Replacing the true screen
traces by Kirchhoff's boundary values (incident data `Uᵢ`, `∂Uᵢ` on the aperture `A`, zero on
the opaque screen) changes the screen integral by at most the `L¹` deviation of the traces from
those values, weighted by the kernel bounds `(|k| + 1/z)/z` and `1/z`. -/
theorem kirchhoff_aperture_approximation_error (k z : ℝ) (hz : 0 < z) (u : E3 → ℂ)
    (x : ScreenPlane) (a b : Fin 3 → ℝ) (hu : ContDiff ℝ 2 u)
    (hx0 : a 0 < x 0 ∧ x 0 < b 0) (hx1 : a 1 < x 1 ∧ x 1 < b 1) (hzb : a 2 + z < b 2)
    (hHelmholtz : ∀ y : E3, (∀ i, y i ∈ Icc (a i) (b i)) →
      kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0)
    (A : Set ScreenPlane) (hA : MeasurableSet A) (hAR : A ⊆ screenRect a b)
    (Ui dUi : ScreenPlane → ℂ) (hUi : IntegrableOn Ui A) (hdUi : IntegrableOn dUi A) :
    ‖u (screenPoint3 (a 2 + z) x) - kirchhoffField k z A Ui dUi x -
        kirchhoffScreenRemainder k u (screenPoint3 (a 2 + z) x) a b‖ ≤
      1 / (4 * π) *
        ((|k| + 1 / z) * (1 / z) *
            (∫ r in screenRect a b, ‖u (screenPoint3 (a 2) r) - A.indicator Ui r‖) +
          1 / z * ∫ r in screenRect a b,
            ‖kirchhoffPartial3 u 2 (screenPoint3 (a 2) r) - A.indicator dUi r‖) := by
  set R := screenRect a b with hRdef
  set U : ScreenPlane → ℂ := fun r => u (screenPoint3 (a 2) r) with hUdef
  set dU : ScreenPlane → ℂ := fun r => kirchhoffPartial3 u 2 (screenPoint3 (a 2) r) with hdUdef
  have hP : Continuous (screenPoint3 (a 2)) := by
    unfold screenPoint3
    fun_prop
  have hUc : Continuous U := hu.continuous.comp hP
  have hdUc : Continuous dU := by
    have h1 : Continuous fun y => fderiv ℝ u y := hu.continuous_fderiv (by norm_num)
    exact (h1.clm_apply continuous_const).comp hP
  have hRc := isCompact_screenRect a b
  have hUR : IntegrableOn U R := hUc.continuousOn.integrableOn_compact hRc
  have hdUR : IntegrableOn dU R := hdUc.continuousOn.integrableOn_compact hRc
  have hUiR : IntegrableOn (A.indicator Ui) R :=
    (integrable_indicator_iff hA).2 hUi |>.integrableOn
  have hdUiR : IntegrableOn (A.indicator dUi) R :=
    (integrable_indicator_iff hA).2 hdUi |>.integrableOn
  have hrep := kirchhoff_box_screen_representation k z hz u x a b hu hx0 hx1 hzb hHelmholtz
  rw [hrep, ← kirchhoffField_indicator k z hA hAR,
    show ∀ p q s : ℂ, p + q - s - q = p - s from fun p q s => by ring]
  have hI1 := integrableOn_kirchhoffIntegrand k hz U dU x R hUR hdUR
  have hI2 := integrableOn_kirchhoffIntegrand k hz _ _ x R hUiR hdUiR
  have hdiff : kirchhoffField k z R U dU x -
      kirchhoffField k z R (A.indicator Ui) (A.indicator dUi) x =
      ((1 / (4 * π) : ℝ) : ℂ) * ∫ r in R, kirchhoffIntegrand k z
        (fun r => U r - A.indicator Ui r) (fun r => dU r - A.indicator dUi r) x r := by
    rw [kirchhoffField, kirchhoffField, ← mul_sub, ← integral_sub hI1 hI2]
    push_cast
    congr 1
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [kirchhoffIntegrand]
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hg : IntegrableOn (fun r => (|k| + 1 / z) * (1 / z) * ‖U r - A.indicator Ui r‖ +
      1 / z * ‖dU r - A.indicator dUi r‖) R :=
    ((hUR.sub hUiR).norm.const_mul _).add ((hdUR.sub hdUiR).norm.const_mul _)
  refine (norm_integral_le_of_norm_le hg (ae_of_all _ fun r => ?_)).trans (le_of_eq ?_)
  · rw [kirchhoffIntegrand]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine add_le_add ?_ ?_
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_kirchhoffGreenNormalDeriv_le hz x r) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right (norm_kirchhoffGreen_le hz x r) (norm_nonneg _)
  · have h1 : IntegrableOn (fun r => (|k| + 1 / z) * (1 / z) * ‖U r - A.indicator Ui r‖) R :=
      (hUR.sub hUiR).norm.const_mul _
    have h2 : IntegrableOn (fun r => 1 / z * ‖dU r - A.indicator dUi r‖) R :=
      (hdUR.sub hdUiR).norm.const_mul _
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul]


/-- Paraxial error of the screen Green function: `|e^{iks}/s - e^{ik(z + ρ²/2z)}/z|` is at most
`(ρ²/(2z²) + |k|ρ⁴/(8z³))/z`, `ρ = |x - r|`. -/
theorem kirchhoffGreen_paraxial_error (k z : ℝ) (x r : ScreenPlane) (hz : 0 < z) :
    ‖kirchhoffGreen k z x r - kirchhoffParaxialPhase k z x r / z‖ ≤
      (‖x - r‖ ^ 2 / (2 * z ^ 2) + |k| * ((‖x - r‖ ^ 2) ^ 2 / (8 * z ^ 3))) / z := by
  have hd : 0 < screenDist z x r := hz.trans_le (le_screenDist hz x r)
  have hdC : (screenDist z x r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hd' : screenDist z x r = Real.sqrt (z ^ 2 + ‖x - r‖ ^ 2) := by
    rw [screenDist, add_comm]
  have h1 := paraxial_obliquity_power_error k z (‖x - r‖ ^ 2) 1 hz (sq_nonneg _)
  rw [← hd'] at h1
  have heq : kirchhoffGreen k z x r - kirchhoffParaxialPhase k z x r / z =
      (((z / screenDist z x r : ℝ) : ℂ) ^ 1 * diffractionPhase (k * screenDist z x r) -
        diffractionPhase (k * (z + ‖x - r‖ ^ 2 / (2 * z)))) / z := by
    simp only [kirchhoffGreen, kirchhoffParaxialPhase, diffractionPhase, pow_one,
      Complex.ofReal_div, Complex.ofReal_mul]
    field_simp
  rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le]
  apply div_le_div_of_nonneg_right _ hz.le
  simpa using h1

/-- The scalar Fresnel field `(e^{ikz}/(iλz)) ∫_A e^{ik|x-r|²/(2z)} U(r) dr`, written with
`k = 2π/λ`, so that `1/(iλ) = -ik/(2π)`. -/
noncomputable def kirchhoffFresnelField (k z : ℝ) (A : Set ScreenPlane) (U : ScreenPlane → ℂ)
    (x : ScreenPlane) : ℂ :=
  (-(Complex.I * k) / (2 * π * z)) * ∫ r in A, kirchhoffParaxialPhase k z x r * U r

/-- Pointwise kernel error between the Kirchhoff kernel at normal incidence and the Fresnel
kernel, at squared transverse distance at most `S`. -/
noncomputable def kirchhoffFresnelBound (k z S : ℝ) : ℝ :=
  (|k| * (2 * (S / (2 * z ^ 2)) + |k| * (S ^ 2 / (8 * z ^ 3))) +
      (3 * (S / (2 * z ^ 2)) + |k| * (S ^ 2 / (8 * z ^ 3))) / z) / z +
    |k| * ((S / (2 * z ^ 2) + |k| * (S ^ 2 / (8 * z ^ 3))) / z) + 1 / z ^ 2

/-- The Fresnel field is `e^{ikz}/(iλz)` times EL-44's `fresnelField` of the aperture-masked
data with quadratic-phase coefficient `k/(2z)`. -/
theorem kirchhoffFresnelField_eq_fresnelField (k z : ℝ) {A : Set ScreenPlane}
    (hA : MeasurableSet A) (U : ScreenPlane → ℂ) (x : ScreenPlane) (hz : 0 < z) :
    kirchhoffFresnelField k z A U x =
      (-(Complex.I * k) / (2 * π * z)) * diffractionPhase (k * z) *
        fresnelField (A.indicator U) (k / (2 * z)) x := by
  rw [kirchhoffFresnelField, fresnelField, ← integral_indicator hA,
    mul_assoc (-(Complex.I * (k : ℂ)) / (2 * π * z)),
    ← integral_const_mul (diffractionPhase (k * z))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  by_cases hr : r ∈ A
  · simp only [Set.indicator_of_mem hr, kirchhoffParaxialPhase, diffractionPhase]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
  · simp [Set.indicator_of_notMem hr]

/-- **Fresnel limit of the Kirchhoff integral.** For normally incident data `∂Uᵢ = ik Uᵢ` on an
aperture within squared transverse distance `S` of `x`, the Kirchhoff field differs from the
Fresnel field by at most `(1/4π) · kirchhoffFresnelBound k z S · ‖Uᵢ‖_{L¹(A)}`. -/
theorem kirchhoffField_fresnel_error (k z S : ℝ) (hz : 0 < z)
    (A : Set ScreenPlane) (U : ScreenPlane → ℂ) (x : ScreenPlane) (hU : IntegrableOn U A)
    (hAperture : ∀ᵐ r ∂volume.restrict A, ‖x - r‖ ^ 2 ≤ S) :
    ‖kirchhoffField k z A U (fun r => Complex.I * k * U r) x - kirchhoffFresnelField k z A U x‖ ≤
      1 / (4 * π) * kirchhoffFresnelBound k z S * ∫ r in A, ‖U r‖ := by
  have hdU : IntegrableOn (fun r => Complex.I * k * U r) A := hU.const_mul _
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
  set c : ℂ := -(2 * Complex.I * k) / z with hc
  have hI3 : IntegrableOn (fun r => U r * (c * kirchhoffParaxialPhase k z x r)) A := by
    have h := hI2.const_mul c
    refine h.congr (ae_of_all _ fun r => ?_)
    simp only
    ring
  have hF : kirchhoffFresnelField k z A U x =
      ((1 / (4 * π) : ℝ) : ℂ) * ∫ r in A, U r * (c * kirchhoffParaxialPhase k z x r) := by
    rw [kirchhoffFresnelField, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [hc]
    push_cast
    field_simp
    ring
  have hdiff : kirchhoffField k z A U (fun r => Complex.I * k * U r) x -
      kirchhoffFresnelField k z A U x =
      ((1 / (4 * π) : ℝ) : ℂ) * ∫ r in A, U r *
        ((kirchhoffGreenNormalDeriv k z x r - kirchhoffParaxialNormal k z x r) -
          Complex.I * k * (kirchhoffGreen k z x r - kirchhoffParaxialPhase k z x r / z) +
          kirchhoffParaxialPhase k z x r / z ^ 2) := by
    rw [kirchhoffField, hF]
    push_cast
    rw [← mul_sub, ← integral_sub hI1 hI3]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [kirchhoffIntegrand, kirchhoffParaxialNormal, hc]
    field_simp
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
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
  have hIk : ‖Complex.I * (k : ℂ)‖ = |k| := by simp
  calc _ ≤ ‖kirchhoffGreenNormalDeriv k z x r - kirchhoffParaxialNormal k z x r‖ +
        ‖Complex.I * (k : ℂ)‖ *
          ‖kirchhoffGreen k z x r - kirchhoffParaxialPhase k z x r / z‖ +
        ‖kirchhoffParaxialPhase k z x r / (z : ℂ) ^ 2‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_mul]
    _ ≤ kirchhoffFresnelBound k z (‖x - r‖ ^ 2) := by
        rw [hPz, hIk, kirchhoffFresnelBound]
        exact add_le_add (add_le_add hN (mul_le_mul_of_nonneg_left hG (abs_nonneg k))) le_rfl
    _ ≤ kirchhoffFresnelBound k z S := by
        unfold kirchhoffFresnelBound
        gcongr

/-- **From the box integral to the Fresnel kernel.** For a Helmholtz solution in the box and
normally incident Kirchhoff data on the aperture, the field at `x₀` minus the Fresnel field and
the five-face remainder is bounded by the aperture-approximation error plus the paraxial error. -/
theorem kirchhoff_box_fresnel_error (k z S : ℝ) (hz : 0 < z) (u : E3 → ℂ)
    (x : ScreenPlane) (a b : Fin 3 → ℝ) (hu : ContDiff ℝ 2 u)
    (hx0 : a 0 < x 0 ∧ x 0 < b 0) (hx1 : a 1 < x 1 ∧ x 1 < b 1) (hzb : a 2 + z < b 2)
    (hHelmholtz : ∀ y : E3, (∀ i, y i ∈ Icc (a i) (b i)) →
      kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0)
    (A : Set ScreenPlane) (hA : MeasurableSet A) (hAR : A ⊆ screenRect a b)
    (Ui : ScreenPlane → ℂ) (hUi : IntegrableOn Ui A)
    (hAperture : ∀ᵐ r ∂volume.restrict A, ‖x - r‖ ^ 2 ≤ S) :
    ‖u (screenPoint3 (a 2 + z) x) - kirchhoffFresnelField k z A Ui x -
        kirchhoffScreenRemainder k u (screenPoint3 (a 2 + z) x) a b‖ ≤
      1 / (4 * π) *
          ((|k| + 1 / z) * (1 / z) *
              (∫ r in screenRect a b, ‖u (screenPoint3 (a 2) r) - A.indicator Ui r‖) +
            1 / z * ∫ r in screenRect a b,
              ‖kirchhoffPartial3 u 2 (screenPoint3 (a 2) r) -
                A.indicator (fun r => Complex.I * k * Ui r) r‖) +
        1 / (4 * π) * kirchhoffFresnelBound k z S * ∫ r in A, ‖Ui r‖ := by
  have h1 := kirchhoff_aperture_approximation_error k z hz u x a b hu hx0 hx1 hzb hHelmholtz A hA
    hAR Ui (fun r => Complex.I * k * Ui r) hUi (hUi.const_mul _)
  have h2 := kirchhoffField_fresnel_error k z S hz A Ui x hUi hAperture
  refine le_trans (le_of_eq_of_le ?_ (norm_add_le _ _)) (add_le_add h1 h2)
  congr 1
  ring

end Coelestis.Electromagnetism
