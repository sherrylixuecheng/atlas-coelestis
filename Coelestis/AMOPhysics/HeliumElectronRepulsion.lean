import Coelestis.AMOPhysics.HeliumHydrogenicIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# AM-56 · Newton's shell theorem and the helium electron repulsion `5ζ/8`

**What changes against AM-56.** AM-56 (`HeliumVariationalCharge`) takes the trial energy
`ζ² − 2Zζ + (5/8)ζ` as a model input, and `HeliumHydrogenicIntegrals` derives its one-electron
part `ζ² − 2Zζ`. Here the remaining two-electron term is derived: for the hydrogenic 1s density
`ρ_ζ = ψ_ζ² = (ζ³/π) e^{−2ζ|x|}` in `ℝ³`,
`∫∫ ρ_ζ(x) ρ_ζ(y) / |x − y| dy dx = 5ζ/8` (Hartree units).

* `coulomb_angular_average`: the angular average of the Coulomb kernel, in the polar-angle form
  `∫₀^π sin θ / √(s² − 2sr cos θ + r²) dθ = 2 / max(s, r)` for `s ≥ 0`, `r > 0`, `s ≠ r`
  (Archimedes' hat-box reduction: averaged over the sphere `|y| = r`, `1/|x − y|` equals
  `1/max(|x|, r)`).
* `newton_shell_theorem`: Newton's shell theorem in `ℝ³` for any nonnegative measurable radial
  profile `f` (Lebesgue integrals, so no integrability hypothesis):
  `∫ f(|y|)/|x − y| dy = 4π ∫₀^∞ r² f(r) / max(|x|, r) dr`.
* `hydrogenic1s_potential`: the electrostatic potential of `ρ_ζ` at `x ≠ 0` is
  `1/|x| − (ζ + 1/|x|) e^{−2ζ|x|}`.
* `helium_electron_repulsion`: the iterated six-dimensional integral equals `5ζ/8`.
* `helium_trial_energy_derived`: with the one-electron integrals of `HeliumHydrogenicIntegrals`,
  the three expectation values of the product state add up to AM-56's `ζ² − 2Zζ + (5/8)ζ`.

**Setting.** Space is `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure; `ζ > 0`. In Lean
`1/0 = 0`; this only changes integrands on the null diagonal `x = y`. The repulsion is stated as
the iterated Bochner integral (first over `y`, then over `x`).

**Proof sketch.** A reflection moves `x` onto the first axis. Two applications of planar polar
coordinates (first in the two transverse coordinates, then in the (axial, cylindrical-radius)
half-plane) give spherical coordinates. The polar-angle integral has the antiderivative
`√(s² − 2sr cos θ + r²)/(sr)`. For `ρ_ζ` the radial integrals are elementary; the final integral
reduces to Euler integrals `∫₀^∞ r^k e^{−br} dr = k!/b^{k+1}`.

**Not covered.** The six-dimensional product-state reduction of `⟨H⟩` and the variational
principle (AM-56.3 keeps it as a hypothesis); integrals over the joint product measure on
`ℝ³ × ℝ³` (only the iterated form is stated); the sphere-measure form of the hat-box lemma.

Catalogue id: AM-56. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open MeasureTheory Set Real
open scoped ENNReal

noncomputable def aer_coord3 : ℝ × ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.finTwoArrow).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

theorem aer_coord3_mp : MeasurePreserving aer_coord3 volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.finTwoArrow (α := ℝ)).symm) volume volume :=
    MeasurePreserving.prod (MeasurePreserving.id volume) (volume_preserving_finTwoArrow ℝ).symm
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h3 := PiLp.volume_preserving_toLp (Fin 3)
  exact (h1.trans h2).trans h3

theorem aer_coord3_apply (p : ℝ × ℝ × ℝ) (i : Fin 3) :
    aer_coord3 p i = ![p.1, p.2.1, p.2.2] i := by
  fin_cases i <;> simp [aer_coord3, MeasurableEquiv.piFinSuccAbove] <;> rfl

theorem aer_norm_coord3 (p : ℝ × ℝ × ℝ) :
    ‖aer_coord3 p‖ = √(p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2)) := by
  rw [← Real.sqrt_sq (norm_nonneg (aer_coord3 p)), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [aer_coord3_apply, sq_abs, add_assoc]

/-- Planar polar coordinates for a radial integrand. -/
theorem aer_lintegral_plane_radial (H : ℝ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ q : ℝ × ℝ, H (q.1 ^ 2 + q.2 ^ 2) =
      ENNReal.ofReal (2 * π) * ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * H (ρ ^ 2) := by
  rw [← lintegral_comp_polarCoord_symm]
  have hsq : ∀ p : ℝ × ℝ, (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
    intro p; nlinarith [sin_sq_add_cos_sq p.2]
  simp only [polarCoord_symm_apply, hsq, smul_eq_mul, polarCoord_target]
  rw [Measure.volume_eq_prod, setLIntegral_prod]
  · simp only [setLIntegral_const, Real.volume_Ioo]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
    congr 2
    ring
  · exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hH.comp (measurable_fst.pow_const 2))).aemeasurable

/-- Spherical coordinates in `ℝ³` for an integrand depending on the first coordinate and the norm. -/
theorem aer_lintegral_spherical (G : ℝ → ℝ → ℝ≥0∞) (hG : Measurable (Function.uncurry G)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 3), G (y 0) ‖y‖ =
      ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo 0 π,
        ENNReal.ofReal (r ^ 2 * sin θ) * G (r * cos θ) r := by
  have hGc : ∀ {α : Type} [MeasurableSpace α] {a b : α → ℝ}, Measurable a → Measurable b →
      Measurable fun x => G (a x) (b x) := fun ha hb => hG.comp (ha.prodMk hb)
  rw [← aer_coord3_mp.lintegral_comp_emb aer_coord3.measurableEmbedding]
  simp only [aer_norm_coord3, aer_coord3_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero]
  rw [Measure.volume_eq_prod, lintegral_prod]
  swap
  · exact (hGc measurable_fst (by fun_prop)).aemeasurable
  have hin : ∀ z : ℝ, ∫⁻ q : ℝ × ℝ, G z √(z ^ 2 + (q.1 ^ 2 + q.2 ^ 2)) =
      ENNReal.ofReal (2 * π) * ∫⁻ ρ, ENNReal.ofReal ρ * G z √(z ^ 2 + ρ ^ 2) := by
    intro z
    rw [aer_lintegral_plane_radial (fun t => G z √(z ^ 2 + t)) (hGc measurable_const (by fun_prop))]
    congr 1
    refine setLIntegral_eq_of_support_subset ?_
    intro ρ hρ
    by_contra hneg
    apply hρ
    simp only [mem_Ioi, not_lt] at hneg
    simp [ENNReal.ofReal_of_nonpos hneg]
  simp only [hin]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  rw [lintegral_lintegral (f := fun z ρ => ENNReal.ofReal ρ * G z √(z ^ 2 + ρ ^ 2))]
  swap
  · exact ((ENNReal.measurable_ofReal.comp measurable_snd).mul
      (hGc measurable_fst (by fun_prop))).aemeasurable
  rw [← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    setLIntegral_prod]
  swap
  · refine (((ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
        (hGc (by fun_prop) (by fun_prop))))).aemeasurable
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  simp only [smul_eq_mul, polarCoord_symm_apply]
  rw [← Ioc_union_Ioo_eq_Ioo (by linarith [pi_pos] : -π ≤ 0) pi_pos,
    lintegral_union measurableSet_Ioo
      (Set.disjoint_left.2 fun x h1 h2 => by linarith [h1.2, h2.1])]
  have hzero : ∫⁻ θ in Ioc (-π) 0, ENNReal.ofReal r *
      (ENNReal.ofReal (r * sin θ) *
        G (r * cos θ) √((r * cos θ) ^ 2 + (r * sin θ) ^ 2)) = 0 := by
    rw [← lintegral_zero (μ := volume.restrict (Ioc (-π) 0))]
    refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
    have hs : sin θ ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le hθ.2 hθ.1.le
    simp [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr0.le hs)]
  rw [hzero, zero_add]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hsq : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by nlinarith [sin_sq_add_cos_sq θ]
  simp only [hsq, Real.sqrt_sq hr0.le]
  rw [← mul_assoc, ← ENNReal.ofReal_mul hr0.le]
  congr 2
  ring

/-- The discriminant `s² − 2sr cos θ + r²` is at least `(s − r)²`. -/
private theorem aer_disc_pos (s r θ : ℝ) (hs : 0 ≤ s) (hr : 0 < r) (hsr : s ≠ r) :
    0 < s ^ 2 - 2 * s * (r * cos θ) + r ^ 2 := by
  have h1 : 0 < (s - r) ^ 2 := by
    have : s - r ≠ 0 := sub_ne_zero.2 hsr
    positivity
  have h2 : 0 ≤ 2 * s * r * (1 - cos θ) := by
    have := cos_le_one θ
    have : 0 ≤ 1 - cos θ := by linarith
    positivity
  nlinarith

/-- **Angular average of the Coulomb kernel (interval form).** For `s ≥ 0`, `r > 0`, `s ≠ r`,
`∫₀^π sin θ / √(s² − 2sr cos θ + r²) dθ = 2 / max s r`. -/
theorem coulomb_angular_average (s r : ℝ) (hs : 0 ≤ s) (hr : 0 < r) (hsr : s ≠ r) :
    ∫ θ in (0 : ℝ)..π, sin θ / √(s ^ 2 - 2 * s * (r * cos θ) + r ^ 2) = 2 / max s r := by
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0
    have hmax : max 0 r = r := max_eq_right hr.le
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      sub_zero, zero_add, Real.sqrt_sq hr.le, hmax]
    rw [intervalIntegral.integral_div, integral_sin, cos_zero, cos_pi]
    ring
  · set D : ℝ → ℝ := fun θ => s ^ 2 - 2 * s * (r * cos θ) + r ^ 2 with hD
    have hDpos : ∀ θ, 0 < D θ := fun θ => aer_disc_pos s r θ hs hr hsr
    have hderiv : ∀ θ ∈ uIcc 0 π, HasDerivAt (fun t => √(D t) / (s * r))
        (sin θ / √(D θ)) θ := by
      intro θ _
      have hd : HasDerivAt D (2 * s * r * sin θ) θ := by
        have := ((hasDerivAt_cos θ).const_mul r).const_mul (2 * s)
        have h2 := (this.const_sub (s ^ 2)).add_const (r ^ 2)
        convert h2 using 1
        ring
      have hsq := (hd.sqrt (hDpos θ).ne').div_const (s * r)
      convert hsq using 1
      have : 0 < √(D θ) := Real.sqrt_pos.2 (hDpos θ)
      field_simp
    have hcont : Continuous fun θ => sin θ / √(D θ) :=
      continuous_sin.div (Real.continuous_sqrt.comp (by fun_prop))
        (fun θ => (Real.sqrt_pos.2 (hDpos θ)).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hDpi : D π = (s + r) ^ 2 := by simp only [hD, cos_pi]; ring
    have hD0 : D 0 = (s - r) ^ 2 := by simp only [hD, cos_zero]; ring
    simp only [hDpi, hD0, Real.sqrt_sq_eq_abs, abs_of_pos (by linarith : 0 < s + r)]
    rcases lt_or_gt_of_ne hsr with hlt | hgt
    · rw [abs_of_neg (by linarith : s - r < 0), max_eq_right hlt.le]
      field_simp
      ring
    · rw [abs_of_pos (by linarith : 0 < s - r), max_eq_left hgt.le]
      field_simp
      ring

/-- **Angular average of the Coulomb kernel (Lebesgue form).** -/
private theorem aer_angular_lintegral (s r : ℝ) (hs : 0 ≤ s) (hr : 0 < r) (hsr : s ≠ r) :
    ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ / √(s ^ 2 - 2 * s * (r * cos θ) + r ^ 2)) =
      ENNReal.ofReal (2 / max s r) := by
  have hDpos : ∀ θ, 0 < s ^ 2 - 2 * s * (r * cos θ) + r ^ 2 :=
    fun θ => aer_disc_pos s r θ hs hr hsr
  have hcont : Continuous fun θ => sin θ / √(s ^ 2 - 2 * s * (r * cos θ) + r ^ 2) :=
    continuous_sin.div (Real.continuous_sqrt.comp (by fun_prop))
      (fun θ => (Real.sqrt_pos.2 (hDpos θ)).ne')
  have hint : IntegrableOn (fun θ => sin θ / √(s ^ 2 - 2 * s * (r * cos θ) + r ^ 2))
      (Ioo 0 π) := (hcont.integrableOn_Icc (a := 0) (b := π)).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le pi_pos.le, coulomb_angular_average s r hs hr hsr]
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun θ hθ => ?_)
  exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le) (Real.sqrt_nonneg _)

private theorem aer_norm_axis : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp

/-- Rotation invariance: an integrand depending on `‖y‖` and `‖x − y‖` may move `x` onto the
first coordinate axis. -/
private theorem aer_lintegral_rotate (F : ℝ → ℝ → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin 3)) :
    ∫⁻ y, F ‖y‖ ‖x - y‖ =
      ∫⁻ y : EuclideanSpace ℝ (Fin 3), F ‖y‖ ‖‖x‖ • EuclideanSpace.single 0 1 - y‖ := by
  set w : EuclideanSpace ℝ (Fin 3) := ‖x‖ • EuclideanSpace.single 0 1 with hw
  have hnorm : ‖x‖ = ‖w‖ := by
    simp [hw, norm_smul]
  set R := (ℝ ∙ (x - w))ᗮ.reflection with hR
  have hRx : R x = w := Submodule.reflection_sub hnorm
  rw [← (R.measurePreserving).lintegral_comp_emb R.toHomeomorph.measurableEmbedding]
  refine lintegral_congr fun y => ?_
  have h1 : ‖R y‖ = ‖y‖ := R.norm_map y
  have h2 : ‖x - R y‖ = ‖w - y‖ := by
    rw [← R.norm_map (x - R y), map_sub, hRx, hR, Submodule.reflection_reflection]
  simp only [h1, h2]

private theorem aer_norm_axis_sub (s : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    ‖s • EuclideanSpace.single 0 1 - y‖ = √(s ^ 2 - 2 * s * y 0 + ‖y‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, inner_smul_left,
    EuclideanSpace.inner_single_left, norm_smul, aer_norm_axis]
  simp [sq_abs, mul_assoc]

/-- **Newton's shell theorem in `ℝ³` (Lebesgue form).** For a nonnegative measurable radial
profile `f` and any point `x`, `∫ f(|y|)/|x − y| dy = 4π ∫₀^∞ r² f(r) / max(|x|, r) dr`. -/
theorem newton_shell_theorem (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ r, 0 ≤ f r)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∫⁻ y, ENNReal.ofReal (f ‖y‖ / ‖x - y‖) =
      ENNReal.ofReal (4 * π) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * f r / max ‖x‖ r) := by
  set s := ‖x‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg x
  rw [aer_lintegral_rotate (fun a b => ENNReal.ofReal (f a / b)) x]
  simp only [aer_norm_axis_sub]
  rw [aer_lintegral_spherical (fun z ρ => ENNReal.ofReal (f ρ / √(s ^ 2 - 2 * s * z + ρ ^ 2)))
    (by fun_prop)]
  rw [show ENNReal.ofReal (4 * π) = ENNReal.ofReal (2 * π) * ENNReal.ofReal 2 by
    rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf, mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ s := by
    rw [ae_iff]
    simp
  refine (setLIntegral_congr_fun_ae measurableSet_Ioi ?_)
  filter_upwards [hne] with r hrs hr
  have hr0 : 0 < r := hr
  have hin : ∀ θ ∈ Ioo 0 π, ENNReal.ofReal (r ^ 2 * sin θ) *
      ENNReal.ofReal (f r / √(s ^ 2 - 2 * s * (r * cos θ) + r ^ 2)) =
      ENNReal.ofReal (r ^ 2 * f r) *
        ENNReal.ofReal (sin θ / √(s ^ 2 - 2 * s * (r * cos θ) + r ^ 2)) := by
    intro θ hθ
    have hsin : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by have := hf0 r; positivity)]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hin, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    aer_angular_lintegral s r hs0 hr0 hrs.symm, ← ENNReal.ofReal_mul (by have := hf0 r; positivity),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring


/-! ### The hydrogenic 1s density -/

private theorem aer_sq (ζ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (hζ : 0 < ζ) :
    hydrogenic1s ζ x ^ 2 = ζ ^ 3 / π * Real.exp (-(2 * ζ * ‖x‖)) := by
  unfold hydrogenic1s
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

private theorem aer_polar (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), f ‖x‖ = 4 * π * ∫ y in Ioi (0 : ℝ), y ^ 2 * f y := by
  rw [integral_fun_norm_addHaar volume f]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) =
      π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [hdim, hball]
  simp only [smul_eq_mul, nsmul_eq_mul]
  norm_num
  ring

private theorem aer_euler (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ y in Ioi (0 : ℝ), y ^ k * Real.exp (-(b * y)) = k.factorial / b ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hb
  have hcongr : ∫ y in Ioi (0 : ℝ), y ^ k * Real.exp (-(b * y)) =
      ∫ y in Ioi (0 : ℝ), y ^ ((k : ℝ) + 1 - 1) * Real.exp (-(b * y)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  rw [hcongr, h, Real.Gamma_nat_eq_factorial]
  rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [one_div, inv_pow]
  ring

private theorem aer_integrable (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => y ^ k * Real.exp (-(b * y))) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1)
    (by have := k.cast_nonneg (α := ℝ); linarith) one_pos hb).congr_fun
    (fun y _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]

/-- `∫₀^s y² e^{−ay} dy`. -/
private theorem aer_finite2 {a : ℝ} (ha : 0 < a) (s : ℝ) :
    ∫ y in (0 : ℝ)..s, y ^ 2 * Real.exp (-(a * y)) =
      2 / a ^ 3 - Real.exp (-(a * s)) * (s ^ 2 / a + 2 * s / a ^ 2 + 2 / a ^ 3) := by
  have hderiv : ∀ y ∈ uIcc 0 s, HasDerivAt
      (fun t => -(Real.exp (-(a * t)) * (t ^ 2 / a + 2 * t / a ^ 2 + 2 / a ^ 3)))
      (y ^ 2 * Real.exp (-(a * y))) y := by
    intro y _
    have he : HasDerivAt (fun t => Real.exp (-(a * t))) (Real.exp (-(a * y)) * (-a)) y := by
      have := ((hasDerivAt_id y).const_mul a).neg.exp
      simpa using this
    have hp : HasDerivAt (fun t : ℝ => t ^ 2 / a + 2 * t / a ^ 2 + 2 / a ^ 3)
        (2 * y / a + 2 / a ^ 2) y := by
      have h1 := ((hasDerivAt_pow 2 y).div_const a)
      have h2 := (((hasDerivAt_id y).const_mul 2).div_const (a ^ 2))
      have := (h1.add h2).add_const (2 / a ^ 3)
      convert this using 1
      simp
      ring
    convert (he.mul hp).neg using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun y : ℝ => y ^ 2 * Real.exp (-(a * y))).intervalIntegrable _ _)]
  simp
  ring

/-- `∫₀^s y e^{−ay} dy`. -/
private theorem aer_finite1 {a : ℝ} (ha : 0 < a) (s : ℝ) :
    ∫ y in (0 : ℝ)..s, y ^ 1 * Real.exp (-(a * y)) =
      1 / a ^ 2 - Real.exp (-(a * s)) * (s / a + 1 / a ^ 2) := by
  have hderiv : ∀ y ∈ uIcc 0 s, HasDerivAt
      (fun t => -(Real.exp (-(a * t)) * (t / a + 1 / a ^ 2)))
      (y ^ 1 * Real.exp (-(a * y))) y := by
    intro y _
    have he : HasDerivAt (fun t => Real.exp (-(a * t))) (Real.exp (-(a * y)) * (-a)) y := by
      have := ((hasDerivAt_id y).const_mul a).neg.exp
      simpa using this
    have hp : HasDerivAt (fun t : ℝ => t / a + 1 / a ^ 2) (1 / a) y := by
      have := ((hasDerivAt_id y).div_const a).add_const (1 / a ^ 2)
      simpa using this
    convert (he.mul hp).neg using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun y : ℝ => y ^ 1 * Real.exp (-(a * y))).intervalIntegrable _ _)]
  simp
  ring

/-- **Potential of the hydrogenic 1s density.** For `ζ > 0` and `x ≠ 0`,
`∫ ψ_ζ(y)² / |x − y| dy = 1/|x| − (ζ + 1/|x|) e^{−2ζ|x|}`. -/
theorem hydrogenic1s_potential (ζ : ℝ) (hζ : 0 < ζ) (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ≠ 0) :
    ∫ y, hydrogenic1s ζ y ^ 2 / ‖x - y‖ =
      1 / ‖x‖ - (ζ + 1 / ‖x‖) * Real.exp (-(2 * ζ * ‖x‖)) := by
  set s := ‖x‖ with hs
  have hs0 : 0 < s := norm_pos_iff.2 hx
  set c := ζ ^ 3 / π with hc
  have hc0 : 0 < c := by positivity
  set a := 2 * ζ with ha
  have ha0 : 0 < a := by positivity
  set f : ℝ → ℝ := fun r => c * Real.exp (-(a * r)) with hf
  have hf0 : ∀ r, 0 ≤ f r := fun r => by positivity
  have hfm : Measurable f := by fun_prop
  have hfun : (fun y => hydrogenic1s ζ y ^ 2 / ‖x - y‖) = fun y => f ‖y‖ / ‖x - y‖ := by
    funext y
    rw [aer_sq ζ y hζ]
  rw [hfun, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun y => div_nonneg (hf0 _) (norm_nonneg _))
    (Measurable.aestronglyMeasurable (by fun_prop)), newton_shell_theorem f hfm hf0 x]
  set h : ℝ → ℝ := fun r => r ^ 2 * f r / max s r with hh
  have hint1 : IntegrableOn (fun r : ℝ => c * (r ^ 1 * Real.exp (-(a * r)))) (Ioi 0) :=
    (aer_integrable 1 ha0).const_mul c
  have hhint : IntegrableOn h (Ioi 0) := by
    refine Integrable.mono' hint1 (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
    have hr0 : 0 < r := hr
    have hmax : r ≤ max s r := le_max_right s r
    have hmpos : 0 < max s r := lt_of_lt_of_le hr0 hmax
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hf0 r; positivity), hh]
    simp only [hf]
    rw [div_le_iff₀ hmpos]
    have hexp := (Real.exp_pos (-(a * r))).le
    have : 0 ≤ c * Real.exp (-(a * r)) * r := by positivity
    nlinarith
  rw [← ofReal_integral_eq_lintegral_ofReal hhint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r _ => by
      have := hf0 r; have := le_max_left s r; positivity))]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Ioi fun r _ => by
      have := hf0 r; have := le_max_left s r; positivity)]
  rw [← Ioc_union_Ioi_eq_Ioi hs0.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hhint.mono_set Ioc_subset_Ioi_self)
    (hhint.mono_set (Ioi_subset_Ioi hs0.le))]
  have hA : ∫ r in Ioc 0 s, h r = c / s * ∫ r in (0 : ℝ)..s, r ^ 2 * Real.exp (-(a * r)) := by
    rw [intervalIntegral.integral_of_le hs0.le, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    simp only [hh, hf, max_eq_left hr.2]
    field_simp
  have hB : ∫ r in Ioi s, h r = c * (1 / a ^ 2 - ∫ r in (0 : ℝ)..s, r ^ 1 * Real.exp (-(a * r))) := by
    have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi (le_refl s)) measurableSet_Ioi
      ((aer_integrable 1 ha0).mono_set Ioc_subset_Ioi_self)
      ((aer_integrable 1 ha0).mono_set (Ioi_subset_Ioi hs0.le))
    rw [Ioc_union_Ioi_eq_Ioi hs0.le, aer_euler 1 ha0] at hsplit
    rw [intervalIntegral.integral_of_le hs0.le]
    have hcongr : ∫ r in Ioi s, h r = c * ∫ r in Ioi s, r ^ 1 * Real.exp (-(a * r)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hsr : s < r := hr
      have hr0 : 0 < r := lt_trans hs0 hsr
      simp only [hh, hf, max_eq_right hsr.le]
      field_simp
    rw [hcongr]
    congr 1
    simp only [pow_one] at hsplit ⊢
    norm_num at hsplit
    rw [one_div]
    linarith
  rw [hA, hB, aer_finite2 ha0, aer_finite1 ha0, hc, ha]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **Electron repulsion of the helium 1s² trial state.** For `ζ > 0`,
`∫∫ ψ_ζ(x)² ψ_ζ(y)² / |x − y| dy dx = 5ζ/8` (iterated integral, Hartree units). -/
theorem helium_electron_repulsion (ζ : ℝ) (hζ : 0 < ζ) :
    ∫ x, ∫ y, hydrogenic1s ζ x ^ 2 * hydrogenic1s ζ y ^ 2 / ‖x - y‖ = 5 / 8 * ζ := by
  set c := ζ ^ 3 / π with hc
  set a := 2 * ζ with ha
  have ha0 : 0 < a := by positivity
  set g : ℝ → ℝ := fun r =>
    c * Real.exp (-(a * r)) * (1 / r - (ζ + 1 / r) * Real.exp (-(a * r))) with hg
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      ∫ y, hydrogenic1s ζ x ^ 2 * hydrogenic1s ζ y ^ 2 / ‖x - y‖ = g ‖x‖ := by
    have h0 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with x hx
    simp_rw [mul_div_assoc]
    rw [integral_const_mul, hydrogenic1s_potential ζ hζ x hx, aer_sq ζ x hζ]
  rw [integral_congr_ae hae, aer_polar g]
  have hcongr : ∫ y in Ioi (0 : ℝ), y ^ 2 * g y =
      ∫ y in Ioi (0 : ℝ), (c * (y ^ 1 * Real.exp (-(a * y))) -
        c * ζ * (y ^ 2 * Real.exp (-((2 * a) * y)))) - c * (y ^ 1 * Real.exp (-((2 * a) * y))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : y ≠ 0 := ne_of_gt hy
    have hexp : Real.exp (-(a * y)) * Real.exp (-(a * y)) = Real.exp (-((2 * a) * y)) := by
      rw [← Real.exp_add]; ring_nf
    simp only [hg]
    rw [← hexp]
    field_simp
    ring
  have h2a : 0 < 2 * a := by positivity
  rw [hcongr, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_const_mul, aer_euler 1 ha0, aer_euler 2 h2a, aer_euler 1 h2a]
  · rw [hc, ha]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    norm_num [Nat.factorial]
    field_simp
    ring
  · exact (aer_integrable 1 ha0).const_mul c
  · exact (aer_integrable 2 h2a).const_mul (c * ζ)
  · exact ((aer_integrable 1 ha0).const_mul c).sub ((aer_integrable 2 h2a).const_mul (c * ζ))
  · exact (aer_integrable 1 h2a).const_mul c

/-- **The AM-56 trial energy, derived.** For `ζ > 0` the kinetic energy `2 · ½∫|∇ψ_ζ|²`, the
nuclear attraction `2 ∫ ψ_ζ² (−Z/|x|)` and the electron repulsion
`∫∫ ψ_ζ(x)² ψ_ζ(y)² / |x − y|` of the product state add up to the model energy
`heliumTrialEnergy Z ζ = ζ² − 2Zζ + (5/8)ζ`. -/
theorem helium_trial_energy_derived (Z ζ : ℝ) (hζ : 0 < ζ) :
    2 * (1 / 2 * ∫ x, ‖fderiv ℝ (hydrogenic1s ζ) x‖ ^ 2) +
        2 * (∫ x, hydrogenic1s ζ x ^ 2 * (-Z / ‖x‖)) +
        (∫ x, ∫ y, hydrogenic1s ζ x ^ 2 * hydrogenic1s ζ y ^ 2 / ‖x - y‖) =
      heliumTrialEnergy Z ζ := by
  rw [helium_electron_repulsion ζ hζ, helium_trial_energy_one_electron Z ζ hζ]

end Coelestis.AMOPhysics
