import Coelestis.Elasticity.HertzBoussinesqRimContinuity
import Coelestis.Elasticity.HertzOuterGap
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# EA-22 · Exterior Boussinesq potential and Hertz nonpenetration

For a prescribed semi-ellipsoidal Hertz pressure, evaluate its surface potential at
`(r, 0)` for `r > a > 0`. In polar coordinates directed toward the disk from the field point,
the radial Jacobian cancels the inverse-distance kernel. The contributing rays are
`|θ| ≤ arcsin(a/r)`. The integral along such a ray is the area of a semicircle of squared
radius `a² − r² sin² θ`, times `p₀/a`. Integrating over angles gives the exterior displacement
formula and the strict gap for the Hertz pressure amplitude and approach.

The parabolic geometry, prescribed pressure and half-space surface Green law are inputs.
Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set ContinuumMechanics.Contact ContinuumMechanics.Torsion

namespace Coelestis.Elasticity

private noncomputable def exteriorRay (a r s θ : ℝ) : ℝ :=
  √(a ^ 2 - (s * cos θ - r) ^ 2 - (s * sin θ) ^ 2)

private lemma exteriorRay_complete_square (a r s θ : ℝ) :
    exteriorRay a r s θ = √(a ^ 2 - (r * sin θ) ^ 2 - (s - r * cos θ) ^ 2) := by
  unfold exteriorRay
  congr 1
  linear_combination (r ^ 2 - s ^ 2) * cos_sq_add_sin_sq θ

private lemma exteriorRay_far (a r s θ : ℝ) (ha : 0 < a) (hr : 0 ≤ r)
    (hs : a + r < s) : exteriorRay a r s θ = 0 := by
  unfold exteriorRay
  apply sqrt_eq_zero'.mpr
  have hDist : (s * cos θ - r) ^ 2 + (s * sin θ) ^ 2 =
      (s - r) ^ 2 + 2 * s * r * (1 - cos θ) := by
    linear_combination s ^ 2 * cos_sq_add_sin_sq θ
  have hFar := mul_pos (show 0 < s - r - a by linarith) (show 0 < s - r + a by linarith)
  nlinarith only [hDist, hFar,
    mul_nonneg (mul_nonneg (show 0 ≤ s by linarith) hr) (sub_nonneg.mpr (cos_le_one θ))]

private lemma exterior_ray_box (p₀ : ℝ) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    hertzRadialPotential p₀ a r = p₀ / a *
      ∫ z in Ioc (0 : ℝ) (a + r) ×ˢ Ioo (-π) π, exteriorRay a r z.1 z.2 := by
  let kernel (q : ℝ × ℝ) := hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2)
  let field : ℝ × ℝ := (r, 0)
  have hOff : ∀ q, q ∉ disk a → kernel q = 0 := by
    intro q hq
    have hq' : ¬ (q.1 ^ 2 + q.2 ^ 2 ≤ a ^ 2) := hq
    have hNeg : 1 - (q.1 ^ 2 + q.2 ^ 2) / a ^ 2 ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]
      linarith
    simp [kernel, hertzPressure, sqrt_eq_zero'.mpr hNeg]
  have hPolar (z : ℝ × ℝ) (hz : z ∈ polarCoord.target) :
      z.1 • kernel (field - polarCoord.symm z) = p₀ / a * exteriorRay a r z.1 z.2 := by
    obtain ⟨s, θ⟩ := z
    have hs : 0 < s := hz.1
    have hPoint : field - polarCoord.symm (s, θ) = (r - s * cos θ, -(s * sin θ)) := by
      simp [field, polarCoord_symm_apply]
    rw [hPoint]
    change s * (p₀ * √(1 - ((r - s * cos θ) ^ 2 + (-(s * sin θ)) ^ 2) / a ^ 2) /
      √((r - s * cos θ - r) ^ 2 + (-(s * sin θ)) ^ 2)) = _
    have hDen : √((r - s * cos θ - r) ^ 2 + (-(s * sin θ)) ^ 2) = s := by
      rw [show (r - s * cos θ - r) ^ 2 + (-(s * sin θ)) ^ 2 = s ^ 2 by
        linear_combination s ^ 2 * cos_sq_add_sin_sq θ, sqrt_sq hs.le]
    have hNum : 1 - ((r - s * cos θ) ^ 2 + (-(s * sin θ)) ^ 2) / a ^ 2 =
        (a ^ 2 - (s * cos θ - r) ^ 2 - (s * sin θ) ^ 2) / a ^ 2 := by
      field_simp [ha.ne'] <;> ring
    rw [hDen, hNum, sqrt_div' _ (sq_nonneg a), sqrt_sq ha.le, exteriorRay]
    field_simp [ha.ne', hs.ne'] <;> ring
  have hCut : ∫ z in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, exteriorRay a r z.1 z.2 =
      ∫ z in Ioc (0 : ℝ) (a + r) ×ˢ Ioo (-π) π, exteriorRay a r z.1 z.2 := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo) (prod_mono Ioc_subset_Ioi_self subset_rfl) ?_
    rintro ⟨s, θ⟩ ⟨⟨hs, hθ⟩, hNot⟩
    exact exteriorRay_far a r s θ ha hr (lt_of_not_ge fun h => hNot ⟨⟨hs, h⟩, hθ⟩)
  calc hertzRadialPotential p₀ a r
      = ∫ q, kernel q := setIntegral_eq_integral_of_forall_compl_eq_zero hOff
    _ = ∫ y, kernel (field - y) :=
      (integral_sub_left_eq_self kernel volume field).symm
    _ = ∫ z in polarCoord.target, z.1 • kernel (field - polarCoord.symm z) :=
      (integral_comp_polarCoord_symm fun y => kernel (field - y)).symm
    _ = ∫ z in polarCoord.target, p₀ / a * exteriorRay a r z.1 z.2 :=
      setIntegral_congr_fun polarCoord.open_target.measurableSet hPolar
    _ = _ := by rw [integral_const_mul]; exact congrArg (p₀ / a * ·) hCut

/-- Integral of the upper semicircle of positive radius. -/
theorem hertz_full_semicircle (c : ℝ) (hc : 0 < c) :
    ∫ x in (-c)..c, √(c ^ 2 - x ^ 2) = π / 2 * c ^ 2 := by
  have hSub := intervalIntegral.integral_comp_mul_left
    (f := fun x : ℝ => √(c ^ 2 - x ^ 2)) (a := -1) (b := 1) hc.ne'
  have hIntegrand (x : ℝ) : √(c ^ 2 - (c * x) ^ 2) = c * √(1 - x ^ 2) := by
    rw [show c ^ 2 - (c * x) ^ 2 = c ^ 2 * (1 - x ^ 2) by ring,
      sqrt_mul (sq_nonneg c), sqrt_sq hc.le]
  simp only [hIntegrand, mul_neg, mul_one, smul_eq_mul] at hSub
  rw [intervalIntegral.integral_const_mul,
    integral_sqrt_one_sub_sq_from (-1) le_rfl (by norm_num), arcsin_neg_one] at hSub
  norm_num at hSub
  apply (mul_left_cancel₀ (inv_ne_zero hc.ne'))
  calc
    c⁻¹ * (∫ x in (-c)..c, √(c ^ 2 - x ^ 2)) = c * ((π / 2 - -(π / 2)) / 2) := by
      convert hSub.symm using 1 <;> ring
    _ = c⁻¹ * (π / 2 * c ^ 2) := by field_simp [hc.ne'] <;> ring

private lemma exterior_ray_chord {a r θ : ℝ} (ha : 0 < a) (har : a < r)
    (hCos : 0 < cos θ) (hDisc : 0 < a ^ 2 - (r * sin θ) ^ 2) :
    ∫ s in Ioc (0 : ℝ) (a + r), exteriorRay a r s θ =
      π / 2 * (a ^ 2 - (r * sin θ) ^ 2) := by
  let c := √(a ^ 2 - (r * sin θ) ^ 2)
  let b := r * cos θ
  have hr := ha.trans har
  have hc : 0 < c := sqrt_pos.mpr hDisc
  have hcSq : c ^ 2 = a ^ 2 - (r * sin θ) ^ 2 := sq_sqrt hDisc.le
  have hb : 0 < b := mul_pos hr hCos
  have hca : c ≤ a := by
    rw [← sq_le_sq₀ hc.le ha.le, hcSq]
    linarith [sq_nonneg (r * sin θ)]
  have hcb : c ≤ b := by
    rw [← sq_le_sq₀ hc.le hb.le, hcSq]
    have h := congrArg (fun x : ℝ => r ^ 2 * x) (sin_sq_add_cos_sq θ)
    have hRR := mul_pos (sub_pos.mpr har) (show 0 < r + a by positivity)
    dsimp [b]
    nlinarith only [h, hRR]
  have hbr : b ≤ r := (mul_le_of_le_one_right hr.le (cos_le_one θ))
  have hEnds : b - c ≤ b + c := by linarith
  have hSupport : Ioc (b - c) (b + c) ⊆ Ioc (0 : ℝ) (a + r) :=
    Ioc_subset_Ioc (sub_nonneg.mpr hcb) (by linarith)
  have hCut : ∫ s in Ioc (0 : ℝ) (a + r), exteriorRay a r s θ =
      ∫ s in Ioc (b - c) (b + c), exteriorRay a r s θ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hSupport ?_
    intro s hs
    rw [exteriorRay_complete_square, ← hcSq]
    apply sqrt_eq_zero'.mpr
    have hFar : c ≤ |s - b| := by
      by_contra! h
      have hNear := abs_lt.mp h
      exact hs.2 ⟨by linarith [hNear.1], by linarith [hNear.2]⟩
    have hSquare := (sq_le_sq₀ hc.le (abs_nonneg _)).2 hFar
    rwa [sq_abs, ← sub_nonpos] at hSquare
  rw [hCut, ← intervalIntegral.integral_of_le hEnds]
  have hShift := intervalIntegral.integral_comp_add_right
    (fun s : ℝ => √(c ^ 2 - s ^ 2)) (-b) (a := b - c) (b := b + c)
  rw [show b - c + -b = -c by ring, show b + c + -b = c by ring] at hShift
  calc
    (∫ s in (b - c)..(b + c), exteriorRay a r s θ) =
        ∫ s in (b - c)..(b + c), √(c ^ 2 - (s + -b) ^ 2) := by
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [exteriorRay_complete_square, hcSq]
      simp [sub_eq_add_neg, b]
    _ = π / 2 * (a ^ 2 - (r * sin θ) ^ 2) := by
      rw [hShift, hertz_full_semicircle c hc, hcSq]

private lemma exterior_angular_integral {a r : ℝ} (ha : 0 < a) (har : a < r) :
    (∫ z in Ioc (0 : ℝ) (a + r) ×ˢ Ioo (-π) π, exteriorRay a r z.1 z.2) =
      π / 2 * ((2 * a ^ 2 - r ^ 2) * arcsin (a / r) + a * √(r ^ 2 - a ^ 2)) := by
  let α := arcsin (a / r)
  let rayMass (θ : ℝ) := ∫ s in Ioc (0 : ℝ) (a + r), exteriorRay a r s θ
  have hr := ha.trans har
  have hRatio0 : 0 < a / r := div_pos ha hr
  have hRatio1 : a / r < 1 := (div_lt_one hr).2 har
  have hα0 : 0 < α := arcsin_pos.2 hRatio0
  have hα1 : α < π / 2 := arcsin_lt_pi_div_two.2 hRatio1
  have hSin : sin α = a / r := sin_arcsin (by linarith) hRatio1.le
  have hSinNeg : sin (-α) = -(a / r) := by rw [sin_neg, hSin]
  have hHalf : -α ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith, by linarith [pi_pos]⟩
  have hHalf' : α ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [pi_pos], hα1.le⟩
  have hDisc (θ : ℝ) (hθ : θ ∈ Icc (-(π / 2)) (π / 2)) :
      0 < a ^ 2 - (r * sin θ) ^ 2 ↔ θ ∈ Ioo (-α) α := by
    have hAbs : 0 < a ^ 2 - (r * sin θ) ^ 2 ↔ |r * sin θ| < a := by
      rw [sub_pos, ← sq_abs (r * sin θ), sq_lt_sq₀ (abs_nonneg _) ha.le]
    rw [hAbs, abs_mul, abs_of_pos hr, mul_comm r, ← lt_div_iff₀ hr, abs_lt]
    simpa only [hSin, hSinNeg, mem_Ioo] using
      and_congr (strictMonoOn_sin.lt_iff_lt hHalf hθ)
        (strictMonoOn_sin.lt_iff_lt hθ hHalf')
  have hBox : (∫ z in Ioc (0 : ℝ) (a + r) ×ˢ Ioo (-π) π, exteriorRay a r z.1 z.2) =
      ∫ θ in Ioo (-π) π, rayMass θ := by
    have hCont : Continuous fun z : ℝ × ℝ => exteriorRay a r z.2 z.1 := by
      unfold exteriorRay
      fun_prop
    have hInt : IntegrableOn (fun z : ℝ × ℝ => exteriorRay a r z.2 z.1)
        (Ioo (-π) π ×ˢ Ioc (0 : ℝ) (a + r)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hCont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioc_subset_Icc_self)
    have hSwap := setIntegral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (Ioc (0 : ℝ) (a + r)) (Ioo (-π) π) (fun z => exteriorRay a r z.1 z.2)
    rw [← Measure.volume_eq_prod] at hSwap
    rw [← hSwap, Measure.volume_eq_prod]
    change (∫ z : ℝ × ℝ in Ioo (-π) π ×ˢ Ioc 0 (a + r),
      exteriorRay a r z.2 z.1 ∂(volume.prod volume)) = _
    exact setIntegral_prod _ hInt
  have hCut : ∫ θ in Ioo (-π) π, rayMass θ = ∫ θ in Ioo (-α) α, rayMass θ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo (by linarith [pi_pos]) (by linarith [pi_pos])) ?_
    intro θ hθ
    have hBounds : θ ∈ Ioo (-π) π := hθ.1
    have hOutside : θ ∉ Ioo (-α) α := hθ.2
    have hRay (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (a + r)) : exteriorRay a r s θ = 0 := by
      by_cases hθHalf : θ ∈ Icc (-(π / 2)) (π / 2)
      · have hNonpos := le_of_not_gt (fun h => hOutside ((hDisc θ hθHalf).1 h))
        rw [exteriorRay_complete_square]
        exact sqrt_eq_zero'.2 (sub_nonpos_of_le (hNonpos.trans (sq_nonneg _)))
      · have hCos : cos θ ≤ 0 := by
          simp only [mem_Icc, not_and_or, not_le] at hθHalf
          rcases hθHalf with hθLeft | hθRight
          · rw [← cos_neg]
            exact cos_nonpos_of_pi_div_two_le_of_le (by linarith)
              (by linarith [hBounds.1, pi_pos])
          · exact cos_nonpos_of_pi_div_two_le_of_le hθRight.le (by linarith [hBounds.2, pi_pos])
        have hs0 : 0 < s := hs.1
        have hDist : a ^ 2 - (s * cos θ - r) ^ 2 - (s * sin θ) ^ 2 =
            a ^ 2 - r ^ 2 - s ^ 2 + 2 * s * r * cos θ := by
          linear_combination -s ^ 2 * cos_sq_add_sin_sq θ
        have haSq : a ^ 2 ≤ r ^ 2 := (sq_le_sq₀ ha.le hr.le).2 har.le
        unfold exteriorRay
        rw [hDist]
        exact sqrt_eq_zero'.2 (by
          nlinarith only [haSq, sq_nonneg s, mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg hs0.le hr.le) hCos])
    unfold rayMass
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) hRay, integral_zero]
  have hRays (θ : ℝ) (hθ : θ ∈ Ioo (-α) α) :
      rayMass θ = π / 2 * (a ^ 2 - (r * sin θ) ^ 2) := by
    have hθHalf : θ ∈ Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    exact exterior_ray_chord ha har (cos_pos_of_mem_Ioo hθHalf)
      ((hDisc θ (Ioo_subset_Icc_self hθHalf)).2 hθ)
  have hCosα : cos α = √(r ^ 2 - a ^ 2) / r := by
    rw [show cos α = √(1 - (a / r) ^ 2) from cos_arcsin _,
      show 1 - (a / r) ^ 2 = (r ^ 2 - a ^ 2) / r ^ 2 by field_simp [hr.ne'] <;> ring,
      sqrt_div' _ (sq_nonneg r), sqrt_sq hr.le]
  have hOrder : -α ≤ α := by linarith
  have hConstant : Continuous fun _ : ℝ => a ^ 2 := continuous_const
  have hSinSquare : Continuous fun θ : ℝ => r ^ 2 * sin θ ^ 2 := by fun_prop
  rw [hBox, hCut, setIntegral_congr_fun measurableSet_Ioo hRays,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hOrder,
    intervalIntegral.integral_const_mul]
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_sub (hConstant.intervalIntegrable _ _)
    (hSinSquare.intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_sin_sq, sin_neg, cos_neg, hSin, hCosα,
    smul_eq_mul]
  field_simp [hr.ne'] <;> ring

/-- The exterior potential of the prescribed pressure, with arbitrary amplitude. -/
theorem hertz_radialPotential_eq_exterior (p₀ : ℝ) {a r : ℝ} (ha : 0 < a) (har : a < r) :
    hertzRadialPotential p₀ a r = π * p₀ / (2 * a) *
      ((2 * a ^ 2 - r ^ 2) * arcsin (a / r) + a * √(r ^ 2 - a ^ 2)) := by
  rw [exterior_ray_box p₀ ha (ha.trans har).le, exterior_angular_integral ha har]
  ring

/-- The Boussinesq displacement of the Hertz pressure gives a strictly positive exterior gap. -/
theorem hertz_boussinesq_no_contact_outside {R E a r : ℝ} (hR : 0 < R) (hE : 0 < E)
    (ha : 0 < a) (har : a < r) :
    a ^ 2 / R - r ^ 2 / (2 * R) <
      E⁻¹ / π * hertzRadialPotential (2 * a * E / (π * R)) a r := by
  have hEq (p₀ : ℝ) :
      E⁻¹ / π * hertzRadialPotential p₀ a r = hertzOuterDisplacement p₀ E a r := by
    rw [hertz_radialPotential_eq_exterior p₀ ha har, hertzOuterDisplacement]
    field_simp [Real.pi_ne_zero, ha.ne', hE.ne'] <;> ring
  rw [hEq]
  exact hertz_no_contact_outside hR hE ha har

end Coelestis.Elasticity
