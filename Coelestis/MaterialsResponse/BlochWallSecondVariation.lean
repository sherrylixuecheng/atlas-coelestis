import Coelestis.MaterialsResponse.BlochWallMinimizerUniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# MR-22 · Dirichlet second variation and translation mode of a Bloch wall

For the actual translated Bloch profile, take a C¹ finite-interval
perturbation vanishing at both endpoints. The exchange–anisotropy energy
is stationary and its second derivative is twice the integral of the
squared linearized wall equation. It is positive for nonzero Dirichlet
perturbations. On the whole line the pointwise kernel of this
first-order operator consists exactly of scalar multiples of the wall
speed, giving the infinitesimal translation.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.MaterialsResponse

private lemma interval_parameter_derivative (F D : ℝ → ℝ → ℝ) {a b t : ℝ} (hab : a ≤ b)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hD : Continuous (fun p : ℝ × ℝ => D p.1 p.2))
    (hd : ∀ t x, HasDerivAt (fun u => F u x) (D t x) t) :
    HasDerivAt (fun u => ∫ x in a..b, F u x) (∫ x in a..b, D t x) t := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hD.continuousOn (s := Icc (t - 1) (t + 1) ×ˢ Icc a b))
  have hSliceF (u : ℝ) : Continuous (F u) := hF.comp (continuous_const.prodMk continuous_id)
  have hSliceD (u : ℝ) : Continuous (D u) := hD.comp (continuous_const.prodMk continuous_id)
  simp only [intervalIntegral.integral_of_le hab]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := volume.restrict (Ioc a b)) (bound := fun _ => B)
    (Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1))
    (Eventually.of_forall fun u => (hSliceF u).aestronglyMeasurable)
    (((hSliceF t).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (hSliceD t).aestronglyMeasurable ?_ ?_ (ae_of_all _ fun x u _ => hd u x)).2
  · rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun x hx u hu => hB (u, x)
      ⟨Ioo_subset_Icc_self hu, Ioc_subset_Icc_self hx⟩
  · exact ((continuous_const (y := B)).integrableOn_Icc).mono_set Ioc_subset_Icc_self

private lemma wall_speed (θ : ℝ → ℝ) (α κ c : ℝ) (hα : 0 < α) (hκ : 0 < κ)
    (hθ : θ = fun x => 2 * Real.arctan (Real.exp (κ / α * (x - c)))) :
    (∀ x, HasDerivAt θ (κ / α * Real.sin (θ x)) x) ∧
    (∀ x, 0 < κ / α * Real.sin (θ x)) := by
  constructor
  · intro x
    have h := (blochWall_minimizer α κ hα hκ).2.2.1 (x - c)
    have hshift : HasDerivAt (fun t : ℝ => t - c) 1 x := (hasDerivAt_id x).sub_const c
    rw [hθ]
    simpa only [Function.comp_def, mul_one] using h.comp x hshift
  · intro x
    rw [hθ]
    apply mul_pos (div_pos hκ hα)
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos (by norm_num) (Real.arctan_pos.mpr (Real.exp_pos _))
    · linarith [Real.arctan_lt_pi_div_two (Real.exp (κ / α * (x - c)))]

private lemma wall_speed_deriv (θ : ℝ → ℝ) (α κ : ℝ)
    (hθ : ∀ x, HasDerivAt θ (κ / α * Real.sin (θ x)) x) (x : ℝ) :
    HasDerivAt (fun y => κ / α * Real.sin (θ y))
      (κ / α * Real.cos (θ x) * (κ / α * Real.sin (θ x))) x := by
  exact ((hθ x).sin.const_mul (κ / α)).congr_deriv (by ring)

private lemma linearized_wall_ratio_deriv (θ η w : ℝ → ℝ) (α κ : ℝ) (hα : 0 < α)
    (hθ : ∀ x, HasDerivAt θ (κ / α * Real.sin (θ x)) x)
    (hpos : ∀ x, 0 < κ / α * Real.sin (θ x))
    (hη : ∀ x, HasDerivAt η (w x) x) (x : ℝ)
    (heq : α * w x = κ * Real.cos (θ x) * η x) :
    HasDerivAt (fun y => η y / (κ / α * Real.sin (θ y))) 0 x := by
  have hw' : w x = κ * Real.cos (θ x) * η x / α :=
    (eq_div_iff hα.ne').2 (by rw [mul_comm (w x) α]; exact heq)
  have hw : w x = (κ / α * Real.cos (θ x)) * η x := by
    rw [hw']
    ring
  exact ((hη x).div (wall_speed_deriv θ α κ hθ x) (hpos x).ne').congr_deriv (by
    rw [hw]
    ring)

private lemma wall_interval_defect (f v : ℝ → ℝ) (α κ a b : ℝ)
    (hf : ∀ x, HasDerivAt f (v x) x) (hv : Continuous v) :
    (∫ x in a..b, α ^ 2 * v x ^ 2 + κ ^ 2 * Real.sin (f x) ^ 2) =
      (∫ x in a..b, (α * v x - κ * Real.sin (f x)) ^ 2) +
        2 * α * κ * (Real.cos (f a) - Real.cos (f b)) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hs : Continuous (fun x => Real.sin (f x)) := Real.continuous_sin.comp hfc
  have hi : IntervalIntegrable (fun x => Real.sin (f x) * v x) volume a b :=
    (hs.mul hv).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => -Real.cos (f x)) (f' := fun x => Real.sin (f x) * v x)
    (fun x _ => by simpa only [neg_mul, neg_neg] using ((hf x).cos.fun_neg)) hi
  have hsq : Continuous (fun x => (α * v x - κ * Real.sin (f x)) ^ 2) :=
    ((hv.const_mul _).sub (hs.const_mul _)).pow 2
  calc
    _ = ∫ x in a..b, (α * v x - κ * Real.sin (f x)) ^ 2 +
        (2 * α * κ) * (Real.sin (f x) * v x) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hsq.intervalIntegrable _ _) (hi.const_mul _),
        intervalIntegral.integral_const_mul, hFTC]
      ring

private lemma wall_dirichlet_defect_pos (θ η w : ℝ → ℝ) (α κ a b : ℝ) (hα : 0 < α)
    (hab : a < b) (hθ : ∀ x, HasDerivAt θ (κ / α * Real.sin (θ x)) x)
    (hpos : ∀ x, 0 < κ / α * Real.sin (θ x))
    (hη : ∀ x, HasDerivAt η (w x) x) (hw : Continuous w) (ha : η a = 0)
    (hnz : ∃ x ∈ Icc a b, η x ≠ 0) :
    0 < ∫ x in a..b, (α * w x - κ * Real.cos (θ x) * η x) ^ 2 := by
  let L (x : ℝ) := α * w x - κ * Real.cos (θ x) * η x
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hθ x).continuousAt
  have hηc : Continuous η := continuous_iff_continuousAt.mpr fun x => (hη x).continuousAt
  have hLc : Continuous L := (hw.const_mul _).sub
    (((Real.continuous_cos.comp hθc).const_mul _).mul hηc)
  have hq : Continuous (fun x => L x ^ 2) := hLc.pow 2
  have hnotZero : ∃ x ∈ Ioo a b, L x ≠ 0 := by
    by_contra! hzero
    have hClosed : IsClosed {x | L x = 0} := isClosed_eq hLc continuous_const
    have hZeroClosed : Icc a b ⊆ {x | L x = 0} := by
      rw [← closure_Ioo hab.ne]
      exact closure_minimal hzero hClosed
    let g (x : ℝ) := η x / (κ / α * Real.sin (θ x))
    have hgc : Continuous g := hηc.div (continuous_const.mul (Real.continuous_sin.comp hθc))
      (fun x => (hpos x).ne')
    have hconstant := constant_of_has_deriv_right_zero hgc.continuousOn
      (fun x (hx : x ∈ Ico a b) =>
        (linearized_wall_ratio_deriv θ η w α κ hα hθ hpos hη x
          (sub_eq_zero.mp (hZeroClosed (Ico_subset_Icc_self hx)))).hasDerivWithinAt)
    obtain ⟨x, hx, hnx⟩ := hnz
    have h : g x = 0 := (hconstant x hx).trans (by simp [g, ha])
    exact hnx ((div_eq_zero_iff.mp h).resolve_right (hpos x).ne')
  obtain ⟨x, hx, hnx⟩ := hnotZero
  have hopen : IsOpen {y | 0 < L y ^ 2} := isOpen_lt continuous_const hq
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x (sq_pos_of_ne_zero hnx)
  let r := min (δ / 2) (min ((x - a) / 2) ((b - x) / 2))
  have hr : 0 < r := by
    have hx' : a < x ∧ x < b := hx
    dsimp [r]
    exact lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hrδ : r ≤ δ / 2 := min_le_left _ _
  have hra : r ≤ (x - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrb : r ≤ (b - x) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : 0 < ∫ y in (x - r)..(x + r), L y ^ 2 := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hq.intervalIntegrable _ _) ?_ (by linarith)
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact hsmall.trans_le (intervalIntegral.integral_mono_interval (by linarith [hx.1])
    (by linarith) (by linarith [hx.2]) (ae_of_all _ fun _ => sq_nonneg _)
    (hq.intervalIntegrable _ _))


private noncomputable def wallDefectIntegral
    (θ η v w : ℝ → ℝ) (α κ a b t : ℝ) : ℝ :=
  ∫ x in a..b, (α * (v x + t * w x) - κ * Real.sin (θ x + t * η x)) ^ 2

private lemma wallDefectIntegral_second (θ η v w : ℝ → ℝ) (α κ a b : ℝ)
    (hab : a ≤ b) (hθc : Continuous θ) (hηc : Continuous η) (hv : Continuous v)
    (hw : Continuous w) (hBase : ∀ x, α * v x = κ * Real.sin (θ x)) :
    HasDerivAt (wallDefectIntegral θ η v w α κ a b) 0 0 ∧
      HasDerivAt (deriv (wallDefectIntegral θ η v w α κ a b))
        (2 * ∫ x in a..b, (α * w x - κ * Real.cos (θ x) * η x) ^ 2) 0 := by
  let phase (t x : ℝ) := θ x + t * η x
  let G (t x : ℝ) := α * (v x + t * w x) - κ * Real.sin (phase t x)
  let H (t x : ℝ) := α * w x - κ * Real.cos (phase t x) * η x
  let J (t x : ℝ) := κ * Real.sin (phase t x) * η x ^ 2
  let F (t x : ℝ) := (G t x) ^ 2
  let D (t x : ℝ) := 2 * G t x * H t x
  let D₂ (t x : ℝ) := 2 * (H t x) ^ 2 + 2 * G t x * J t x
  have hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
    dsimp only [F, G, phase]
    fun_prop
  have hD : Continuous (fun p : ℝ × ℝ => D p.1 p.2) := by
    dsimp only [D, G, H, phase]
    fun_prop
  have hD₂ : Continuous (fun p : ℝ × ℝ => D₂ p.1 p.2) := by
    dsimp only [D₂, G, H, J, phase]
    fun_prop
  have hphase (t x : ℝ) : HasDerivAt (fun u => phase u x) (η x) t :=
    (hasDerivAt_mul_const (η x) (x := t)).const_add (θ x)
  have hG (t x : ℝ) : HasDerivAt (fun u => G u x) (H t x) t := by
    have hlin : HasDerivAt (fun u : ℝ => v x + u * w x) (w x) t :=
      (hasDerivAt_mul_const (w x) (x := t)).const_add (v x)
    refine ((hlin.const_mul α).sub ((hphase t x).sin.const_mul κ)).congr_deriv ?_
    dsimp only [H]
    ring
  have hH (t x : ℝ) : HasDerivAt (fun u => H u x) (J t x) t := by
    refine ((hasDerivAt_const t (α * w x)).sub
      (((hphase t x).cos.const_mul κ).mul_const (η x))).congr_deriv ?_
    dsimp only [J]
    ring
  have hFD (t x : ℝ) : HasDerivAt (fun u => F u x) (D t x) t := by
    change HasDerivAt (fun u => G u x ^ 2) (2 * G t x * H t x) t
    simp only [pow_two]
    exact ((hG t x).mul (hG t x)).congr_deriv (by ring)
  have hDD (t x : ℝ) : HasDerivAt (fun u => D u x) (D₂ t x) t := by
    refine (((hG t x).const_mul 2).mul (hH t x)).congr_deriv ?_
    dsimp only [D₂]
    ring
  have hG0 (x : ℝ) : G 0 x = 0 := by
    simpa only [G, phase, zero_mul, add_zero] using sub_eq_zero.mpr (hBase x)
  have hD0 : (∫ x in a..b, D 0 x) = 0 := by
    have hd₀ : D 0 = fun _ => 0 := funext fun x => by simp [D, hG0]
    simp [hd₀]
  have hD₂0 : (∫ x in a..b, D₂ 0 x) =
      2 * ∫ x in a..b, (α * w x - κ * Real.cos (θ x) * η x) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [D₂, hG0, H, phase]

  have hfirst (t : ℝ) : HasDerivAt (wallDefectIntegral θ η v w α κ a b)
      (∫ x in a..b, D t x) t := by
    change HasDerivAt (fun u => ∫ x in a..b, F u x) _ t
    exact interval_parameter_derivative F D hab hF hD hFD
  have hefirst : deriv (wallDefectIntegral θ η v w α κ a b) = fun t => ∫ x in a..b, D t x :=
    funext fun t => (hfirst t).deriv
  constructor
  · simpa only [hD0] using hfirst 0
  · rw [hefirst, ← hD₂0]
    exact interval_parameter_derivative D D₂ hab hD hD₂ hDD

private lemma wallEnergy_perturbation_eq (θ η v w : ℝ → ℝ) (α κ a b : ℝ)
    (hθ : ∀ x, HasDerivAt θ (v x) x) (hη : ∀ x, HasDerivAt η (w x) x)
    (hv : Continuous v) (hw : Continuous w) (ha : η a = 0) (hb : η b = 0) :
    (fun t : ℝ => ∫ x in a..b,
      α ^ 2 * (deriv θ x + t * w x) ^ 2 + κ ^ 2 * Real.sin (θ x + t * η x) ^ 2) =
    fun t => wallDefectIntegral θ η v w α κ a b t +
      2 * α * κ * (Real.cos (θ a) - Real.cos (θ b)) := by
  funext t
  have hEq : deriv θ = v := funext fun x => (hθ x).deriv
  rw [hEq]
  have hcurve (x : ℝ) : HasDerivAt (fun y => θ y + t * η y) (v x + t * w x) x :=
    (hθ x).add ((hη x).const_mul t)
  have hcurve' : Continuous (fun x => v x + t * w x) := hv.add (hw.const_mul _)
  simpa only [wallDefectIntegral, ha, hb, mul_zero, add_zero] using
    wall_interval_defect (fun x => θ x + t * η x) (fun x => v x + t * w x)
      α κ a b hcurve hcurve'

/-- The actual perturbed energy is stationary and has the positive Dirichlet second variation. -/
theorem blochWall_dirichlet_second_variation (θ η w : ℝ → ℝ) (α κ c a b : ℝ)
    (hα : 0 < α) (hκ : 0 < κ) (hab : a < b)
    (hθ : θ = fun x => 2 * Real.arctan (Real.exp (κ / α * (x - c))))
    (hη : ∀ x, HasDerivAt η (w x) x) (hw : Continuous w) (ha : η a = 0) (hb : η b = 0) :
    let energy := fun t : ℝ => ∫ x in a..b,
      α ^ 2 * (deriv θ x + t * w x) ^ 2 + κ ^ 2 * Real.sin (θ x + t * η x) ^ 2
    let Q := 2 * ∫ x in a..b, (α * w x - κ * Real.cos (θ x) * η x) ^ 2
    HasDerivAt energy 0 0 ∧ HasDerivAt (deriv energy) Q 0 ∧
      ((∃ x ∈ Icc a b, η x ≠ 0) → 0 < Q) := by
  dsimp only
  obtain ⟨hWall, hSpeed⟩ := wall_speed θ α κ c hα hκ hθ
  let v (x : ℝ) := κ / α * Real.sin (θ x)
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hWall x).continuousAt
  have hηc : Continuous η := continuous_iff_continuousAt.mpr fun x => (hη x).continuousAt
  have hv : Continuous v := continuous_const.mul (Real.continuous_sin.comp hθc)
  have hBase (x : ℝ) : α * v x = κ * Real.sin (θ x) := by
    dsimp only [v]
    field_simp [hα.ne']
  let S := wallDefectIntegral θ η v w α κ a b
  let C := 2 * α * κ * (Real.cos (θ a) - Real.cos (θ b))
  obtain ⟨hfirst, hsecond⟩ := wallDefectIntegral_second θ η v w α κ a b
    hab.le hθc hηc hv hw hBase
  rw [wallEnergy_perturbation_eq θ η v w α κ a b hWall hη hv hw ha hb]
  change HasDerivAt (fun t => S t + C) 0 0 ∧
    HasDerivAt (deriv (fun t => S t + C))
      (2 * ∫ x in a..b, (α * w x - κ * Real.cos (θ x) * η x) ^ 2) 0 ∧ _
  have heq : deriv (fun t => S t + C) = deriv S := deriv_add_const' C
  refine ⟨hfirst.add_const C, ?_, ?_⟩
  · rw [heq]
    exact hsecond
  · exact fun hnz => mul_pos (by norm_num)
      (wall_dirichlet_defect_pos θ η w α κ a b hα hab hWall hSpeed hη hw ha hnz)

/-- The pointwise whole-line kernel is spanned by the actual wall derivative. -/
theorem blochWall_linearized_translation_kernel (θ η w : ℝ → ℝ) (α κ c : ℝ)
    (hα : 0 < α) (hκ : 0 < κ)
    (hθ : θ = fun x => 2 * Real.arctan (Real.exp (κ / α * (x - c))))
    (hη : ∀ x, HasDerivAt η (w x) x) :
    (∀ x, α * w x = κ * Real.cos (θ x) * η x) ↔
      ∃ m : ℝ, ∀ x, η x = m * deriv θ x := by
  obtain ⟨hWall, hpos⟩ := wall_speed θ α κ c hα hκ hθ
  let v (x : ℝ) := κ / α * Real.sin (θ x)
  have hv : deriv θ = v := funext fun x => (hWall x).deriv
  rw [hv]
  constructor
  · intro h
    let g (x : ℝ) := η x / v x
    have hg (x : ℝ) : HasDerivAt g 0 x :=
      linearized_wall_ratio_deriv θ η w α κ hα hWall hpos hη x (h x)
    refine ⟨g 0, fun x => ?_⟩
    exact (div_eq_iff (hpos x).ne').1
      (is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv) x 0)
  · rintro ⟨m, hm⟩ x
    have heq : η = fun y => m * v y := funext hm
    have hV := (wall_speed_deriv θ α κ hWall x).const_mul m
    have hwEq : w x = m * (κ / α * Real.cos (θ x) * v x) := by
      rw [← (hη x).deriv, heq]
      exact hV.deriv
    rw [hwEq, hm]
    field_simp [hα.ne']

end Coelestis.MaterialsResponse
