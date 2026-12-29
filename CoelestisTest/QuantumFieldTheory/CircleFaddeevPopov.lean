import Coelestis.QuantumFieldTheory.CircleFaddeevPopov

/-! QF-27 · Known answers: the two Gribov copies of the slice `sin = 0` over one period give
`∫ |cos| = 4 = 2 ∫_{-1}^{1} 1`, and the circle Haar measure has unit mass. -/

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory MeasureTheory Set

example : ∫ t in (-(Real.pi / 2))..(Real.pi / 2 + Real.pi),
    |deriv Real.sin t| * (fun _ : ℝ => (1 : ℝ)) (Real.sin t) = 4 := by
  rw [gribov_two_copy Real.sin Real.contDiff_sin (fun _ => 1) continuous_const
    (-(Real.pi / 2)) (Real.pi / 2) (Real.pi / 2 + Real.pi)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by rw [Real.sin_neg, Real.sin_add_pi, Real.sin_pi_div_two])
    (fun t ht => by rw [Real.deriv_sin]; exact Real.cos_nonneg_of_mem_Icc ht)
    (fun t ht => by
      rw [Real.deriv_sin]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))]
  simp [Real.sin_neg, Real.sin_pi_div_two]
  norm_num

example : (circleHaar 3) Set.univ = 1 := by
  have := circleHaar_isProbability 3 (by norm_num)
  exact measure_univ

/-! Witness of the hypotheses of `circle_faddeev_popov_insertion`: rotations of the circle
`ℝ/2πℤ` with its Haar measure and the gauge function `sin`, whose orbits cross the slice twice. -/

instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private noncomputable def rotC (t : ℝ) : AddCircle (2 * Real.pi) ≃ᵐ AddCircle (2 * Real.pi) :=
  MeasurableEquiv.addRight (t : AddCircle (2 * Real.pi))

private noncomputable def sinC : AddCircle (2 * Real.pi) → ℝ := Real.sin_periodic.lift

private noncomputable def bumpC (y : ℝ) : ℝ := max 0 (1 - y ^ 2)

private theorem rotC_coe (x₀ t : ℝ) :
    rotC t (x₀ : AddCircle (2 * Real.pi)) = ((x₀ + t : ℝ) : AddCircle (2 * Real.pi)) := by
  show (x₀ : AddCircle (2 * Real.pi)) + (t : AddCircle (2 * Real.pi)) = _
  rw [AddCircle.coe_add]

private theorem sinC_orbit (x₀ : ℝ) :
    (fun t => sinC (rotC t (x₀ : AddCircle (2 * Real.pi)))) = fun t => Real.sin (x₀ + t) := by
  funext t
  rw [rotC_coe]
  rfl

private theorem sin_orbit_deriv (x₀ t : ℝ) :
    deriv (fun t => Real.sin (x₀ + t)) t = Real.cos (x₀ + t) := by
  have h : HasDerivAt (fun t => Real.sin (x₀ + t)) (Real.cos (x₀ + t)) t := by
    have h' := ((hasDerivAt_id t).const_add x₀).sin
    simpa using h'
  exact h.deriv

private noncomputable def gC : AddCircle (2 * Real.pi) → ℝ :=
  Function.Periodic.lift (f := fun s => |Real.cos s| * bumpC (Real.sin s))
    (fun s => by simp only [Real.sin_periodic s, Real.cos_periodic s])

private theorem gC_coe (y₀ : ℝ) :
    gC (y₀ : AddCircle (2 * Real.pi)) = |Real.cos y₀| * bumpC (Real.sin y₀) := rfl

private theorem gC_bound (y : AddCircle (2 * Real.pi)) : ‖gC y‖ ≤ 1 := by
  induction y using QuotientAddGroup.induction_on with
  | H y₀ =>
    rw [gC_coe, Real.norm_eq_abs, abs_mul, abs_abs]
    have h1 := Real.abs_cos_le_one y₀
    have h2 : 0 ≤ bumpC (Real.sin y₀) := le_max_left _ _
    have h3 : bumpC (Real.sin y₀) ≤ 1 :=
      max_le (by norm_num) (by nlinarith [sq_nonneg (Real.sin y₀)])
    rw [abs_of_nonneg h2]
    nlinarith [abs_nonneg (Real.cos y₀)]

private theorem fpDet_sinC (y : AddCircle (2 * Real.pi)) :
    circleFPDet rotC sinC y * bumpC (sinC y) = gC y := by
  induction y using QuotientAddGroup.induction_on with
  | H y₀ =>
    rw [gC_coe, circleFPDet, sinC_orbit, sin_orbit_deriv, add_zero]
    rfl

example :
    ∫ x, (fun _ => (1 : ℝ)) x * (circleFPDet rotC sinC x * bumpC (sinC x)) =
      (2 * (∫ y, bumpC y) / (2 * Real.pi)) * ∫ x : AddCircle (2 * Real.pi), (fun _ => (1 : ℝ)) x := by
  have hHaar := circleHaar_isProbability (2 * Real.pi) Real.two_pi_pos
  have hbump : Continuous bumpC := by unfold bumpC; fun_prop
  have hg : Continuous gC :=
    continuous_coinduced_dom.mpr (Real.continuous_cos.abs.mul (hbump.comp Real.continuous_sin))
  refine circle_faddeev_popov_insertion volume (2 * Real.pi) Real.two_pi_pos rotC
    (fun s t x => by
      show x + ((s + t : ℝ) : AddCircle (2 * Real.pi)) = x + (t : AddCircle (2 * Real.pi)) +
        (s : AddCircle (2 * Real.pi))
      rw [AddCircle.coe_add]
      abel)
    (fun t x => by
      show x + ((t + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = x + (t : AddCircle (2 * Real.pi))
      rw [AddCircle.coe_add_period])
    (fun t => measurePreserving_add_right volume (t : AddCircle (2 * Real.pi)))
    (fun _ => 1) (fun _ _ => rfl) sinC
    (fun x => by
      induction x using QuotientAddGroup.induction_on with
      | H x₀ =>
        rw [sinC_orbit]
        exact Real.contDiff_sin.comp (contDiff_const.add contDiff_id))
    bumpC hbump
    (Filter.Eventually.of_forall fun x => by
      induction x using QuotientAddGroup.induction_on with
      | H x₀ =>
        refine ⟨-(Real.pi / 2) - x₀, Real.pi / 2 - x₀, by linarith [Real.pi_pos],
          by linarith [Real.pi_pos], fun t ht => ?_, fun t ht => ?_, fun y hy => ?_⟩
        · rw [sinC_orbit, sin_orbit_deriv]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · rw [sinC_orbit, sin_orbit_deriv]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2])
        · have e : ∀ t, sinC (rotC t (x₀ : AddCircle (2 * Real.pi))) = Real.sin (x₀ + t) :=
            fun t => congrFun (sinC_orbit x₀) t
          rw [e, e, show x₀ + (-(Real.pi / 2) - x₀) = -(Real.pi / 2) by ring,
            show x₀ + (Real.pi / 2 - x₀) = Real.pi / 2 by ring, Real.sin_neg, Real.sin_pi_div_two]
          have hpos : 0 < 1 - y ^ 2 := by
            by_contra hle
            exact hy (by unfold bumpC; exact max_eq_left (not_lt.mp hle))
          constructor <;> nlinarith)
    ?_
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun q => ?_)
  · have hc : Continuous (fun q : AddCircle (2 * Real.pi) × ℝ =>
        q.1 + (q.2 : AddCircle (2 * Real.pi))) :=
      continuous_fst.add ((AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_snd)
    have hEq : (fun q : AddCircle (2 * Real.pi) × ℝ => (fun _ => (1 : ℝ)) q.1 *
        (circleFPDet rotC sinC (rotC q.2 q.1) * bumpC (sinC (rotC q.2 q.1)))) =
        fun q => gC (q.1 + (q.2 : AddCircle (2 * Real.pi))) := by
      funext q
      rw [one_mul, fpDet_sinC]
      rfl
    rw [hEq]
    exact (hg.comp hc).aestronglyMeasurable
  · rw [one_mul, fpDet_sinC]
    exact gC_bound _

end CoelestisTest.QuantumFieldTheory
