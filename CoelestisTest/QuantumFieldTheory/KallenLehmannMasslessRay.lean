import Coelestis.QuantumFieldTheory.KallenLehmannMasslessRay

/-! QF-111 · Tests for `kl_massless_ray_boost_coordinates` and `kl_massless_ray_measure`.

Witnesses: the boost-coordinate identity at rapidity `log 2` on the right-moving ray,
whose boosted momentum is the known answer `(2, 2)`; and the reference ray measure
`exp_* Lebesgue`, which is supported on `u > 0`, finite on compact subsets of the open ray
and boost invariant, so the uniqueness theorem applies to it. Known answer: this
reference measure gives one logarithmic unit `[1, e]` unit mass. -/

set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

-- Boost coordinates at rapidity `log 2`, unit right-moving null momentum.
example :
    let p : ℝ × ℝ := (1, if true then 1 else -1)
    let v := Real.exp (if true then Real.log 2 else -Real.log 2) * 1
    p.1 ^ 2 - p.2 ^ 2 = 0 ∧
      ((Real.exp (Real.log 2) * (p.1 + p.2) + Real.exp (-Real.log 2) * (p.1 - p.2)) / 2,
       (Real.exp (Real.log 2) * (p.1 + p.2) - Real.exp (-Real.log 2) * (p.1 - p.2)) / 2) =
        (v, if true then v else -v) :=
  kl_massless_ray_boost_coordinates (Real.log 2) 1 true

-- Known answer: the boosted momentum is `(2, 2)`.
example :
    ((Real.exp (Real.log 2) * (1 + 1) + Real.exp (-Real.log 2) * (1 - 1)) / 2,
     (Real.exp (Real.log 2) * (1 + 1) - Real.exp (-Real.log 2) * (1 - 1)) / 2) =
      ((2 : ℝ), (2 : ℝ)) := by
  norm_num [Real.exp_log]

/-- Every hypothesis of `kl_massless_ray_measure` holds for `exp_* Lebesgue`. -/
example : ∃! c : ℝ≥0∞, ((volume : Measure ℝ).map Real.exp).map Real.log = c • volume ∧
    (volume : Measure ℝ).map Real.exp = c • volume.map Real.exp := by
  have hExp := Real.continuous_exp.measurable
  refine kl_massless_ray_measure _ ?_ ?_ ?_
  · refine (ae_map_iff hExp.aemeasurable ?_).mpr (ae_of_all _ Real.exp_pos)
    exact measurableSet_Ioi
  · intro K hK hKpos
    rw [Measure.map_apply hExp hK.measurableSet]
    have hLog : IsCompact (Real.log '' K) :=
      hK.image_of_continuousOn (Real.continuousOn_log.mono fun x hx => (hKpos hx).ne')
    refine lt_of_le_of_lt (measure_mono ?_) hLog.measure_lt_top
    intro x hx
    exact ⟨Real.exp x, hx, Real.log_exp x⟩
  · intro t
    rw [Measure.map_map (measurable_const_mul (Real.exp t)) hExp]
    have hComp : ((fun u => Real.exp t * u) ∘ Real.exp) = Real.exp ∘ (fun x => t + x) := by
      funext x
      simp [Real.exp_add]
    rw [hComp, ← Measure.map_map hExp (measurable_const_add t),
      map_add_left_eq_self]

-- Known answer: unit mass over one logarithmic unit.
example : ((volume : Measure ℝ).map Real.exp) (Icc (1 : ℝ) (Real.exp 1)) = 1 := by
  rw [Measure.map_apply Real.continuous_exp.measurable measurableSet_Icc]
  have he : Real.exp ⁻¹' Icc (1 : ℝ) (Real.exp 1) = Icc 0 1 := by
    ext x
    change (1 ≤ Real.exp x ∧ Real.exp x ≤ Real.exp 1) ↔ (0 ≤ x ∧ x ≤ 1)
    rw [← Real.exp_zero, Real.exp_le_exp, Real.exp_le_exp]
  rw [he]
  norm_num [Real.volume_Icc]

end Coelestis.QuantumFieldTheory
