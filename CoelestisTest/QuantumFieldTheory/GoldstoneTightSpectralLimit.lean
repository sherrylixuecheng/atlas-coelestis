import Coelestis.QuantumFieldTheory.GoldstoneTightSpectralLimit

set_option autoImplicit false

open Filter MeasureTheory
open scoped NNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- A unit level at energy three keeps its measured energy above the old
infrared cutoff of two. The bounded probe equals energy up to four. -/
example : ∃ μ : FiniteMeasure ℝ≥0, (∫ x, min 4 (x : ℝ) ∂(μ : Measure ℝ≥0)) = 3 := by
  obtain ⟨_, μ, _, h⟩ := goldstone_tight_field_spectrum_subsequence
    (ι := fun _ => Unit) (fun _ _ => 3) (fun _ _ => 1) (M := 1) (C := 3)
    (Eventually.of_forall fun _ => by simp)
    (Eventually.of_forall fun _ => by norm_num)
  let probe : BoundedContinuousFunction ℝ≥0 ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => min 4 (x : ℝ), continuous_const.min continuous_subtypeVal⟩ 4 (by
      intro x y
      change dist (min 4 (x : ℝ)) (min 4 (y : ℝ)) ≤ 4
      have hRange (z : ℝ≥0) : 0 ≤ min 4 (z : ℝ) ∧ min 4 (z : ℝ) ≤ 4 :=
        ⟨le_min (by norm_num) z.property, min_le_left _ _⟩
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [(hRange x).1, (hRange y).2],
        by linarith [(hRange x).2, (hRange y).1]⟩)
  have hProbe := h probe
  simp only [Fintype.sum_unique, norm_one, one_pow, one_mul] at hProbe
  have hValue := tendsto_nhds_unique (l := (atTop : Filter ℕ)) tendsto_const_nhds hProbe
  have hThree : probe 3 = 3 := by
    change min 4 ((3 : ℝ≥0) : ℝ) = 3
    norm_num
  rw [hThree] at hValue
  exact ⟨μ, hValue.symm⟩

end Coelestis.QuantumFieldTheory
