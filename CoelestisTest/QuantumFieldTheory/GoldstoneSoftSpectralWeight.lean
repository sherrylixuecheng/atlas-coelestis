import Coelestis.QuantumFieldTheory.GoldstoneSoftSpectralWeight

open Coelestis.QuantumFieldTheory Filter Topology

/-- A one-state family with energy `1/(n+1)` and both overlaps equal to one
satisfies the spectral hypotheses. The field strength below `1/2` is eventually at least `1/2`. -/
example :
    ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ≤ ∑ _i ∈ (Finset.univ : Finset Unit).filter
        (fun _ => ((n : ℝ) + 1)⁻¹ < (1 / 2 : ℝ)), ‖(1 : ℂ)‖ ^ 2 := by
  apply goldstone_eventually_soft_field_weight
    (fun n (_ : Unit) => ((n : ℝ) + 1)⁻¹) (fun _ _ => 1) (fun _ _ => 1)
    (b := 1) (K := 1) (M := 1) (by norm_num) (by norm_num)
  · intro n _
    positivity
  · exact Eventually.of_forall (fun n => by simp)
  · exact Eventually.of_forall (fun n => by simp)
  · exact Eventually.of_forall (fun n => by simp)
  · have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp h
  · norm_num
  · norm_num

/-- With unit overlaps and energies `1` and `2`, the upper endpoint is excluded,
and the field strength below the cutoff `2` is exactly one. -/
example :
    (∑ _i ∈ Finset.univ.filter (fun i : Fin 2 => ((i : ℕ) : ℝ) + 1 < 2),
      ‖(1 : ℂ)‖ ^ 2) = 1 := by
  rw [Finset.sum_filter, Fin.sum_univ_two]
  norm_num

/-- At cutoff `4`, a level of energy `1` with charge overlap `1` and field
overlap `2` saturates the energy-moment condition with error budget `1`. -/
example :
    (2 - 1 : ℝ) ^ 2 ≤
      (∑ _i ∈ (Finset.univ : Finset Unit).filter (fun _ => (1 : ℝ) < 4), ‖(1 : ℂ)‖ ^ 2) *
        ∑ _i ∈ (Finset.univ : Finset Unit).filter (fun _ => (1 : ℝ) < 4), ‖(2 : ℂ)‖ ^ 2 := by
  apply goldstone_soft_weight_product_bound (fun _ : Unit => 1) (fun _ => 1) (fun _ => 2)
  all_goals norm_num
