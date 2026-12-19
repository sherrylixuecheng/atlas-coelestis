import Coelestis.Correlation.LinkedPartitionDisk
import Mathlib.Algebra.BigOperators.Fin

/-! # A perturbation of magnitude one at a nonzero point inside the disk. -/
namespace CoelestisTest.Correlation

open Coelestis.Correlation Complex

example : (∑ _ : Fin 1, (1 : ℂ) * exp ((1 : ℂ) / 8 * 1)) ≠ 0 := by
  have hOne : ‖(1 : ℂ)‖ = 1 := by
    rw [← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs, abs_one]
  exact linked_partition_zero_free (ι := Fin 1) (fun _ ↦ 1) (fun _ ↦ 1)
    (by norm_num) (by simp [Fin.sum_univ_one]) (L := 1) (by simp [hOne])
    (by norm_num [Complex.norm_div, hOne])

end CoelestisTest.Correlation
