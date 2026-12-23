import Coelestis.CriticalPhenomena.FSSUniformLongRangeOrder

/-!
# Tests for CP-18 · Volume-uniform long-range order in dimension `d ≥ 3`

* Witness: the hypotheses of `fssUniTorusGibbs_longRangeOrder_half` hold together for a
  one-point spin space with the Dirac a priori measure, the unit spin `1` (`N = 1`), `d = 3`,
  `L = 4` and `β = 4 ≥ 4·1·K(3) = 31/8`.
* Known answers: `K(3) = 31/32`; the cosine bound at `a = 1 ∈ ZMod 4` reads
  `1/2 ≤ 1 - cos(π/2) = 1`; at `a = 3 ∈ ZMod 4` it gives `1/2 ≤ 1 - cos(3π/2)`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.CriticalPhenomena.Test

/-- Known answer: `K(3) = 31/32`. -/
private theorem uniConstant_three : fssUniConstant 3 = 31 / 32 := by
  norm_num [fssUniConstant]

/-- Hypotheses hold together: Dirac a priori measure, unit spin, `N = 1`, `d = 3`, `L = 4`,
`β = 4`; the magnetisation bound is at least `1/2`. -/
example :
    (1 / 2 : ℝ) ≤
      (∫ ω : (Fin 3 → ZMod 4) → Unit, ∑ k : Fin 1,
          (∑ x, (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) (ω x) k) ^ 2
          ∂(fssUniGibbsMeasure (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ))
            (fssUniTorusCoupling 4))) /
        (Fintype.card (Fin 3 → ZMod 4) : ℝ) ^ 2 :=
  fssUniTorusGibbs_longRangeOrder_half (by norm_num) (by decide) (by norm_num) _
    measurable_const (fun _ => by simp) (by norm_num)
    (by rw [uniConstant_three]; norm_num)

/-- Known answer: the cosine bound at `a = 1 ∈ ZMod 4`: `m = 1`, so the left side is
`8/16 = 1/2`, and the right side is `1 - cos(π/2) = 1`. -/
example : (8 * ((min (1 : ZMod 4).val (4 - (1 : ZMod 4).val) : ℕ) : ℝ) ^ 2 / ((4 : ℕ) : ℝ) ^ 2 =
      1 / 2) ∧
    1 - Real.cos (2 * Real.pi * ((1 : ZMod 4).val : ℝ) / (4 : ℕ)) = 1 := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [h1]; norm_num
  · rw [h1]
    have : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
    rw [this, Real.cos_pi_div_two]; norm_num

/-- The cosine bound applied at `a = 3 ∈ ZMod 4`, where `m = min(3, 1) = 1`. -/
example : (1 / 2 : ℝ) ≤ 1 - Real.cos (2 * Real.pi * ((3 : ZMod 4).val : ℝ) / (4 : ℕ)) := by
  have h := fssUni_one_sub_cos_ge (L := 4) (3 : ZMod 4)
  have h3 : (3 : ZMod 4).val = 3 := rfl
  rw [h3] at h ⊢
  norm_num at h ⊢
  linarith

end Coelestis.CriticalPhenomena.Test
