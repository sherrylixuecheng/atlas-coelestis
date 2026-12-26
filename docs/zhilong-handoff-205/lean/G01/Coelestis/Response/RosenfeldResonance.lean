import Coelestis.Response.Rosenfeld
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# RS-14 · The resonant defect of the Rosenfeld sum with totalized division

`rosenfeld_rotation_eq_sum` assumes that the probe avoids every pole. With Lean's convention
`x / 0 = 0` both sides are still defined at a pole, and this file computes their difference for
nonzero frequency: it is minus one quarter of the sum of the rotatory strengths of the resonant
levels. The identity therefore holds at a resonance exactly when those strengths add to zero. This
is a statement about the totalized formula, not about a physical response, which diverges there.

Proof idea: at `e n - e g = ± ω` one of the two fractions vanishes by convention and the other
has denominator `± 2ω`; Hermiticity makes the two cases agree.

Not covered: damping and the adiabatic limit.
Catalogue id RS-14.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Response

open scoped BigOperators ComplexConjugate

/-- Exact defect of the Rosenfeld formula at arbitrary nonzero frequency. -/
theorem rosenfeld_resonant_defect {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι) (ω : ℝ) (hω : ω ≠ 0)
    (hμ : ∀ a, (μ a).IsHermitian) (hm : ∀ a, (m a).IsHermitian) :
    (ω / 2) * (mixedDipoleResponseTrace e μ m g ω).im =
      ∑ n ∈ Finset.univ.erase g, (ω ^ 2 * rotatoryStrength μ m g n / ((e n - e g) ^ 2 - ω ^ 2) -
        if (e n - e g) ^ 2 = ω ^ 2 then rotatoryStrength μ m g n / 4 else 0) := by
  rw [mixedDipoleResponseTrace, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hreverse : (∑ a, μ a n g * m a g n) = conj (∑ a, μ a g n * m a n g) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    have hμa := congrFun (congrFun (hμ a).eq n) g
    have hma := congrFun (congrFun (hm a).eq g) n
    rw [Matrix.conjTranspose_apply, Complex.star_def] at hμa hma
    rw [hμa, hma]
  rw [hreverse, Complex.add_im, Complex.div_ofReal_im, Complex.div_ofReal_im, Complex.conj_im,
    rotatoryStrength]
  generalize (∑ a, μ a g n * m a n g).im = R
  generalize e n - e g = d
  by_cases hres : d ^ 2 = ω ^ 2
  · simp only [hres, ite_true, sub_self, div_zero, zero_sub]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hres with h | h
    · have h2 : ω + ω = 2 * ω := by ring
      rw [h, sub_self, div_zero, zero_add, h2]
      first
        | (field_simp; ring)
        | field_simp
    · have h2 : -ω - ω = -(2 * ω) := by ring
      rw [h, neg_add_cancel, div_zero, add_zero, h2]
      first
        | (field_simp; ring)
        | field_simp
  · have hminus : d - ω ≠ 0 := by
      intro h
      apply hres
      rw [sub_eq_zero.mp h]
    have hplus : d + ω ≠ 0 := by
      intro h
      apply hres
      rw [eq_neg_of_add_eq_zero_left h, neg_sq]
    have hgap : d ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hres
    simp only [hres, ite_false, sub_zero]
    field_simp
    ring

/-- At nonzero frequency the undamped formula holds exactly when the rotatory strengths of the
resonant levels add to zero. -/
theorem rosenfeld_formula_iff_resonant_strength_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι) (ω : ℝ) (hω : ω ≠ 0)
    (hμ : ∀ a, (μ a).IsHermitian) (hm : ∀ a, (m a).IsHermitian) :
    ((ω / 2) * (mixedDipoleResponseTrace e μ m g ω).im =
      ∑ n ∈ Finset.univ.erase g, ω ^ 2 * rotatoryStrength μ m g n / ((e n - e g) ^ 2 - ω ^ 2)) ↔
    (∑ n ∈ Finset.univ.erase g,
      if (e n - e g) ^ 2 = ω ^ 2 then rotatoryStrength μ m g n else 0) = 0 := by
  have hquarter : (∑ n ∈ Finset.univ.erase g,
      if (e n - e g) ^ 2 = ω ^ 2 then rotatoryStrength μ m g n / 4 else 0) =
      (∑ n ∈ Finset.univ.erase g,
        if (e n - e g) ^ 2 = ω ^ 2 then rotatoryStrength μ m g n else 0) / 4 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [rosenfeld_resonant_defect e μ m g ω hω hμ hm, Finset.sum_sub_distrib, hquarter]
  constructor <;> intro h <;> linarith

end Coelestis.Response
