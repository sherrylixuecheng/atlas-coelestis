import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic

/-!
# Penrose instability for the symmetric double waterbag (PL-31)

The distribution has height h on [a,b] and [−b,−a], with 0 < a < b.
For imaginary phase velocity iη, reflection symmetry pairs the four
velocity jumps. With electrostatic constants absorbed into h, the real
dispersion equation is χ(η) = k². When k² lies strictly between zero and
the zero-speed susceptibility, continuity gives a root at η>0, hence a
growing mode for k>0. This uses the waterbag dispersion function; the
general Vlasov spectral and contour arguments are outside its scope.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

/-- Susceptibility from the two symmetric pairs of velocity jumps. -/
noncomputable def waterbagSusceptibility (a b h η : ℝ) : ℝ :=
  2 * h * (a / (a ^ 2 + η ^ 2) - b / (b ^ 2 + η ^ 2))

/-- Four jump contributions to the complex waterbag susceptibility. -/
noncomputable def waterbagDielectricResponse (a b h : ℝ) (z : ℂ) : ℂ :=
  h * (1 / ((a : ℂ) - z) - 1 / ((b : ℂ) - z) +
    1 / (-(b : ℂ) - z) - 1 / (-(a : ℂ) - z))

/-- The four complex velocity jumps reduce to the real response on the
positive imaginary axis. -/
theorem waterbag_response_imaginary (a b h η : ℝ) (ha : 0 < a) (hb : 0 < b) :
    waterbagDielectricResponse a b h ((η : ℂ) * Complex.I) =
      (waterbagSusceptibility a b h η : ℂ) := by
  have hPair (v : ℝ) (hv : 0 < v) :
      1 / ((v : ℂ) - (η : ℂ) * Complex.I) -
        1 / (-(v : ℂ) - (η : ℂ) * Complex.I) =
      (((2 * v / (v ^ 2 + η ^ 2) : ℝ)) : ℂ) := by
    have hp : (v : ℂ) - (η : ℂ) * Complex.I ≠ 0 := by
      intro he
      exact hv.ne' (by simpa [Complex.mul_re] using congrArg Complex.re he)
    have hm : -(v : ℂ) - (η : ℂ) * Complex.I ≠ 0 := by
      intro he
      exact hv.ne' (by simpa [Complex.mul_re] using congrArg Complex.re he)
    have hDenom : ((v ^ 2 + η ^ 2 : ℝ) : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      positivity
    push_cast at hDenom ⊢
    field_simp [hp, hm, hDenom]
    linear_combination (-2 * (v : ℂ) * (η : ℂ) ^ 2) * Complex.I_sq
  unfold waterbagDielectricResponse waterbagSusceptibility
  calc
    _ = (h : ℂ) * ((1 / ((a : ℂ) - (η : ℂ) * Complex.I) -
        1 / (-(a : ℂ) - (η : ℂ) * Complex.I)) -
        (1 / ((b : ℂ) - (η : ℂ) * Complex.I) -
        1 / (-(b : ℂ) - (η : ℂ) * Complex.I))) := by ring
    _ = _ := by
      rw [hPair a ha, hPair b hb]
      push_cast
      ring

/-- The symmetric double waterbag has a positive imaginary phase speed below
its zero-speed Penrose threshold. -/
theorem penrose_doubleWaterbag_growing_mode (a b h k : ℝ)
    (ha : 0 < a) (hab : a < b) (hh : 0 < h) (hk : 0 < k)
    (hThreshold : k ^ 2 < 2 * h * (1 / a - 1 / b)) :
    ∃ η : ℝ, 0 < η ∧ η < b ∧
      waterbagDielectricResponse a b h ((η : ℂ) * Complex.I) = (k : ℂ) ^ 2 := by
  have hb : 0 < b := ha.trans hab
  have hZero : waterbagSusceptibility a b h 0 = 2 * h * (1 / a - 1 / b) := by
    unfold waterbagSusceptibility
    field_simp [ha.ne', hb.ne']
    ring
  have hEnd : waterbagSusceptibility a b h b < 0 := by
    unfold waterbagSusceptibility
    have h₁ : 0 < a ^ 2 + b ^ 2 := by positivity
    have h₂ : 0 < b ^ 2 + b ^ 2 := by positivity
    apply mul_neg_of_pos_of_neg (by positivity)
    apply sub_neg.mpr
    apply (div_lt_div_iff₀ h₁ h₂).mpr
    nlinarith [mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne))]
  have hContinuous : Continuous (waterbagSusceptibility a b h) := by
    unfold waterbagSusceptibility
    exact continuous_const.mul
      ((continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun x ↦ (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg x)).ne')).sub
        (continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun x ↦ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (sq_nonneg x)).ne')))
  have hkSq : 0 < k ^ 2 := by positivity
  have hLow : waterbagSusceptibility a b h b < k ^ 2 := hEnd.trans hkSq
  have hHigh : k ^ 2 < waterbagSusceptibility a b h 0 := by rwa [hZero]
  obtain ⟨η, hη, hEq⟩ := intermediate_value_Icc' hb.le hContinuous.continuousOn
    ⟨hLow.le, hHigh.le⟩
  refine ⟨η, lt_of_le_of_ne hη.1 (fun e ↦ hHigh.ne (by simpa [← e] using hEq.symm)),
    lt_of_le_of_ne hη.2 (fun e ↦ hLow.ne (by simpa [e] using hEq)), ?_⟩
  rw [waterbag_response_imaginary a b h η ha hb, hEq, Complex.ofReal_pow]

end Coelestis.Plasma
