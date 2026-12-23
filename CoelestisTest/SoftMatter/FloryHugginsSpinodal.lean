import Coelestis.SoftMatter.FloryHugginsSpinodal

/-! The ideal equimolar binary mixture is a strictly stable interior composition. -/
namespace CoelestisTest.SoftMatter

open ComparatorChallenges.FloryHugginsSpinodal

example : LocallyStable 2 idealNcap idealChi equimolar :=
  Coelestis.SoftMatter.floryHugginsSpinodal 2 idealNcap idealChi equimolar
    spinodalCriterion_witness.1 spinodalCriterion_witness.2.1 spinodalCriterion_witness.2.2

example : hessian 2 idealNcap idealChi equimolar 0 0 = 2 := by
  norm_num [hessian, idealNcap, idealChi, equimolar]

/-- Interacting symmetric blend `χ₁₂ = 1` (below the spinodal value `2`). -/
private def blendChi : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1

/-- Known answers: diagonal Hessian entry `1/(1·1/2) = 2`, off-diagonal entry `χ₁₂ = 1`. -/
example : hessian 2 idealNcap blendChi equimolar 0 0 = 2 ∧
    hessian 2 idealNcap blendChi equimolar 0 1 = 1 := by
  norm_num [hessian, idealNcap, blendChi, equimolar]

/-- The interacting equimolar blend is locally stable by the spinodal criterion:
the tangential form along `v = (s, -s)` is `2s² + 2s² - 2s² = 2s² > 0`. -/
example : LocallyStable 2 idealNcap blendChi equimolar := by
  have hgrad : ∀ i : Fin 2, gradient 2 idealNcap blendChi equimolar i =
      Real.log (1 / 2) + 1 + 1 / 2 := by
    intro i
    fin_cases i <;> simp [gradient, idealNcap, blendChi, equimolar, Fin.sum_univ_two]
  apply Coelestis.SoftMatter.floryHugginsSpinodal 2 idealNcap blendChi equimolar
  · refine ⟨fun _ => zero_lt_one, fun i j => ?_, fun i => by simp [blendChi], ?_⟩
    · by_cases h : i = j
      · subst h; rfl
      · simp [blendChi, h, Ne.symm h]
    · refine ⟨fun _ => by simp [equimolar], ?_⟩
      simp [equimolar]
  · intro v hv
    simp only [hgrad]
    rw [← Finset.sum_mul]
    simp [hv]
  · intro v hvne hv
    have hv1 : v 1 = -v 0 := by
      rw [Fin.sum_univ_two] at hv
      linarith
    have h0 : v 0 ≠ 0 := by
      intro h0
      apply hvne
      funext i
      fin_cases i <;> simp [h0, hv1]
    have hquad : ∑ i : Fin 2,
        v i * (∑ j : Fin 2, hessian 2 idealNcap blendChi equimolar i j * v j) =
        2 * (v 0 * v 0) := by
      simp [hessian, idealNcap, blendChi, equimolar, Fin.sum_univ_two, hv1]
      ring
    rw [hquad]
    exact mul_pos two_pos (mul_self_pos.mpr h0)

/-- Above the spinodal (`χ₁₂ = 3`) the tangential form along `(1, -1)` is `2 + 2 - 6 = -2`. -/
example : ∑ i : Fin 2, ![(1 : ℝ), -1] i * (∑ j : Fin 2,
    hessian 2 idealNcap (fun i j => if i = j then 0 else 3) equimolar i j * ![(1 : ℝ), -1] j) =
    -2 := by
  norm_num [hessian, idealNcap, equimolar, Fin.sum_univ_two]

end CoelestisTest.SoftMatter
