import Coelestis.RateTheory.GroteHynes
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# RT-11 (counterexample draft) · Which hypotheses of the Grote–Hynes root theorem are needed

**Theory and setting.** The Grote–Hynes frequency equation `λ = ω_b² / (λ + γ̂(λ))` with a real
function `γ̂` standing for the transformed friction, as in RT-11.1
(`groteHynesReactiveFrequency_existsUnique`).

**Results.**
* Monotonicity of `s γ̂(s)` is needed for uniqueness: `γ̂(s) = max 0 (3 − 3s)`, `ω_b = 1` is
continuous
  and nonnegative and has the two roots `1/2` and `1`.
* Continuity at `s = 0` is needed for existence: `γ̂(s) = 1/s`, the transform of the constant memory
  kernel `γ(t) = 1`, has a monotone product and no root for `ω_b = 1`.
* Nonnegativity is not needed: it follows on `s > 0` from monotonicity, because `s γ̂(s)` vanishes
  at `s = 0`.

**Scope.** The two-root function is a counterexample to a statement about real functions. It is not
the Laplace transform of a positive-definite memory kernel, for which `s γ̂(s)` is always monotone.
The constant kernel is positive definite and describes a static harmonic cage.

Catalogue id: RT-11. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open Set

/-- Without monotonicity of `s γ̂(s)` the frequency equation can have two positive roots. -/
theorem groteHynes_two_roots_without_monotone :
    ∃ friction : ℝ → ℝ, (∀ s ≥ 0, 0 ≤ friction s) ∧
      ContinuousOn (fun s => s * friction s) (Ici 0) ∧
      ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ r₁ ≠ r₂ ∧
        r₁ = (1 : ℝ) ^ 2 / (r₁ + friction r₁) ∧ r₂ = (1 : ℝ) ^ 2 / (r₂ + friction r₂) := by
  refine ⟨fun s => max 0 (3 - 3 * s), fun s _ => le_max_left _ _, ?_, 1 / 2, 1, by norm_num,
    one_pos, by norm_num, ?_, ?_⟩
  · have h : Continuous fun s : ℝ => s * max 0 (3 - 3 * s) := by fun_prop
    exact h.continuousOn
  · have h : max (0 : ℝ) (3 - 3 * (1 / 2)) = 3 / 2 := by
      rw [max_eq_right (by norm_num)]; norm_num
    simp only [h]
    norm_num
  · have h : max (0 : ℝ) (3 - 3 * 1) = 0 := by
      rw [max_eq_left (by norm_num)]
    simp only [h]
    norm_num

/-- Without continuity of `s γ̂(s)` at `s = 0` there can be no positive root. The witness
`γ̂(s) = 1/s` is the Laplace transform of the constant memory kernel `γ(t) = 1`. -/
theorem groteHynes_no_root_constant_memory :
    ∃ friction : ℝ → ℝ, (∀ s ≥ 0, 0 ≤ friction s) ∧
      MonotoneOn (fun s => s * friction s) (Ici 0) ∧
      ¬ ∃ r : ℝ, 0 < r ∧ r = (1 : ℝ) ^ 2 / (r + friction r) := by
  refine ⟨fun s => 1 / s, fun s hs => one_div_nonneg.mpr hs, ?_, ?_⟩
  · intro s hs t _ hst
    have hs' : (0 : ℝ) ≤ s := hs
    by_cases h : s = 0
    · subst h
      have ht : (0 : ℝ) ≤ t := hst
      simpa using mul_nonneg ht (one_div_nonneg.mpr ht)
    · have hPos : 0 < s := lt_of_le_of_ne hs' (Ne.symm h)
      have ht : 0 < t := lt_of_lt_of_le hPos hst
      have e1 : s * (1 / s) = 1 := mul_one_div_cancel hPos.ne'
      have e2 : t * (1 / t) = 1 := mul_one_div_cancel ht.ne'
      simp only [e1, e2]
      exact le_rfl
  · rintro ⟨r, hr, hEq⟩
    have hInv : 0 < 1 / r := one_div_pos.mpr hr
    have hDen : 0 < r + 1 / r := by linarith
    have hMul : r * (r + 1 / r) = 1 := by
      have h := (eq_div_iff hDen.ne').mp hEq
      simpa using h
    have e1 : r * (1 / r) = 1 := mul_one_div_cancel hr.ne'
    rw [mul_add, e1] at hMul
    nlinarith

/-- Nonnegativity of the friction at positive arguments follows from monotonicity. -/
theorem groteHynes_friction_nonneg_of_monotone (friction : ℝ → ℝ)
    (hMonotone : MonotoneOn (fun s => s * friction s) (Ici 0)) (s : ℝ) (hs : 0 < s) :
    0 ≤ friction s := by
  have h : (0 : ℝ) * friction 0 ≤ s * friction s :=
    hMonotone (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.le) hs.le
  rw [zero_mul] at h
  exact nonneg_of_mul_nonneg_right h hs

/-- The unique-root theorem without the nonnegativity hypothesis. -/
theorem groteHynes_existsUnique_of_monotone (ωBarrier : ℝ) (friction : ℝ → ℝ)
    (hBarrier : 0 < ωBarrier)
    (hContinuous : ContinuousOn (fun s => s * friction s) (Ici 0))
    (hMonotone : MonotoneOn (fun s => s * friction s) (Ici 0)) :
    ∃! reactive : ℝ, 0 < reactive ∧
      reactive = ωBarrier ^ 2 / (reactive + friction reactive) := by
  let g : ℝ → ℝ := fun s => if s = 0 then 0 else friction s
  have hEq : (fun s => s * g s) = fun s => s * friction s := by
    funext s
    by_cases h : s = 0
    · simp [g, h]
    · simp [g, h]
  have hNonneg : ∀ s ≥ 0, 0 ≤ g s := by
    intro s hs
    by_cases h : s = 0
    · simp [g, h]
    · have hPos : 0 < s := lt_of_le_of_ne hs (Ne.symm h)
      simpa [g, h] using groteHynes_friction_nonneg_of_monotone friction hMonotone s hPos
  obtain ⟨r, ⟨hr, hRoot⟩, hUnique⟩ := groteHynesReactiveFrequency_existsUnique ωBarrier g hBarrier
    hNonneg (by rw [hEq]; exact hContinuous) (by rw [hEq]; exact hMonotone)
  refine ⟨r, ⟨hr, ?_⟩, ?_⟩
  · simpa [g, hr.ne'] using hRoot
  · rintro t ⟨ht, hRootT⟩
    exact hUnique t ⟨ht, by simpa [g, ht.ne'] using hRootT⟩

end Coelestis.RateTheory
