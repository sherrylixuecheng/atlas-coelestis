import Coelestis.DefectsDiffusion.SlabDiffusion

/-!
# Slab diffusion tests (DD-27)

Non-vacuity: `c₀(x) = sin(πx)` on the unit slab meets the existence and decay hypotheses, and
the zero function is a classical slab solution, so the uniqueness hypotheses hold jointly.
Known answers (gap audit F, `ka.py`): for `L = 2`, `D = 1/2` the relaxation time is
`τ = L²/(π² D) = 8/π² ≈ 0.810569`, and the slowest mode at the slab centre equals `e^{-t/τ}`.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion.Test

open Set

/-- The data `sin(πx)` on `[0, 1]` satisfy the hypotheses of existence and decay. -/
private theorem sin_data :
    ContDiffOn ℝ 2 (fun x : ℝ => Real.sin (Real.pi * x)) (Icc 0 1) ∧
      (fun x : ℝ => Real.sin (Real.pi * x)) 0 = 0 ∧
      (fun x : ℝ => Real.sin (Real.pi * x)) 1 = 0 := by
  refine ⟨(Real.contDiff_sin.comp ((contDiff_const (c := Real.pi)).mul contDiff_id)).contDiffOn,
    ?_, ?_⟩
  · simp
  · simp

/-- The zero profile is a classical slab solution (joint witness for uniqueness). -/
private theorem zero_solution (L D T : ℝ) :
    IsClassicalSlabSolution L D T (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) :=
  { cont := continuousOn_const
    cont_dx := continuousOn_const
    cont_dxx := continuousOn_const
    cont_dt := continuousOn_const
    hasDerivAt_dx := fun _ _ x _ => hasDerivAt_const x (0 : ℝ)
    hasDerivAt_dxx := fun _ _ x _ => hasDerivAt_const x (0 : ℝ)
    hasDerivAt_dt := fun t _ _ _ => hasDerivAt_const t (0 : ℝ)
    heat := fun _ _ _ _ => by simp }

/-- Known answer: `τ(L = 2, D = 1/2) = 8/π²`. -/
example : slabRelaxationTime 2 (1 / 2) = 8 / Real.pi ^ 2 := by
  rw [slabRelaxationTime, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Known answer: the slowest mode at the centre of the slab `L = 2`, `D = 1/2` is
`e^{-t/τ}`. -/
example (t : ℝ) : slabMode 2 (1 / 2) 0 t 1 = Real.exp (-t / slabRelaxationTime 2 (1 / 2)) := by
  have hs : Real.sin ((((0 : ℕ) : ℝ) + 1) * Real.pi * 1 / 2) = 1 := by
    rw [show (((0 : ℕ) : ℝ) + 1) * Real.pi * 1 / 2 = Real.pi / 2 by norm_num]
    exact Real.sin_pi_div_two
  rw [slabMode, hs, one_mul, slabRelaxationTime, div_div_eq_mul_div]
  exact congrArg Real.exp (by push_cast; ring)

/-- Existence and decay applied to `sin(πx)` on the unit slab with `D = 1`: the series
solution relaxes to its slowest mode at the rate `e^{-4t/τ}`. -/
example : ∃ c : ℝ → ℝ → ℝ, ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → ∀ x,
    |c t x - slabCoefficient 1 (fun x : ℝ => Real.sin (Real.pi * x)) 0 *
        Real.sin (Real.pi * x / 1) * Real.exp (-t / slabRelaxationTime 1 1)| ≤
      C * Real.exp (-4 * t / slabRelaxationTime 1 1) := by
  obtain ⟨c, hSeries, -⟩ := slab_exists_classical_solution (L := 1) (D := 1) one_pos one_pos
    _ sin_data.1 sin_data.2.1 sin_data.2.2
  exact ⟨c, slab_slowest_mode_decay one_pos one_pos _ sin_data.1 sin_data.2.1 sin_data.2.2
    c hSeries⟩

/-- Existence and uniqueness together: zero data on the unit slab give the series solution
that vanishes on the whole rectangle `[0, 1] × [0, 1]`. -/
example : ∃ c : ℝ → ℝ → ℝ, (∀ t, 0 ≤ t → ∀ x,
      HasSum (fun n => slabCoefficient 1 (fun _ => 0) n * slabMode 1 1 n t x) (c t x)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, c t x = 0 := by
  obtain ⟨c, hS, hSol, hF, hI, -⟩ := slab_exists_classical_solution (L := 1) (D := 1)
    one_pos one_pos (fun _ => 0) contDiffOn_const rfl rfl
  exact ⟨c, hS, slab_solution_unique (T := 1) one_pos one_pos c _ _ _
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (hSol 1) (zero_solution 1 1 1)
    (fun t ht => hF t ht.1) (fun x hx => hI hx)⟩

end Coelestis.DefectsDiffusion.Test
