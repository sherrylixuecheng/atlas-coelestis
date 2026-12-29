import Coelestis.Plasma.IdealMHDWholeSpaceConservation

/-! PL-06 · Tests for whole-space conservation in ideal MHD: every hypothesis of
`ideal_mhd_whole_space_conservation` holds for a static, nonzero, compactly supported smooth
density bump at rest in the box (−1, 1)³ (zero pressure, internal energy, velocity and field),
and a known answer for the total energy density. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma Coelestis.ContinuumMechanics MeasureTheory Set Metric
open scoped Matrix

/-- Non-vacuity: a smooth bump density supported in the open box (−1, 1)³, at rest with
zero pressure, internal energy and magnetic field, satisfies every hypothesis; its total
mass is positive and conserved. -/
example (f : ContDiffBump (0 : Fin 3 → ℝ)) (hf : f.rOut = 1) (s₀ s₁ : ℝ) :
    0 < ∫ x, f x ∧ ∫ x, f x = ∫ x, f x := by
  have hSupp : ∀ x : Fin 3 → ℝ,
      x ∉ Set.pi univ (fun i => Ioo ((fun _ => (-1 : ℝ)) i) ((fun _ => (1 : ℝ)) i)) → f x = 0 := by
    intro x hx
    apply Function.notMem_support.mp
    rw [f.support_eq, hf, ball_pi _ zero_lt_one]
    intro hball
    apply hx
    intro i _
    have hi := hball i (mem_univ i)
    simp only [Pi.zero_apply, Real.ball_eq_Ioo, zero_sub, zero_add] at hi
    exact hi
  have hfd : Differentiable ℝ (fun x : Fin 3 → ℝ => f x) :=
    (f.contDiff (n := 1)).differentiable one_ne_zero
  have hline (x : Fin 3 → ℝ) (j : Fin 3) :
      HasDerivAt (fun s : ℝ => f (x + s • Pi.single j 1)) (fderiv ℝ (fun y => f y) x (Pi.single j 1)) 0 := by
    have hl : HasDerivAt (fun s : ℝ => x + s • (Pi.single j 1 : Fin 3 → ℝ))
        ((1 : ℝ) • (Pi.single j 1 : Fin 3 → ℝ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Fin 3 → ℝ)).const_add x
    rw [one_smul] at hl
    exact (hfd x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h := ideal_mhd_whole_space_conservation (fun _ => -1) (fun _ => 1)
    (fun _ => by norm_num)
    (fun _ x => f x) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    ((f.contDiff (n := 1)).comp contDiff_snd) contDiff_const contDiff_const contDiff_const contDiff_const
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ x j => fderiv ℝ (fun y => f y) x (Pi.single j 1)) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ _ => ⟨hasDerivAt_const _ _, hasDerivAt_const _ _,
      fun _ => hasDerivAt_const _ _, fun _ => hasDerivAt_const _ _⟩)
    (fun _ x _ j => ⟨hline x j, hasDerivAt_const _ _, hasDerivAt_const _ _,
      fun _ => hasDerivAt_const _ _, fun _ => hasDerivAt_const _ _⟩)
    (fun _ _ _ => by
      refine ⟨by simp, by simp, by simp, fun i => by
        simp only [cartesianCurl, Matrix.zero_apply, sub_self]
        fin_cases i <;> simp [crossProduct], ?_⟩
      rw [induction_curl_cross_identity]
      simp)
    (fun _ x hx => ⟨hSupp x hx, rfl, rfl, rfl, rfl⟩)
  exact ⟨f.integral_pos, h.1 s₀ s₁⟩

/-- Known answer: unit density, unit internal energy, velocity e₀ and field e₁ give total
energy density 1 + 1/2 + 1/2 = 2. -/
example : idealMHDEnergy 1 1 (Pi.single 0 1) (Pi.single 1 1) = 2 := by
  simp [idealMHDEnergy, dotProduct, Fin.sum_univ_three]
  norm_num

end CoelestisTest.Plasma
