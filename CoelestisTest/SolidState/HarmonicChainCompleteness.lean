import Coelestis.SolidState.HarmonicChainCompleteness

/-!
# Tests for SS-29 · Bloch bases of finite periodic harmonic chains

Unit spring and positive masses witness the periodic-chain hypotheses. One cell leaves
only a uniform monatomic mode, and two atoms in one cell have a uniform translation
and an antisymmetric optical mode. At zero spring both branches coincide, while
the two-cell diatomic basis still has four independent vectors.
-/

namespace Coelestis.SolidState.Test

open Matrix

example (u : ZMod 1 → ℂ) (n : ZMod 1) : monatomicPeriodicDyn 1 1 u n = 0 := by
  have hPlus : n + 1 = n := Subsingleton.elim _ _
  have hMinus : n - 1 = n := Subsingleton.elim _ _
  rw [monatomicPeriodicDyn, hPlus, hMinus]
  ring

example (n : ZMod 1) : diatomicPeriodicDyn 1 1 1 (fun _ : ZMod 1 => ![1, -1]) n =
    (4 : ℂ) • ![1, -1] := by
  funext i
  fin_cases i <;> norm_num [diatomicPeriodicDyn, Pi.smul_apply, smul_eq_mul]

example : ∃ b : Module.Basis (Σ _ : ZMod 2, Fin 2) ℂ (ZMod 2 → Fin 2 → ℂ),
    ∀ p, diatomicPeriodicDyn 0 1 1 (b p) = 0 := by
  obtain ⟨b, lam, _, hEigen, hBranch⟩ :=
    diatomic_periodic_bloch_basis (N := 2) 0 1 1 zero_lt_one zero_lt_one
  refine ⟨b, fun p => ?_⟩
  rw [hEigen]
  rcases hBranch p with h | h <;> simp [h, acousticOmegaSq, opticalOmegaSq]

/-! Known answers at positive spring: `C = 1`, `M₁ = 2`, `M₂ = 1`, `N = 2`. At `k = 0` the
branches are `0` (acoustic) and `2C(1/M₁ + 1/M₂) = 3` (optical). The uniform translation
`(1, 1)` has eigenvalue `0` and the cell-antisymmetric mode `(1, −2)` has eigenvalue `3`. -/

private theorem zero_phase : periodicChainPhase (0 : ZMod 2) = 0 := by
  simp [periodicChainPhase]

private theorem zero_phase_sqrt : Real.sqrt (diatomicDiscriminant 2 1 0) = 3 / 2 := by
  rw [show diatomicDiscriminant 2 1 0 = (3 / 2) ^ 2 by norm_num [diatomicDiscriminant]]
  exact Real.sqrt_sq (by norm_num)

private theorem acoustic_zero : acousticOmegaSq 1 2 1 (periodicChainPhase (0 : ZMod 2)) = 0 := by
  rw [zero_phase, acousticOmegaSq, zero_phase_sqrt]
  norm_num

private theorem optical_zero : opticalOmegaSq 1 2 1 (periodicChainPhase (0 : ZMod 2)) = 3 := by
  rw [zero_phase, opticalOmegaSq, zero_phase_sqrt]
  norm_num

/-- The uniform translation is a zero mode. -/
example : diatomicPeriodicDyn 1 2 1 (fun _ : ZMod 2 => ![1, 1]) = 0 := by
  funext n i
  fin_cases i <;> norm_num [diatomicPeriodicDyn]

/-- The optical mode `(1, −2)` has eigenvalue `3`. -/
example : diatomicPeriodicDyn 1 2 1 (fun _ : ZMod 2 => ![1, -2]) =
    (3 : ℂ) • (fun _ : ZMod 2 => ![1, -2]) := by
  funext n i
  fin_cases i <;> norm_num [diatomicPeriodicDyn, Pi.smul_apply, smul_eq_mul]

/-- The theorem at positive spring: every Bloch basis vector at `k = 0` has eigenvalue `0` or `3`. -/
example : ∃ (b : Module.Basis (Σ _ : ZMod 2, Fin 2) ℂ (ZMod 2 → Fin 2 → ℂ))
    (lam : (Σ _ : ZMod 2, Fin 2) → ℂ),
    (∀ p, diatomicPeriodicDyn 1 2 1 (b p) = lam p • b p) ∧
      ∀ p, p.1 = 0 → lam p = 0 ∨ lam p = 3 := by
  obtain ⟨b, lam, _, hEigen, hBranch⟩ :=
    diatomic_periodic_bloch_basis (N := 2) 1 2 1 two_pos one_pos
  refine ⟨b, lam, hEigen, fun p hp => ?_⟩
  rcases hBranch p with h | h
  · left
    rw [h, hp, acoustic_zero]
    simp
  · right
    rw [h, hp, optical_zero]
    simp

end Coelestis.SolidState.Test
