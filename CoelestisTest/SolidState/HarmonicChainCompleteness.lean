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

end Coelestis.SolidState.Test
