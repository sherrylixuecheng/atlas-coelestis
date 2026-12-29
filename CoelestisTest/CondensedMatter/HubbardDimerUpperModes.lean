import Coelestis.CondensedMatter.HubbardDimerUpperModes

open Coelestis.CondensedMatter

open Matrix DFT.Lattice.TDDFT

example : hubD 0 3 *ᵥ ![1, 0, 0, -1] = (3 : ℝ) • (![1, 0, 0, -1] : Fin 4 → ℝ) :=
  hubbard_dimer_antisymmetric_double 0 3

example : hubD 1 0 *ᵥ ![-2, 2, 2, -2] = (2 : ℝ) • (![-2, 2, 2, -2] : Fin 4 → ℝ) := by
  have hs : Real.sqrt 16 = 4 := by convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4) using 1 <;> norm_num
  have h := (hubbard_dimer_upper_symmetric (t := 1) 0 (by norm_num)).2
  norm_num [hs] at h ⊢
  exact h

-- ==== appended: R-POOL-2 (Claude Opus 5.5 medium, 2026-12-25) ====

open DFT.Lattice.Bridge.HubbardDimer DFT.Lattice.Spin

/-- Non-vacuity: the upstream ground-state equation satisfies the hypothesis
of `hubbard_dimer_ground_unique`, and the explicit ground state is a singlet. -/
example : ∃ k : ℝ, hubDGround 1 0 = k • hubDGround 1 0 :=
  hubbard_dimer_ground_unique one_ne_zero (hubD_mulVec_ground one_ne_zero)

example : PTD *ᵥ hubDGround 1 0 = 0 := (hubbard_dimer_singlet_modes 1 0).2.1

/-- Known answer: at t = 1, U = 0 we have c = 4, so the spectrum is
{-2, 0, 0, 2} and 1 is not an eigenvalue. -/
example {v : Fin 4 → ℝ} (hv : v ≠ 0) : hubD 1 0 *ᵥ v ≠ (1 : ℝ) • v := by
  intro hEig
  have hc : cH 1 0 = 4 := by
    rw [cH]
    convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4) using 2
    norm_num
  rcases hubbard_dimer_spectrum one_ne_zero hv hEig with h | h | h | h
  · rw [E0, hc] at h; norm_num at h
  · norm_num at h
  · norm_num at h
  · rw [hc] at h; norm_num at h

-- ==== appended: R-CD10-CD13 (Claude Opus 5.5 medium, 2026-12-25) ====

section EtaPairingTests

open QM.ManyBody

/-- Non-vacuity: the two-site chain with hopping `1` between site `0 ∈ A = {0}` and site `1 ∉ A`
satisfies the symmetry and bipartite hypotheses, so the η-pairing symmetry applies to it. -/
example (U : Fin 2 → ℝ) :
    Commute (hubbardHamPH !![0, 1; 1, 0] U) (hubbardEtaMinus ({0} : Finset (Fin 2))) :=
  hubbardHamPH_commute_etaMinus _
    (Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> simp)
    (fun x y h => by fin_cases x <;> fin_cases y <;> simp at h ⊢) U

/-- Known answer: on one site with `A = {0}`, `η⁺ = c†_{0↑} c†_{0↓}`. -/
example : hubbardEtaPlus ({0} : Finset (Fin 1)) = cre (upM 0) * cre (dnM 0) := by
  simp [hubbardEtaPlus, sublatticeSign]

/-- Known answer: off the sublattice the sign flips, `η⁺ = -c†_{0↑} c†_{0↓}` for `A = ∅`. -/
example : hubbardEtaPlus (∅ : Finset (Fin 1)) = -(cre (upM 0) * cre (dnM 0)) := by
  simp [hubbardEtaPlus, sublatticeSign]

/-- Known answer: `η^z = ½ (N - M)` takes the value `-M/2` on the empty configuration. -/
example (M : ℕ) (v : Finset (Fin (M + M)) → ℂ) :
    ((hubbardEtaZ : FockOp (M + M)) *ᵥ v) ∅ = -((M : ℂ) / 2) * v ∅ := by
  rw [hubbardEtaZ, Matrix.smul_mulVec, Pi.smul_apply, Matrix.sub_mulVec, Matrix.add_mulVec,
    Pi.sub_apply, Pi.add_apply, numUp_mulVec, numDn_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [upPart, dnPart]
  ring

end EtaPairingTests
