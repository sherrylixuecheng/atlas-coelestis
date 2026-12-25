import Coelestis.CondensedMatter.LiebMattisMarshallGroundSpin

/-!
# Tests for CD-22 · Marshall reference spin of the Heisenberg ground state

Two spins on one bond: `V = Fin 2`, the complete graph, sublattice `A = {0}`, `J = 1`, and the
`r = 1` sector spanned by `{0}` and `{1}` (the down-spin site). The imported Hamiltonian is
`S₀·S₁ = [[-1/4, 1/2], [1/2, -1/4]]`, and the total-spin Casimir is `Q = 2 H + 3/2`.

**Witness.** `Q` is symmetric and commutes with `H`; it factors as `Q = F ∘ R + S(S+1)` with
`F = id`, `R = Q` and `S = 0`. The Marshall-signed singlet `w = (−1, 1)` is annihilated by `R`
and has strictly positive Marshall-signed entries, so the theorem yields a normalized,
Marshall-positive ground vector with total spin `S = 0`.

**Known answers.** The matrix entries of `H`, the Marshall signs `(−1, 1)`, and `Q w = 0`
(the singlet has `S(S+1) = 0`).
-/

open Matrix QM.ManyBody QM.ManyBody.Marshall QM.Finite Coelestis.CondensedMatter

namespace Coelestis.CondensedMatter.LiebMattisMarshallGroundSpinTest

private abbrev Sec := SpinSector (Fin 2) 1

private def s0 : Sec := ⟨{0}, by simp⟩
private def s1 : Sec := ⟨{1}, by simp⟩

private lemma s01 : s0 ≠ s1 := by
  intro h; have := congrArg Subtype.val h; simp [s0, s1] at this

private lemma sec_cases (s : Sec) : s = s0 ∨ s = s1 := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp s.2
  fin_cases a
  · left; exact Subtype.ext ha
  · right; exact Subtype.ext ha

private lemma sum_sec {R : Type*} [AddCommMonoid R] (f : Sec → R) : ∑ s, f s = f s0 + f s1 := by
  have : (Finset.univ : Finset Sec) = {s0, s1} := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact sec_cases s
  rw [this, Finset.sum_pair s01]

private lemma swap_s0 : Equiv.swap (0 : Fin 2) 1 • s0 = s1 := by
  apply Subtype.ext
  simp [s0, s1, Set.powersetCard.coe_smul]

private lemma swap_s1 : Equiv.swap (0 : Fin 2) 1 • s1 = s0 := by
  apply Subtype.ext
  simp [s0, s1, Set.powersetCard.coe_smul]

private lemma bonds : spinBonds (⊤ : SimpleGraph (Fin 2)) {0} = {((0 : Fin 2), (1 : Fin 2))} := by
  ext ⟨a, b⟩
  unfold spinBonds
  fin_cases a <;> fin_cases b <;> simp

private noncomputable def H2 := heisenberg (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 1

private lemma H2_apply (s t : Sec) : H2 s t =
    (if t = Equiv.swap (0 : Fin 2) 1 • s then 1 / 2 else 0) - (if s = t then 1 / 4 else 0) := by
  simp [H2, heisenberg, bonds, spinHalfBond]

private lemma H2_vals : H2 s0 s0 = -1/4 ∧ H2 s0 s1 = 1/2 ∧ H2 s1 s0 = 1/2 ∧ H2 s1 s1 = -1/4 := by
  simp only [H2_apply, swap_s0, swap_s1, s01, s01.symm]
  norm_num

/-- The total-spin Casimir on the two-site `r = 1` sector: `S² = 3/2 + 2 S₀·S₁`. -/
private noncomputable def Q2 : Matrix Sec Sec ℝ := (2 : ℝ) • H2 + (3 / 2 : ℝ) • 1

/-- The Marshall-signed singlet amplitudes. -/
private noncomputable def wS : Sec → ℝ := fun s => marshallSign ({0} : Finset (Fin 2)) s

private lemma wS_vals : wS s0 = -1 ∧ wS s1 = 1 := by
  constructor <;> simp [wS, marshallSign, s0, s1]

private lemma Q2_apply (s t : Sec) : Q2 s t = 2 * H2 s t + 3 / 2 * (1 : Matrix Sec Sec ℝ) s t := by
  simp [Q2]

private lemma Q2_singlet : Q2 *ᵥ wS = 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := H2_vals
  obtain ⟨w0, w1⟩ := wS_vals
  have o01 : (1 : Matrix Sec Sec ℝ) s0 s1 = 0 := one_apply_ne s01
  have o10 : (1 : Matrix Sec Sec ℝ) s1 s0 = 0 := one_apply_ne s01.symm
  funext s
  rcases sec_cases s with rfl | rfl <;>
    simp only [mulVec, dotProduct, sum_sec, Q2_apply, h00, h01, h10, h11, w0, w1,
      one_apply_eq, o01, o10, Pi.zero_apply] <;> norm_num

/-- **Witness.** All hypotheses hold on the two-site bond; the ground vector is a spin singlet. -/
example : ∃ v : Sec → ℝ, v ⬝ᵥ v = 1 ∧ H2 *ᵥ v = groundEnergy (complexMatrix H2) • v ∧
    (∀ j, 0 < marshallSign ({0} : Finset (Fin 2)) j * v j) ∧
    Q2 *ᵥ v = ((0 : ℝ) * (0 + 1)) • v :=
  lieb_mattis_marshall_ground_spin (⊤ : SimpleGraph (Fin 2)) SimpleGraph.connected_top
    {0} (by intro x y h; fin_cases x <;> fin_cases y <;> simp_all) (fun _ _ => 1)
    (fun _ _ _ => one_pos) 1 (by simp) Q2 wS 0
    (by rw [Q2, transpose_add, transpose_smul, transpose_smul, transpose_one,
          show H2ᵀ = H2 from heisenberg_isSymm _ _ _])
    ((Commute.refl H2).smul_right 2 |>.add_right ((Commute.one_right H2).smul_right _))
    LinearMap.id (Matrix.mulVecLin Q2) (by intro f; simp) Q2_singlet
    (by intro j; rw [wS, ← pow_two, marshallSign_sq]; norm_num)
    ⟨s0, by rw [wS, ← pow_two, marshallSign_sq]; norm_num⟩

/-- **Known answers.** Bond matrix entries, Marshall signs, and the singlet Casimir value. -/
example : H2 s0 s0 = -1 / 4 ∧ H2 s0 s1 = 1 / 2 ∧ wS s0 = -1 ∧ wS s1 = 1 ∧ Q2 *ᵥ wS = 0 :=
  ⟨H2_vals.1, H2_vals.2.1, wS_vals.1, wS_vals.2, Q2_singlet⟩

end Coelestis.CondensedMatter.LiebMattisMarshallGroundSpinTest
