import DFT.Lattice.TDDFT.Frozen
import Mathlib.Analysis.SpecialFunctions.Sqrt
import DFT.Lattice.Bridge.HubbardDimer
import DFT.Lattice.Spin.HubbardCertificates
import QM.ManyBody.Lattice.HubbardParticleHole

/-!
# CD-41 · Two additional Hubbard dimer eigenmodes

In the imported half-filled S_z=0 basis, the antisymmetric double-occupancy
mode has energy U. The upper eigenvalue of the symmetric double-occupancy
and separated-particle block is (U+sqrt(U²+16t²))/2. An explicit vector gives
this energy for nonzero hopping, by a matrix multiplication and the
quadratic characteristic identity of the block.
-/

namespace Coelestis.CondensedMatter

open Matrix DFT.Lattice.TDDFT

/-- Antisymmetric double occupancy is an exact eigenvector at energy U. -/
theorem hubbard_dimer_antisymmetric_double (t U : ℝ) :
    hubD t U *ᵥ ![1, 0, 0, -1] = U • (![1, 0, 0, -1] : Fin 4 → ℝ) := by
  ext i
  fin_cases i <;> simp [hubD, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.smul_apply] <;> ring

/-- The upper symmetric eigenmode has energy (U + √(U²+16t²))/2. -/
theorem hubbard_dimer_upper_symmetric {t : ℝ} (U : ℝ) (ht : t ≠ 0) :
    let E := (U + Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2
    let ψ : Fin 4 → ℝ := ![-E, 2 * t, 2 * t, -E]
    ψ ≠ 0 ∧ hubD t U *ᵥ ψ = E • ψ := by
  dsimp only
  set E := (U + Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2 with hE
  have hPoly : E ^ 2 - U * E - 4 * t ^ 2 = 0 := by
    rw [hE]
    nlinarith [Real.sq_sqrt (show 0 ≤ U ^ 2 + 16 * t ^ 2 by positivity)]
  constructor
  · intro hz
    have h := congrFun hz (1 : Fin 4)
    norm_num at h
    exact ht (by linarith)
  · ext i
    fin_cases i <;> simp [hubD, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.smul_apply]
    all_goals nlinarith

-- ==== appended: R-POOL-2 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## CD-10 restore: singlet character, S_z = 0 spectrum and non-degenerate ground state

In the imported S_z = 0 basis (configurations ↑₀↓₀, ↑₀↓₁, ↑₁↓₀, ↑₁↓₁), the
upstream singlet projector `PSD` fixes exactly the vectors with equal middle
components. With `c = √(U² + 16t²)` and `t ≠ 0`:

* the explicit ground state and both upper modes are spin singlets
  (`PSD` fixes them, `PTD` annihilates them);
* every eigenvalue of `hubD t U` is one of `(U - c)/2`, `0`, `U`,
  `(U + c)/2`, which completes the S_z = 0 spectrum with CD-10.5 and CD-41;
* the eigenspace of `(U - c)/2` is the line of the explicit ground state.

Proof: in the variables `a - d`, `b - c`, `a + d`, `b + c` the eigenvalue
equations decouple into `E (b - c) = 0`, `(U - E)(a - d) = 0` and a 2 × 2
block whose characteristic polynomial is `E² - U E - 4t²`.
-/

open DFT.Lattice.Bridge.HubbardDimer DFT.Lattice.Spin

/-- The explicit ground state and the two upper modes of the dimer are spin
singlets: the singlet projector fixes them and the triplet projector
annihilates them. -/
theorem hubbard_dimer_singlet_modes (t U : ℝ) :
    PSD *ᵥ hubDGround t U = hubDGround t U ∧ PTD *ᵥ hubDGround t U = 0 ∧
    PSD *ᵥ ![1, 0, 0, -1] = (![1, 0, 0, -1] : Fin 4 → ℝ) ∧
    PSD *ᵥ ![-((U + Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2), 2 * t, 2 * t,
      -((U + Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2)] =
      ![-((U + Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2), 2 * t, 2 * t,
        -((U + Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2)] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [PSD, PTD, hubDGround, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- Component form of the eigenvalue equation of the dimer. -/
private theorem hubD_eigen_components {t U E : ℝ} {v : Fin 4 → ℝ}
    (hEig : hubD t U *ᵥ v = E • v) :
    U * v 0 - t * v 1 - t * v 2 = E * v 0 ∧ -t * v 0 - t * v 3 = E * v 1 ∧
      -t * v 0 - t * v 3 = E * v 2 ∧ -t * v 1 - t * v 2 + U * v 3 = E * v 3 := by
  have h0 := congrFun hEig 0
  have h1 := congrFun hEig 1
  have h2 := congrFun hEig 2
  have h3 := congrFun hEig 3
  simp [hubD, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Completeness of the half-filled S_z = 0 spectrum of the Hubbard dimer:
for nonzero hopping every eigenvalue of `hubD t U` is the ground energy
`(U - c)/2`, the triplet energy `0`, the antisymmetric double-occupancy
energy `U` or the upper singlet energy `(U + c)/2`, with
`c = √(U² + 16t²)`. -/
theorem hubbard_dimer_spectrum {t U E : ℝ} (ht : t ≠ 0) {v : Fin 4 → ℝ} (hv : v ≠ 0)
    (hEig : hubD t U *ᵥ v = E • v) :
    E = E0 t U ∨ E = 0 ∨ E = U ∨ E = (U + cH t U) / 2 := by
  obtain ⟨e0, e1, e2, e3⟩ := hubD_eigen_components hEig
  by_cases hbc : v 1 = v 2
  · by_cases had : v 0 = v 3
    · -- symmetric block
      have ha : v 0 ≠ 0 := by
        intro ha
        apply hv
        have hb : t * v 1 = 0 := by
          rw [ha, ← hbc] at e0
          linarith
        have hb0 : v 1 = 0 := (mul_eq_zero.mp hb).resolve_left ht
        ext i; fin_cases i <;> simp <;> linarith
      have hq : (E ^ 2 - U * E - 4 * t ^ 2) * v 0 = 0 := by
        have h1' : E * v 1 = -2 * t * v 0 := by rw [← had] at e1; linarith
        have h0' : (U - E) * v 0 = 2 * t * v 1 := by rw [← hbc] at e0; linarith
        linear_combination (-E) * h0' + (-2 * t) * h1'
      have hq' : E ^ 2 - U * E - 4 * t ^ 2 = 0 := (mul_eq_zero.mp hq).resolve_right ha
      have hc := cH_sq (t := t) (U := U)
      have hroot : (2 * E - U - cH t U) * (2 * E - U + cH t U) = 0 := by nlinarith
      rcases mul_eq_zero.mp hroot with h | h
      · right; right; right; linarith
      · left; unfold E0; linarith
    · right; right; left
      have h : (U - E) * (v 0 - v 3) = 0 := by linear_combination e0 - e3
      have := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr had)
      linarith
  · right; left
    have h : E * (v 1 - v 2) = 0 := by linear_combination e2 - e1
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hbc)

/-- Non-degeneracy of the dimer ground state: for nonzero hopping every
eigenvector of `hubD t U` at the ground energy `(U - c)/2` is a multiple of
the explicit ground state. -/
theorem hubbard_dimer_ground_unique {t U : ℝ} (ht : t ≠ 0) {v : Fin 4 → ℝ}
    (hEig : hubD t U *ᵥ v = E0 t U • v) : ∃ k : ℝ, v = k • hubDGround t U := by
  obtain ⟨e0, e1, e2, e3⟩ := hubD_eigen_components hEig
  have hlt := abs_lt_cH (U := U) ht
  have hsub := cH_sub_pos (U := U) ht
  have hn := nH_pos (U := U) ht
  have hE0 : E0 t U < 0 := by unfold E0; linarith [le_abs_self U]
  have hUE : 0 < U - E0 t U := by unfold E0; linarith [neg_abs_le U]
  have hbc : v 1 = v 2 := by
    have h : E0 t U * (v 1 - v 2) = 0 := by linear_combination e2 - e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hE0.ne)
  have had : v 0 = v 3 := by
    have h : (U - E0 t U) * (v 0 - v 3) = 0 := by linear_combination e0 - e3
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hUE.ne')
  have hb : E0 t U * v 1 = -2 * t * v 0 := by rw [← had] at e1; linarith
  refine ⟨2 * v 0 * nH t U / (cH t U - U), ?_⟩
  have hb' : v 1 = 4 * t * v 0 / (cH t U - U) := by
    have hE0def : E0 t U = (U - cH t U) / 2 := rfl
    rw [hE0def] at hb
    field_simp
    linarith
  have hs0 : cH t U - U ≠ 0 := hsub.ne'
  have hn0 : nH t U ≠ 0 := hn.ne'
  ext i
  fin_cases i <;> simp [hubDGround]
  · field_simp
  · rw [hb']; field_simp; ring
  · rw [← hbc, hb']; field_simp; ring
  · rw [← had]; field_simp

-- ==== appended: R-CD10-CD13 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## CD-10 restore: η-pairing symmetry of the particle–hole symmetric Hubbard model

Setting: the upstream finite CAR Fock space `Fock (M + M)` of `M` sites with spin up and down
(lean_dft `QM.ManyBody`), the Hubbard Hamiltonian in particle–hole symmetric form
`hubbardHamPH t U = Σ_{xy,σ} t_xy c†_{xσ} c_{yσ} + Σ_x U_x (n_{x↑} - ½)(n_{x↓} - ½)` with real
symmetric hopping `t` that only connects a sublattice `A` with its complement (bipartite, no
site potentials on `t`'s diagonal inside a sublattice), and arbitrary site-dependent `U`.

Yang's pseudospin operators are `η⁺ = Σ_x ε_A(x) c†_{x↑} c†_{x↓}` (`ε_A = +1` on `A`, `-1` off
`A`), `η⁻ = (η⁺)†` and `η^z = ½ (N↑ + N↓ - M)`. Proved:

* `[η⁺, η⁻] = 2 η^z` (the η-`su(2)` algebra; no hypothesis);
* `hubbardHamPH t U` commutes with `η⁺`, `η⁻` and `η^z` (the η-pairing symmetry).

Proof: the upstream partial particle–hole transformation `phDn A` (Lieb 1989) is unitary, maps
`S⁺` to `η⁺` (`phDn_spinPlus`), `N↑` to `N↑` and `N↓` to `M - N↓`, so it maps `S^z` to `η^z`
and the spin algebra `[S⁺, S⁻] = 2 S^z` to the η algebra. It maps `hubbardHamPH t (-U)` to
`hubbardHamPH t U` (`phDn_hubbardHamPH` at `-U`), and `hubbardHamPH t (-U)` is `hubbardHam`
plus a constant, which commutes with `S⁺` (`hubbardHam_commute_spinPlus`). Conjugating that
commutation by `phDn A` gives the η⁺ symmetry; the η⁻ symmetry follows by taking adjoints,
since `hubbardHamPH t U` is Hermitian. Spin `SU(2)` (`hubbardHam_commute_spinPlus`, `…_spinMinus`,
`…_spinSq`) and the partial particle–hole map itself are upstream results (catalogue imports).
Not covered here: the full particle–hole transformation `c_{xσ} ↦ ε_A(x) c†_{xσ}` of both spins.
-/

section EtaPairing

open QM.ManyBody

variable {M : ℕ}

/-- Yang's staggered pair-creation operator `η⁺ = Σ_x ε_A(x) c†_{x↑} c†_{x↓}` for the sublattice
`A` (`ε_A = +1` on `A`, `-1` off `A`). -/
noncomputable def hubbardEtaPlus (A : Finset (Fin M)) : FockOp (M + M) :=
  ∑ x, sublatticeSign A x • (cre (upM x) * cre (dnM x))

/-- The pair-annihilation operator `η⁻ = (η⁺)†`. -/
noncomputable def hubbardEtaMinus (A : Finset (Fin M)) : FockOp (M + M) :=
  (hubbardEtaPlus A)ᴴ

/-- `η^z = ½ (N↑ + N↓ - M)` on `M` sites. -/
noncomputable def hubbardEtaZ : FockOp (M + M) :=
  (2⁻¹ : ℂ) • (numUp + numDn - (M : ℂ) • 1)

private lemma phDn_conj_commute (A : Finset (Fin M)) {X Y : FockOp (M + M)} (h : Commute X Y) :
    Commute (phDn A * X * (phDn A)ᴴ) (phDn A * Y * (phDn A)ᴴ) := by
  unfold Commute SemiconjBy
  rw [← phDn_conj_mul, ← phDn_conj_mul, h.eq]

private lemma hubbardHamPH_commute_spinPlus' (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    Commute (hubbardHamPH t U) spinPlus := by
  rw [hubbardHamPH_eq]
  exact (hubbardHam_commute_spinPlus _ _).add_left ((Commute.one_left _).smul_left _)

private lemma hubbardEtaPlus_eq (A : Finset (Fin M)) :
    hubbardEtaPlus A = phDn A * spinPlus * (phDn A)ᴴ := (phDn_spinPlus A).symm

private lemma hubbardEtaMinus_eq (A : Finset (Fin M)) :
    hubbardEtaMinus A = phDn A * spinMinus * (phDn A)ᴴ := by
  rw [hubbardEtaMinus, hubbardEtaPlus_eq, spinMinus_eq_conjTranspose]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma phDn_spinZ (A : Finset (Fin M)) :
    phDn A * spinZ * (phDn A)ᴴ = (hubbardEtaZ : FockOp (M + M)) := by
  rw [spinZ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, phDn_numUp,
    phDn_numDn, hubbardEtaZ]
  congr 1
  abel

/-- The η-pairing `su(2)` algebra `[η⁺, η⁻] = 2 η^z`. -/
theorem hubbardEta_commutator (A : Finset (Fin M)) :
    hubbardEtaPlus A * hubbardEtaMinus A - hubbardEtaMinus A * hubbardEtaPlus A =
      (2 : ℂ) • (hubbardEtaZ : FockOp (M + M)) := by
  rw [hubbardEtaPlus_eq, hubbardEtaMinus_eq, ← phDn_conj_mul, ← phDn_conj_mul, ← Matrix.sub_mul,
    ← Matrix.mul_sub, spinPlus_mul_spinMinus_sub, Matrix.mul_smul, Matrix.smul_mul, phDn_spinZ]

/-- **η-pairing symmetry.** For real symmetric hopping that only connects `A` with its complement,
the particle–hole symmetric Hubbard Hamiltonian commutes with `η⁺`, for every site-dependent `U`. -/
theorem hubbardHamPH_commute_etaPlus (A : Finset (Fin M)) {t : Matrix (Fin M) (Fin M) ℝ}
    (ht : t.IsSymm) (hbip : ∀ x y, t x y ≠ 0 → (x ∈ A ↔ y ∉ A)) (U : Fin M → ℝ) :
    Commute (hubbardHamPH t U) (hubbardEtaPlus A) := by
  have hH : hubbardHamPH t U = phDn A * hubbardHamPH t (-U) * (phDn A)ᴴ := by
    have h := phDn_hubbardHamPH A ht hbip (-U)
    rw [neg_neg] at h
    exact h.symm
  rw [hH, hubbardEtaPlus_eq]
  exact phDn_conj_commute A (hubbardHamPH_commute_spinPlus' t (-U))

/-- **η-pairing symmetry**, lowering part: under the same hypotheses `hubbardHamPH t U` commutes
with `η⁻`. -/
theorem hubbardHamPH_commute_etaMinus (A : Finset (Fin M)) {t : Matrix (Fin M) (Fin M) ℝ}
    (ht : t.IsSymm) (hbip : ∀ x y, t x y ≠ 0 → (x ∈ A ↔ y ∉ A)) (U : Fin M → ℝ) :
    Commute (hubbardHamPH t U) (hubbardEtaMinus A) := by
  have h := congrArg conjTranspose (hubbardHamPH_commute_etaPlus A ht hbip U).eq
  rw [conjTranspose_mul, conjTranspose_mul, (hubbardHamPH_isHermitian ht U).eq] at h
  exact h.symm

/-- `hubbardHamPH t U` commutes with `η^z` (conservation of the particle number), for every real
hopping `t` and site-dependent `U`. -/
theorem hubbardHamPH_commute_etaZ (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    Commute (hubbardHamPH t U) (hubbardEtaZ : FockOp (M + M)) := by
  have hUp : Commute (hubbardHamPH t U) numUp := by
    rw [hubbardHamPH_eq]
    exact (hubbardHam_commute_numUp _ _).add_left ((Commute.one_left _).smul_left _)
  have hDn : Commute (hubbardHamPH t U) numDn := by
    rw [hubbardHamPH_eq]
    exact (hubbardHam_commute_numDn _ _).add_left ((Commute.one_left _).smul_left _)
  exact ((hUp.add_right hDn).sub_right ((Commute.one_right _).smul_right _)).smul_right _

end EtaPairing

end Coelestis.CondensedMatter
