import Coelestis.CondensedMatter.LiebMattisSpinSLevels

/-!
CD-22 · Checks of the spin-S level bounds.

Known answers on two spin-one sites (`d x = 3`, `Σ S_x = 2`):
* the all-top vector `Ω` has Casimir eigenvalue `S(S+1) = 2 · 3 = 6`, the maximal spin;
* consequently it saturates `|S^z| ≤ S` (`|2| ≤ 2`);
* the fully polarized sector contains no vector of total spin one, since `|S^z| = 2 > 1`.

Non-vacuity: `lm_spin_s_spin_level` applies to the antiferromagnetic dimer at `n = 2`
(`S = 0`): every singlet eigenvector, in any sector, has energy at least the `S^z = 0` ground
energy. The singlet ground vector of that sector satisfies all of its hypotheses.
-/

set_option autoImplicit false
open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite Coelestis.CondensedMatter

private abbrev d3 : Fin 2 → ℕ := fun _ => 3
private lemma hd3 : ∀ x, 1 ≤ d3 x := fun _ => by norm_num [d3]

private lemma spinMax : lmSpinMax d3 = 2 := by
  simp only [lmSpinMax, Fin.sum_univ_two, d3]
  norm_num

private lemma omega_supp : ∀ c, lmOmega hd3 c ≠ 0 → ∑ x, (c x : ℕ) = 0 := by
  intro c hc
  have : c = lmTop hd3 := by by_contra h; simp [lmOmega, h] at hc
  subst this
  simp [lmTop]

-- Known answer: `C Ω = 6 Ω` on two spin-one sites.
private lemma casimir_omega : lmCasimir d3 *ᵥ lmOmega hd3 = (6 : ℝ) • lmOmega hd3 := by
  have hP : lmTotPlus d3 *ᵥ lmOmega hd3 = 0 := by
    rw [lm_totPlus_split ({0} : Finset (Fin 2)), add_mulVec, lm_subPlus_omega, lm_subPlus_omega,
      add_zero]
  have hZ := lm_totZ_of_supp omega_supp
  rw [spinMax] at hZ
  unfold lmCasimir
  rw [add_mulVec, ← mulVec_mulVec, hP, mulVec_zero, zero_add, ← mulVec_mulVec, add_mulVec,
    one_mulVec, hZ, mulVec_add, mulVec_smul, hZ]
  ext c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

-- Known answer: `Ω` saturates `|S^z| ≤ S` with `S = 2`.
example : |lmSpinMax d3 - ((0 : ℕ) : ℝ)| ≤ 2 :=
  lm_spin_s_casimir_sz_bound omega_supp (lm_omega_ne_zero hd3) 2 (by norm_num)
    (by rw [casimir_omega]; norm_num)

-- Derived known answer: no vector of the polarized sector has total spin one.
example (v : LMCfg d3 → ℝ) (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = 0) (hvne : v ≠ 0) :
    lmCasimir d3 *ᵥ v ≠ ((1 : ℝ) * (1 + 1)) • v := by
  intro hC
  have h := lm_spin_s_casimir_sz_bound hv hvne 1 (by norm_num) hC
  rw [spinMax] at h
  norm_num at h

private lemma dimer_hAB : ∀ x y : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj x y →
    (x ∈ ({0} : Finset (Fin 2)) ↔ y ∉ ({0} : Finset (Fin 2))) := by decide

-- Non-vacuity: at `n = 2` (`S = 0`) the singlet ground vector satisfies every hypothesis of
-- `lm_spin_s_spin_level` (sector support, nonzero, eigenvector, Casimir `0 = S(S+1)`).
example : ∃ v : LMCfg d3 → ℝ, (∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = 2) ∧ v ≠ 0 ∧
    lmCasimir d3 *ᵥ v = ((lmSpinMax d3 - 2) * (lmSpinMax d3 - 2 + 1)) • v ∧
    lmHeisenberg (d := d3) ⊤ {0} (fun _ _ => 1) *ᵥ v =
      lmGround (d := d3) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 2 • v := by
  obtain ⟨⟨u, hu1, hu, -⟩, -⟩ := lm_marshall_spin_s (d := d3) (⊤ : SimpleGraph (Fin 2))
    SimpleGraph.connected_top {0} dimer_hAB (fun _ _ => 1) (fun _ _ _ => one_pos)
    (fun _ => by norm_num [d3]) 2 (by simp [Fin.sum_univ_two])
  have hs : ∀ c, lmExt u c ≠ 0 → ∑ x, (c x : ℕ) = 2 :=
    fun c hc => by by_contra h; exact hc (dif_neg h)
  have hne : lmExt u ≠ 0 := by
    intro h
    have hu0 : u = 0 := funext fun c => by
      have := congrFun h c.1
      simpa [lmExt, c.2] using this
    rw [hu0] at hu1
    simp at hu1
  have hE := lm_ext_eigen _ _ _ hu
  have hC := lm_spin_s_ground_casimir (d := d3) (⊤ : SimpleGraph (Fin 2))
    SimpleGraph.connected_top {0} dimer_hAB (fun _ _ => 1) (fun _ _ _ => one_pos)
    (fun _ => by norm_num [d3]) 2 (by decide) (by decide) hs hE
  refine ⟨lmExt u, hs, hne, ?_, hE⟩
  rw [hC]
  norm_num

-- Known answer: on a spin-one site `S_x · S_x = S_x (S_x + 1) = 2`.
example : lmBond (d := d3) 0 0 = (2 : ℝ) • (1 : Matrix (LMCfg d3) (LMCfg d3) ℝ) := by
  rw [lm_bond_self]
  norm_num [d3]

-- Known answer: the bond-sum form of `(S_0 + S_1)²` takes the value `S(S+1) = 6` on the
-- fully polarized state of the spin-one dimer (`S = 2`).
example : (∑ x, ∑ y, lmBond (d := d3) x y) *ᵥ lmOmega hd3 = (6 : ℝ) • lmOmega hd3 := by
  rw [← lm_casimir_eq_bond_sum, casimir_omega]

-- Known answer: since `C` commutes with `S^z`, `C (S^z Ω) = 2 · 6 Ω` on the polarized state
-- of the spin-one dimer (`S^z Ω = 2 Ω`, `C Ω = 6 Ω`).
example : lmCasimir d3 *ᵥ (lmTotZ d3 *ᵥ lmOmega hd3) = (12 : ℝ) • lmOmega hd3 := by
  rw [mulVec_mulVec, lm_casimir_commute_z, ← mulVec_mulVec, casimir_omega, mulVec_smul,
    lm_totZ_of_supp omega_supp, spinMax, smul_smul]
  norm_num

-- Non-vacuity of the hypotheses `2n ≤ Σ(d x - 1)`, `d x ≥ 1` on the spin-one dimer: every
-- eigenvector of total spin `2` (Casimir `6 = 2 · 3`), with no restriction on its
-- magnetization, has energy at least the polarized sector ground energy `E_0`.
example (v : LMCfg d3 → ℝ) (a : ℝ) (hv : v ≠ 0)
    (hE : lmHeisenberg (d := d3) ⊤ {0} (fun _ _ => 1) *ᵥ v = a • v)
    (hC : lmCasimir d3 *ᵥ v = (6 : ℝ) • v) :
    lmGround (d := d3) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 0 ≤ a := by
  have h := lm_spin_s_spin_level_general (d := d3) (⊤ : SimpleGraph (Fin 2)) {0}
    (fun _ _ => 1) 0 (by norm_num) hd3
  refine h v a hv hE ?_
  rw [hC, spinMax]
  norm_num
