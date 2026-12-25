import Coelestis.CondensedMatter.LiebMattisSpinSOrdering

/-!
CD-22 · Checks of the Lieb–Mattis theorem for arbitrary site spins.

Known answers on the antiferromagnetic spin-one dimer (`d x = 3`, `A = {0}`, unit exchange):
* the maximal total spin is `Σ S_x = 2`, and `n* = min(2 S_A, 2 S_B) = 2`, the sector
  `S^z = 0 = |S_A - S_B|`;
* the fully polarized sector `n = 0` is the single configuration `(0, 0)`, with energy
  `S_0 · S_1 = 1 · 1 = 1`.

Non-vacuity: the dimer satisfies every hypothesis of the headline theorems. The strict part of
`lm_spin_s_global_ground` then places the `S^z = 0` ground energy strictly below `1`, and
`lm_spin_s_sector_order` gives `E_1 < E_0` and `E_2 < E_1`. By `lm_spin_s_ground_casimir`
the `S^z = 0` ground vector is a singlet (Casimir `0`).
-/

set_option autoImplicit false
open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite Coelestis.CondensedMatter

private abbrev d3 : Fin 2 → ℕ := fun _ => 3

/-- The configuration with lowering counts `a` on site `0` and `b` on site `1`. -/
private def cfg (a b : Fin 3) : LMCfg d3 := fun x => (![a, b] x : Fin 3)

private lemma dimer_hAB : ∀ x y : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj x y →
    (x ∈ ({0} : Finset (Fin 2)) ↔ y ∉ ({0} : Finset (Fin 2))) := by decide

private lemma dimer_ns : min (∑ x ∈ ({0} : Finset (Fin 2)), (d3 x - 1))
    (∑ x ∈ ({0}ᶜ : Finset (Fin 2)), (d3 x - 1)) = 2 := by decide

-- Known answers: `Σ S_x = 2` and `n* = 2`.
example : lmSpinMax d3 = 2 := by
  simp only [lmSpinMax, Fin.sum_univ_two, d3]
  norm_num

example : min (∑ x ∈ ({0} : Finset (Fin 2)), (d3 x - 1))
    (∑ x ∈ ({0}ᶜ : Finset (Fin 2)), (d3 x - 1)) = 2 := dimer_ns

private def top : LMSector d3 0 := ⟨(cfg 0 0), by simp [cfg, Fin.sum_univ_two]⟩

private instance : Subsingleton (LMSector d3 0) :=
  ⟨fun s t => Subtype.ext (funext fun x => by
    have hs := s.2
    have ht := t.2
    rw [Fintype.sum_eq_zero_iff_of_nonneg (fun _ => Nat.zero_le _)] at hs ht
    exact Fin.ext ((congrFun hs x).trans (congrFun ht x).symm))⟩

private lemma bonds : spinBonds (⊤ : SimpleGraph (Fin 2)) {0} = {((0 : Fin 2), (1 : Fin 2))} := by
  ext ⟨a, b⟩
  simp only [spinBonds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    SimpleGraph.top_adj, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> simp

-- Known answer: the polarized sector has energy `1`.
private lemma polarized :
    lmSectorHam (d := d3) ⊤ {0} (fun _ _ => 1) 0 *ᵥ (fun _ => 1) = (1 : ℝ) • (fun _ => 1) := by
  funext s
  rw [Subsingleton.elim s top]
  simp only [mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul, one_mul]
  rw [Fintype.sum_subsingleton _ top]
  simp only [lmSectorHam, lm_heisenberg_apply, bonds, Finset.sum_singleton, one_mul]
  rw [lm_bond_apply (by decide)]
  simp [cfg, spinZ, spinPlus, spinMinus, top]
  norm_num

-- Non-vacuity and a derived known answer: the `S^z = 0` ground energy lies below `1`.
example : lmGround (d := d3) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 2 < 1 := by
  obtain ⟨-, hlt⟩ := lm_spin_s_global_ground (d := d3) (⊤ : SimpleGraph (Fin 2))
    SimpleGraph.connected_top {0} dimer_hAB (fun _ _ => 1) (fun _ _ _ => one_pos)
    (fun _ => by norm_num [d3])
  have h := hlt 0 (by rw [dimer_ns]; norm_num) (fun _ => 1) 1
    (fun h => by have := congrFun h top; simp at this) polarized
  rwa [dimer_ns] at h

-- Non-vacuity: strict sector ordering `E_2 < E_1 < E_0`.
example : lmGround (d := d3) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 2 <
      lmGround (d := d3) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 1 ∧
    lmGround (d := d3) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 1 <
      lmGround (d := d3) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 0 := by
  obtain ⟨hdown, -⟩ := lm_spin_s_sector_order (d := d3) (⊤ : SimpleGraph (Fin 2))
    SimpleGraph.connected_top {0} dimer_hAB (fun _ _ => 1) (fun _ _ _ => one_pos)
    (fun _ => by norm_num [d3])
  exact ⟨hdown 1 (by rw [dimer_ns]), hdown 0 (by rw [dimer_ns]; norm_num)⟩

-- Non-vacuity: the `S^z = 0` ground vector is a singlet.
example : ∃ v : LMCfg d3 → ℝ, v ≠ 0 ∧ lmCasimir d3 *ᵥ v = 0 := by
  obtain ⟨⟨u, hu1, hu, -⟩, -⟩ := lm_marshall_spin_s (d := d3) (⊤ : SimpleGraph (Fin 2))
    SimpleGraph.connected_top {0} dimer_hAB (fun _ _ => 1) (fun _ _ _ => one_pos)
    (fun _ => by norm_num [d3]) 2 (by simp [cfg, Fin.sum_univ_two])
  refine ⟨lmExt u, fun h => ?_, ?_⟩
  · have hu0 : u = 0 := funext fun c => by
      have := congrFun h c.1
      simpa [lmExt, c.2] using this
    rw [hu0] at hu1
    simp at hu1
  · have hc := lm_spin_s_ground_casimir (d := d3) (⊤ : SimpleGraph (Fin 2))
      SimpleGraph.connected_top {0} dimer_hAB (fun _ _ => 1) (fun _ _ _ => one_pos)
      (fun _ => by norm_num [d3]) 2 (by decide) (by decide)
      (fun c hc => by by_contra h; exact hc (dif_neg h)) (lm_ext_eigen _ _ _ hu)
    have hS : lmSpinMax d3 = 2 := by
      simp only [lmSpinMax, Fin.sum_univ_two, d3]
      norm_num
    rw [hc, hS]
    norm_num
