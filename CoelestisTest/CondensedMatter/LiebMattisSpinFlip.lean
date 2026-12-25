import Coelestis.CondensedMatter.LiebMattisSpinFlip

/-!
CD-22 · Checks of the spin-flip symmetry and the magnetization range of a multiplet.

Known answers on the spin-half dimer `Fin 2` with `A = {0}` and unit exchange:
* the spin flip sends the all-up configuration (no down spin) to the all-down one;
* the all-down sector (two down spins) is one-dimensional with energy `1/4`.

Non-vacuity: the dimer satisfies the hypotheses of the two-sided strict theorem, which puts the
`S^z = 0` ground energy strictly below the all-down energy `1/4`; the fully polarized vector of
Casimir eigenvalue `2 = 1 · 2` satisfies the magnetization bound `|S^z| ≤ 1`; the spin-level
theorem bounds the sector-0 ground energy by the energy `1/4` of that spin-1 vector.
-/

set_option autoImplicit false
open Matrix QM.ManyBody QM.ManyBody.Marshall QM.Finite Coelestis.CondensedMatter

private lemma dimer_hAB' : ∀ x y : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj x y →
    (x ∈ ({0} : Finset (Fin 2)) ↔ y ∉ ({0} : Finset (Fin 2))) := by decide

private lemma dimer_min' :
    min ({0} : Finset (Fin 2)).card ({0}ᶜ : Finset (Fin 2)).card = 1 := by decide

private def allUp : SpinSector (Fin 2) 0 :=
  ⟨∅, show (∅ : Finset (Fin 2)).card = 0 from Finset.card_empty⟩

-- Known answer: flipping the all-up configuration gives all sites down.
example : (liebMattisFlip (V := Fin 2) (r := 0) (by decide) allUp).val = Finset.univ := by
  change (∅ : Finset (Fin 2))ᶜ = Finset.univ
  simp

private instance : Subsingleton (SpinSector (Fin 2) 2) :=
  ⟨fun s t => Subtype.ext (by
    rw [Finset.eq_univ_of_card s.val (by rw [Set.powersetCard.mem_iff.mp s.2]; rfl),
      Finset.eq_univ_of_card t.val (by rw [Set.powersetCard.mem_iff.mp t.2]; rfl)])⟩

private instance : Subsingleton (SpinSector (Fin 2) 0) :=
  ⟨fun s t => Subtype.ext (by
    rw [Finset.card_eq_zero.mp s.2, Finset.card_eq_zero.mp t.2])⟩

private lemma dimer_bonds :
    spinBonds (⊤ : SimpleGraph (Fin 2)) {0} = {((0 : Fin 2), (1 : Fin 2))} := by
  ext ⟨a, b⟩
  simp only [spinBonds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    SimpleGraph.top_adj, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> simp

-- Known answer: the all-down dimer has energy `1/4`.
private lemma dimer_all_down :
    heisenberg (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => (1 : ℝ)) 2 *ᵥ (fun _ => 1) =
      (1 / 4 : ℝ) • (fun _ => (1 : ℝ)) := by
  funext s
  have hsw : ∀ t : SpinSector (Fin 2) 2, Equiv.swap (0 : Fin 2) 1 • t = t :=
    fun t => Subsingleton.elim _ _
  simp only [mulVec, dotProduct, mul_one, heisenberg, dimer_bonds, Finset.sum_singleton,
    one_mul, spinHalfBond, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_subsingleton _ s, hsw]
  norm_num

private lemma dimer_polarized' :
    heisenberg (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => (1 : ℝ)) 0 *ᵥ (fun _ => 1) =
      (1 / 4 : ℝ) • (fun _ => (1 : ℝ)) := by
  funext s
  have hsw : ∀ t : SpinSector (Fin 2) 0, Equiv.swap (0 : Fin 2) 1 • t = t :=
    fun t => Subsingleton.elim _ _
  simp only [mulVec, dotProduct, mul_one, heisenberg, dimer_bonds, Finset.sum_singleton,
    one_mul, spinHalfBond, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_subsingleton _ s, hsw]
  norm_num

private lemma ones_ne_zero : (fun _ : SpinSector (Fin 2) 0 => (1 : ℝ)) ≠ 0 := by
  intro h
  have := congrFun h allUp
  norm_num at this

-- Non-vacuity of the two-sided theorem: the all-down sector lies strictly above `E_1`.
example : groundEnergy (complexMatrix
      (heisenberg (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => (1 : ℝ))
        (min ({0} : Finset (Fin 2)).card ({0}ᶜ : Finset (Fin 2)).card))) < 1 / 4 := by
  refine lieb_mattis_global_ground_two_sided (⊤ : SimpleGraph (Fin 2))
    SimpleGraph.connected_top {0} dimer_hAB' (fun _ _ => (1 : ℝ)) (fun _ _ _ => one_pos) 2
    (by decide) (Or.inr (by rw [dimer_min']; decide)) (fun _ => 1) (1 / 4) ?_ dimer_all_down
  intro h
  have := congrFun h ⟨Finset.univ, show (Finset.univ : Finset (Fin 2)).card = 2 from rfl⟩
  norm_num at this

private lemma casimir_zero : liebMattisCasimir (Fin 2) 0 *ᵥ (fun _ => 1) =
    ((1 : ℝ) * (1 + 1)) • (fun _ => (1 : ℝ)) := by
  simp only [liebMattisCasimir, liebMattisSz, Fintype.card_fin, smul_mulVec, one_mulVec]
  norm_num

-- Non-vacuity and known answer of the magnetization bound: `|S^z| = 1 ≤ S = 1`.
example : |liebMattisSz (Fin 2) 0| ≤ 1 :=
  lieb_mattis_casimir_sz_bound 0 _ ones_ne_zero 1 zero_le_one casimir_zero

-- Non-vacuity of the spin-level theorem: `E_0 ≤ 1/4`.
example : groundEnergy (complexMatrix
      (heisenberg (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => (1 : ℝ)) 0)) ≤ 1 / 4 := by
  refine lieb_mattis_spin_level_all_sectors (⊤ : SimpleGraph (Fin 2)) SimpleGraph.connected_top
    {0} dimer_hAB' (fun _ _ => (1 : ℝ)) (fun _ _ _ => one_pos) 0 (by rw [dimer_min']; norm_num)
    0 (fun _ => 1) (1 / 4) ones_ne_zero dimer_polarized' ?_
  rw [casimir_zero]
  simp only [liebMattisSz, Fintype.card_fin]
  norm_num
