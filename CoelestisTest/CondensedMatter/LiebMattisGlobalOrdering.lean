import Coelestis.CondensedMatter.LiebMattisGlobalOrdering

/-!
CD-22 · Checks of the Lieb–Mattis global ground sector and spin-level ordering.

Known answers on the antiferromagnetic spin-half dimer `Fin 2` with `A = {0}` and unit
exchange:
* `r* = min(|A|, |B|) = 1`, and that sector has `S^z = |S_A - S_B| = 0`;
* the fully polarized sector (no down spin) is one-dimensional with energy `J/4 = 1/4`
  (the triplet value of `S_0 · S_1`).

Non-vacuity: the dimer satisfies every hypothesis of the headline theorems. The strict part
of `lieb_mattis_global_ground` then places the ground energy of the `S^z = 0` sector strictly
below the triplet energy `1/4`, and `lieb_mattis_sector_energy_order` gives the same strict
inequality between the two sector ground energies.
-/

set_option autoImplicit false
open Matrix QM.ManyBody QM.ManyBody.Marshall QM.Finite Coelestis.CondensedMatter

private lemma dimer_hAB : ∀ x y : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj x y →
    (x ∈ ({0} : Finset (Fin 2)) ↔ y ∉ ({0} : Finset (Fin 2))) := by decide

private lemma dimer_min : min ({0} : Finset (Fin 2)).card ({0}ᶜ : Finset (Fin 2)).card = 1 := by
  decide

-- Known answer: the dimer's ground sector is `r* = 1`, with `S^z = 0`.
example : min ({0} : Finset (Fin 2)).card ({0}ᶜ : Finset (Fin 2)).card = 1 ∧
    liebMattisSz (Fin 2) 1 = 0 := by
  refine ⟨dimer_min, ?_⟩
  simp only [liebMattisSz, Fintype.card_fin]
  norm_num

private instance : Subsingleton (SpinSector (Fin 2) 0) :=
  ⟨fun s t => Subtype.ext (by
    rw [Finset.card_eq_zero.mp s.2, Finset.card_eq_zero.mp t.2])⟩

-- Known answer: the fully polarized dimer has energy `1/4`.
private lemma dimer_polarized :
    heisenberg (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => (1 : ℝ)) 0 *ᵥ (fun _ => 1) =
      (1 / 4 : ℝ) • (fun _ => (1 : ℝ)) := by
  have hb : spinBonds (⊤ : SimpleGraph (Fin 2)) {0} = {((0 : Fin 2), (1 : Fin 2))} := by
    ext ⟨a, b⟩
    simp only [spinBonds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      SimpleGraph.top_adj, Prod.mk.injEq]
    fin_cases a <;> fin_cases b <;> simp
  funext s
  have hsw : ∀ t : SpinSector (Fin 2) 0, Equiv.swap (0 : Fin 2) 1 • t = t :=
    fun t => Subsingleton.elim _ _
  simp only [mulVec, dotProduct, mul_one, heisenberg, hb, Finset.sum_singleton, one_mul,
    spinHalfBond, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_subsingleton _ s, hsw]
  norm_num

-- Non-vacuity and a derived known answer: the `S^z = 0` sector ground energy of the
-- dimer lies strictly below the triplet energy `1/4`.
example : groundEnergy (complexMatrix
      (heisenberg (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => (1 : ℝ))
        (min ({0} : Finset (Fin 2)).card ({0}ᶜ : Finset (Fin 2)).card))) < 1 / 4 := by
  obtain ⟨-, hlt⟩ := lieb_mattis_global_ground (⊤ : SimpleGraph (Fin 2))
    SimpleGraph.connected_top {0} dimer_hAB (fun _ _ => (1 : ℝ)) (fun _ _ _ => one_pos)
  refine hlt 0 (by rw [dimer_min]; norm_num) (fun _ => 1) (1 / 4) ?_ dimer_polarized
  intro h
  have h0 := congrFun h ⟨∅, show (∅ : Finset (Fin 2)).card = 0 from Finset.card_empty⟩
  norm_num at h0

-- Non-vacuity of the sector ordering: on the dimer, `E_1 < E_0`.
example : groundEnergy (complexMatrix
      (heisenberg (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => (1 : ℝ)) 1)) <
    groundEnergy (complexMatrix
      (heisenberg (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => (1 : ℝ)) 0)) :=
  (lieb_mattis_sector_energy_order (⊤ : SimpleGraph (Fin 2)) SimpleGraph.connected_top {0}
    dimer_hAB (fun _ _ => (1 : ℝ)) (fun _ _ _ => one_pos)).1 0 (by rw [dimer_min])

-- Non-vacuity of the spin levels: the fully polarized sector of the dimer has a
-- normalized ground vector of total spin one, `S(S+1) = 2`.
example : ∃ v : SpinSector (Fin 2) 0 → ℝ, v ⬝ᵥ v = 1 ∧
    liebMattisCasimir (Fin 2) 0 *ᵥ v = (2 : ℝ) • v := by
  obtain ⟨⟨v, hv, -, -, hC⟩, -⟩ := lieb_mattis_spin_level (⊤ : SimpleGraph (Fin 2))
    SimpleGraph.connected_top {0} dimer_hAB (fun _ _ => (1 : ℝ)) (fun _ _ _ => one_pos) 0
    (by rw [dimer_min]; norm_num)
  refine ⟨v, hv, ?_⟩
  rw [hC]
  congr 1
  simp only [liebMattisSz, Fintype.card_fin]
  norm_num
