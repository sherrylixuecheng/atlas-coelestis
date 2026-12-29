import Coelestis.CondensedMatter.LiebMattisFerroIntra

/-!
CD-22 · Checks of the Lieb–Mattis theorem with ferromagnetic intra-sublattice bonds.

Model: three spins one half (`d = 2`), sublattice `A = {0}`, `B = {1, 2}`; antiferromagnetic
bonds `0–1`, `0–2` (`J = 1`, the star graph) and a ferromagnetic bond `1–2` inside `B`
(`K = -1`). This model is outside CD-22.17–CD-22.33, which have no intra-sublattice bonds.

Known answers:
* the coupling mask keeps `K` inside a sublattice and drops it between the sublattices;
* `S_A = 1/2`, `S_B = 1`, `n* = 1`: the ground level is a doublet of total spin `1/2`
  (dimension `N - 2n* + 1 = 2`), and the sectors `S^z = ±1/2` have equal ground energies;
* with `K = 0` the Hamiltonian is the CD-22 Hamiltonian `lmHeisenberg`;
* connectivity through a ferromagnetic bond: with the single antiferromagnetic bond `0–1`
  (site `2` has none, so the antiferromagnetic graph is not connected) and the ferromagnetic
  bond `1–2`, the graph of nonzero couplings is the path `0–1–2`, and the ground level is
  again a doublet of total spin `1/2`.

Non-vacuity: the star graph is connected and bipartite for `A = {0}`, `K = -1` is
ferromagnetic, and the path `0–1–2` is connected with each edge an antiferromagnetic bond or a
strictly ferromagnetic same-sublattice pair, so every hypothesis holds in both models.
-/

set_option autoImplicit false
open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite Coelestis.CondensedMatter

private abbrev d2 : Fin 3 → ℕ := fun _ => 2

/-- The starG graph with centre `0`. -/
private def starG : SimpleGraph (Fin 3) where
  Adj x y := x ≠ y ∧ (x = 0 ∨ y = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma star_connected : starG.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w => ?_⟩
  by_cases hw : w = 0
  · rw [hw]
  · exact SimpleGraph.Adj.reachable (G := starG) ⟨Ne.symm hw, Or.inl rfl⟩

private lemma star_hAB : ∀ x y : Fin 3, starG.Adj x y →
    (x ∈ ({0} : Finset (Fin 3)) ↔ y ∉ ({0} : Finset (Fin 3))) := by
  intro x y h
  obtain ⟨hne, h0⟩ := h
  fin_cases x <;> fin_cases y <;> simp_all

private lemma ferro_hK : ∀ x y : Fin 3, x ≠ y →
    (x ∈ ({0} : Finset (Fin 3)) ↔ y ∈ ({0} : Finset (Fin 3))) → (fun _ _ => (-1 : ℝ)) x y ≤ 0 :=
  fun _ _ _ _ => by norm_num

private lemma ns_val : min (∑ x ∈ ({0} : Finset (Fin 3)), (d2 x - 1))
    (∑ x ∈ ({0}ᶜ : Finset (Fin 3)), (d2 x - 1)) = 1 := by decide

-- Known answer: the mask keeps the ferromagnetic bond inside `B` and drops `A`–`B` pairs.
example (K : Fin 3 → Fin 3 → ℝ) :
    lmIntraCoupling {0} K 1 2 = K 1 2 ∧ lmIntraCoupling {0} K 0 1 = 0 := by
  simp [lmIntraCoupling]

-- Known answer: with `K = 0` the Hamiltonian is the CD-22 Hamiltonian.
example : lmLMHam d2 starG {0} (fun _ _ => 1) 0 = lmHeisenberg (d := d2) starG {0} (fun _ _ => 1) :=
  lm_ferro_reduces starG {0} _

-- Known answer: with the ferromagnetic bond inside `B`, the ground level is a doublet.
example : Module.finrank ℝ (Module.End.eigenspace
    (Matrix.toLin' (lmLMHam d2 starG {0} (fun _ _ => 1) (fun _ _ => -1)))
    (lmGroundOf (lmLMHam d2 starG {0} (fun _ _ => 1) (fun _ _ => -1)) 1)) = 2 := by
  have h := lm_ferro_ground_degeneracy (d := d2) starG {0} star_hAB
    (fun _ _ => 1) (fun _ _ _ => one_pos) (fun _ _ => -1) ferro_hK starG star_connected
    (fun _ _ h => Or.inl h) (fun _ => le_rfl)
  rw [show lmGroundOf (lmLMHam d2 starG {0} (fun _ _ => 1) (fun _ _ => -1)) 1 =
      lmGroundOf (lmLMHam d2 starG {0} (fun _ _ => 1) (fun _ _ => -1))
        (min (∑ x ∈ ({0} : Finset (Fin 3)), (d2 x - 1))
          (∑ x ∈ ({0}ᶜ : Finset (Fin 3)), (d2 x - 1))) by rw [ns_val], h]
  decide

-- Known answer: the sectors `S^z = 1/2` (`n = 1`) and `S^z = -1/2` (`n = 2`) are degenerate.
example : lmGroundOf (lmLMHam d2 starG {0} (fun _ _ => 1) (fun _ _ => -1)) 2 =
    lmGroundOf (lmLMHam d2 starG {0} (fun _ _ => 1) (fun _ _ => -1)) 1 := by
  have h := lm_ferro_multiplet_energy (d := d2) starG {0} star_hAB
    (fun _ _ => 1) (fun _ _ _ => one_pos) (fun _ _ => -1) ferro_hK starG star_connected
    (fun _ _ h => Or.inl h) (fun _ => le_rfl)
  simp only [ns_val] at h
  exact h 2 (by norm_num) (by decide)

-- Known answer: every ground vector has total spin `1/2`, Casimir `3/4`.
example (v : LMCfg d2 → ℝ)
    (hE : lmLMHam d2 starG {0} (fun _ _ => 1) (fun _ _ => -1) *ᵥ v =
      lmGroundOf (lmLMHam d2 starG {0} (fun _ _ => 1) (fun _ _ => -1)) 1 • v) :
    lmCasimir d2 *ᵥ v = (3 / 4 : ℝ) • v := by
  have h := lm_ferro_ground_spin (d := d2) starG {0} star_hAB
    (fun _ _ => 1) (fun _ _ _ => one_pos) (fun _ _ => -1) ferro_hK starG star_connected
    (fun _ _ h => Or.inl h) (fun _ => le_rfl)
  simp only [ns_val] at h
  rw [h v hE]
  have hS : lmSpinMax d2 = 3 / 2 := by
    simp only [lmSpinMax, Fin.sum_univ_three, d2]
    norm_num
  rw [hS]
  norm_num

/-- The single antiferromagnetic bond `0–1`. -/
private def edgeG : SimpleGraph (Fin 3) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  symm := ⟨fun _ _ h => h.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> exact absurd h2 (by decide)⟩

/-- The path `0–1–2`, the star with centre `1`. -/
private def pathG : SimpleGraph (Fin 3) where
  Adj x y := x ≠ y ∧ (x = 1 ∨ y = 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma path_connected : pathG.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun w => ?_⟩
  by_cases hw : w = 1
  · rw [hw]
  · exact SimpleGraph.Adj.reachable (G := pathG) ⟨Ne.symm hw, Or.inl rfl⟩

private lemma edge_hAB : ∀ x y : Fin 3, edgeG.Adj x y →
    (x ∈ ({0} : Finset (Fin 3)) ↔ y ∉ ({0} : Finset (Fin 3))) := by
  intro x y h
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> subst hx hy <;> decide

private lemma path_hcov : ∀ x y : Fin 3, pathG.Adj x y → edgeG.Adj x y ∨
    ((x ∈ ({0} : Finset (Fin 3)) ↔ y ∈ ({0} : Finset (Fin 3))) ∧
      ((fun _ _ => (-1 : ℝ)) x y < 0 ∨ (fun _ _ => (-1 : ℝ)) y x < 0)) := by
  intro x y h
  obtain ⟨hne, h1⟩ := h
  fin_cases x <;> fin_cases y <;> simp_all [edgeG]

-- Known answer: connected only through the ferromagnetic bond `1–2`, the ground level is a
-- doublet.
example : Module.finrank ℝ (Module.End.eigenspace
    (Matrix.toLin' (lmLMHam d2 edgeG {0} (fun _ _ => 1) (fun _ _ => -1)))
    (lmGroundOf (lmLMHam d2 edgeG {0} (fun _ _ => 1) (fun _ _ => -1)) 1)) = 2 := by
  have h := lm_ferro_ground_degeneracy (d := d2) edgeG {0} edge_hAB
    (fun _ _ => 1) (fun _ _ _ => one_pos) (fun _ _ => -1) ferro_hK pathG path_connected
    path_hcov (fun _ => le_rfl)
  rw [show lmGroundOf (lmLMHam d2 edgeG {0} (fun _ _ => 1) (fun _ _ => -1)) 1 =
      lmGroundOf (lmLMHam d2 edgeG {0} (fun _ _ => 1) (fun _ _ => -1))
        (min (∑ x ∈ ({0} : Finset (Fin 3)), (d2 x - 1))
          (∑ x ∈ ({0}ᶜ : Finset (Fin 3)), (d2 x - 1))) by rw [ns_val], h]
  decide

-- Known answer: in the same model every ground vector has total spin `1/2`, Casimir `3/4`.
example (v : LMCfg d2 → ℝ)
    (hE : lmLMHam d2 edgeG {0} (fun _ _ => 1) (fun _ _ => -1) *ᵥ v =
      lmGroundOf (lmLMHam d2 edgeG {0} (fun _ _ => 1) (fun _ _ => -1)) 1 • v) :
    lmCasimir d2 *ᵥ v = (3 / 4 : ℝ) • v := by
  have h := lm_ferro_ground_spin (d := d2) edgeG {0} edge_hAB
    (fun _ _ => 1) (fun _ _ _ => one_pos) (fun _ _ => -1) ferro_hK pathG path_connected
    path_hcov (fun _ => le_rfl)
  simp only [ns_val] at h
  rw [h v hE]
  have hS : lmSpinMax d2 = 3 / 2 := by
    simp only [lmSpinMax, Fin.sum_univ_three, d2]
    norm_num
  rw [hS]
  norm_num
