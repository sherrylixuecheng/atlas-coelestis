import Coelestis.CondensedMatter.LiebMattisSpinSMultiplet

/-!
CD-22 · Checks of the Lieb–Mattis ground multiplet for arbitrary site spins.

Known answers:
* spin one on site `0` and spin one half on site `1` (`d = ![3, 2]`, `A = {0}`): `N = 3`,
  `n* = 1`, ground spin `|1 - 1/2| = 1/2`, so the ground level is a doublet (dimension `2`),
  and the sectors `n = 1, 2` (`S^z = ±1/2`) have equal ground energies;
* two spins one (`d = 3`): ground spin `0`, a nondegenerate singlet (dimension `1`).

Non-vacuity: both dimers (`⊤` on `Fin 2`, unit exchange) satisfy every hypothesis.
-/

set_option autoImplicit false
open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite Coelestis.CondensedMatter

private abbrev d32 : Fin 2 → ℕ := ![3, 2]
private abbrev d33 : Fin 2 → ℕ := fun _ => 3

private lemma dimer_hAB : ∀ x y : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj x y →
    (x ∈ ({0} : Finset (Fin 2)) ↔ y ∉ ({0} : Finset (Fin 2))) := by decide

private lemma ns32 : min (∑ x ∈ ({0} : Finset (Fin 2)), (d32 x - 1))
    (∑ x ∈ ({0}ᶜ : Finset (Fin 2)), (d32 x - 1)) = 1 := by decide

private lemma ns33 : min (∑ x ∈ ({0} : Finset (Fin 2)), (d33 x - 1))
    (∑ x ∈ ({0}ᶜ : Finset (Fin 2)), (d33 x - 1)) = 2 := by decide

-- Known answer: the spin-one/spin-one-half ground level is a doublet.
example : Module.finrank ℝ (Module.End.eigenspace
    (Matrix.toLin' (lmHeisenberg (d := d32) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1)))
    (lmGround (d := d32) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 1)) = 2 := by
  have h := lm_spin_s_ground_degeneracy (d := d32) (⊤ : SimpleGraph (Fin 2))
    SimpleGraph.connected_top {0} dimer_hAB (fun _ _ => 1) (fun _ _ _ => one_pos)
    (fun x => by fin_cases x <;> simp [d32])
  rw [show lmGround (d := d32) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 1 =
      lmGround (d := d32) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1)
        (min (∑ x ∈ ({0} : Finset (Fin 2)), (d32 x - 1))
          (∑ x ∈ ({0}ᶜ : Finset (Fin 2)), (d32 x - 1))) by rw [ns32], h]
  decide

-- Known answer: the ground spin of the spin-one/spin-one-half dimer is `1/2`.
example : lmSpinMax d32 - ((min (∑ x ∈ ({0} : Finset (Fin 2)), (d32 x - 1))
    (∑ x ∈ ({0}ᶜ : Finset (Fin 2)), (d32 x - 1)) : ℕ) : ℝ) = 1 / 2 := by
  rw [lm_spin_s_ground_spin_value {0} (fun x => by fin_cases x <;> simp [d32])]
  have h1 : ∑ x ∈ ({0} : Finset (Fin 2)), (((d32 x : ℝ) - 1) / 2) = 1 := by
    simp [d32]; norm_num
  have h2 : ∑ x ∈ ({0}ᶜ : Finset (Fin 2)), (((d32 x : ℝ) - 1) / 2) = 1 / 2 := by
    rw [show ({0}ᶜ : Finset (Fin 2)) = {1} by decide]
    simp [d32]; norm_num
  rw [h1, h2]
  norm_num

-- Known answer: the two sectors `S^z = ±1/2` of the doublet have equal ground energies.
example : lmGround (d := d32) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 2 =
    lmGround (d := d32) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 1 := by
  have h := lm_spin_s_multiplet_energy (d := d32) (⊤ : SimpleGraph (Fin 2))
    SimpleGraph.connected_top {0} dimer_hAB (fun _ _ => 1) (fun _ _ _ => one_pos)
    (fun x => by fin_cases x <;> simp [d32]) 2
  simp only [ns32] at h
  exact h (by norm_num) (by decide)

-- Known answer: the spin-one dimer has a nondegenerate singlet ground level, and every
-- ground vector has Casimir `0`.
example : Module.finrank ℝ (Module.End.eigenspace
    (Matrix.toLin' (lmHeisenberg (d := d33) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1)))
    (lmGround (d := d33) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 2)) = 1 := by
  have h := lm_spin_s_ground_degeneracy (d := d33) (⊤ : SimpleGraph (Fin 2))
    SimpleGraph.connected_top {0} dimer_hAB (fun _ _ => 1) (fun _ _ _ => one_pos)
    (fun _ => by norm_num [d33])
  rw [show lmGround (d := d33) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 2 =
      lmGround (d := d33) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1)
        (min (∑ x ∈ ({0} : Finset (Fin 2)), (d33 x - 1))
          (∑ x ∈ ({0}ᶜ : Finset (Fin 2)), (d33 x - 1))) by rw [ns33], h]
  decide

example (v : LMCfg d33 → ℝ)
    (hE : lmHeisenberg (d := d33) ⊤ {0} (fun _ _ => 1) *ᵥ v =
      lmGround (d := d33) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 2 • v) :
    lmCasimir d33 *ᵥ v = 0 := by
  have h := lm_spin_s_ground_spin (d := d33) (⊤ : SimpleGraph (Fin 2))
    SimpleGraph.connected_top {0} dimer_hAB (fun _ _ => 1) (fun _ _ _ => one_pos)
    (fun _ => by norm_num [d33])
  simp only [ns33] at h
  rw [h v hE]
  have hS : lmSpinMax d33 = 2 := by
    simp only [lmSpinMax, Fin.sum_univ_two, d33]
    norm_num
  rw [hS]
  norm_num
