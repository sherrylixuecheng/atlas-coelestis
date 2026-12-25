import Coelestis.CondensedMatter.LiebMattisSpinSFlip

/-!
CD-22 · Checks of the spin-S spin flip and the two-sided Lieb–Mattis bound.

Known answers on two spin-one sites (`d x = 3`, `N = 4`):
* on one spin-one site the flip sends the top state (`m = 1`) to the bottom state, whose
  `S^z` is `-1`;
* the flip sends `(1, 0)` to `(1, 2)`;
* the fully lowered sector `n = 4` is the single configuration `(2, 2)`, with energy
  `S_0 · S_1 = (-1)(-1) = 1`.

Non-vacuity: the antiferromagnetic dimer (`A = {0}`, unit exchange) satisfies every hypothesis
of `lm_spin_s_global_ground_two_sided`. Since `4 > N - n* = 2`, it places the `S^z = 0` ground
energy strictly below the energy `1` of the fully lowered sector, on the side of the flip.
-/

set_option autoImplicit false
open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite Coelestis.CondensedMatter

private abbrev d3 : Fin 2 → ℕ := fun _ => 3

/-- The configuration with lowering counts `a` on site `0` and `b` on site `1`. -/
private def cfg (a b : Fin 3) : LMCfg d3 := fun x => (![a, b] x : Fin 3)

-- Known answer: the flipped top state of a spin-one site has `S^z = -1`.
example : spinZ 3 (Fin.rev 0) (Fin.rev 0) = -1 := by
  rw [spin_z_rev]
  simp [spinZ]
  norm_num

-- Known answer: the flip of `(1, 0)` is `(1, 2)`.
example : lmFlip d3 (cfg 1 0) = cfg 1 2 := by
  funext x
  fin_cases x <;> rfl

private lemma dimer_hAB : ∀ x y : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj x y →
    (x ∈ ({0} : Finset (Fin 2)) ↔ y ∉ ({0} : Finset (Fin 2))) := by decide

private lemma dimer_ns : min (∑ x ∈ ({0} : Finset (Fin 2)), (d3 x - 1))
    (∑ x ∈ ({0}ᶜ : Finset (Fin 2)), (d3 x - 1)) = 2 := by decide

private lemma dimer_N : ∑ x, (d3 x - 1) = 4 := by decide

private def bot : LMSector d3 4 := ⟨cfg 2 2, by simp [cfg, Fin.sum_univ_two]⟩

private instance : Subsingleton (LMSector d3 4) :=
  ⟨fun s t => Subtype.ext (funext fun x => by
    have hs := s.2
    have ht := t.2
    have s0 := (s.1 0).2
    have s1 := (s.1 1).2
    have t0 := (t.1 0).2
    have t1 := (t.1 1).2
    simp only [Fin.sum_univ_two] at hs ht
    simp only [d3] at s0 s1 t0 t1
    apply Fin.ext
    fin_cases x <;> simp <;> omega)⟩

private lemma bonds : spinBonds (⊤ : SimpleGraph (Fin 2)) {0} = {((0 : Fin 2), (1 : Fin 2))} := by
  ext ⟨a, b⟩
  simp only [spinBonds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    SimpleGraph.top_adj, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> simp

-- Known answer: the fully lowered sector has energy `1`.
private lemma lowered :
    lmSectorHam (d := d3) ⊤ {0} (fun _ _ => 1) 4 *ᵥ (fun _ => 1) = (1 : ℝ) • (fun _ => 1) := by
  funext s
  rw [Subsingleton.elim s bot]
  simp only [mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_subsingleton _ bot]
  simp only [lmSectorHam, lm_heisenberg_apply, bonds, Finset.sum_singleton, one_mul]
  rw [lm_bond_apply (by decide)]
  simp [spinZ, spinPlus, spinMinus, bot, cfg]
  norm_num

-- Non-vacuity and a derived known answer: the `S^z = 0` ground energy lies strictly below
-- the energy `1` of the fully lowered sector.
example : lmGround (d := d3) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 2 < 1 := by
  have h := lm_spin_s_global_ground_two_sided (d := d3) (⊤ : SimpleGraph (Fin 2))
    SimpleGraph.connected_top {0} dimer_hAB (fun _ _ => 1) (fun _ _ _ => one_pos)
    (fun _ => by norm_num [d3]) 4 (by rw [dimer_N]) (Or.inr (by rw [dimer_N, dimer_ns]; norm_num))
    (fun _ => 1) 1 (fun h => by have := congrFun h bot; simp at this) lowered
  rwa [dimer_ns] at h

-- Non-vacuity: the spin-one dimer satisfies the hypotheses of the ground-energy flip symmetry;
-- it identifies the fully polarized sectors `n = 0` (`S^z = 2`) and `n = 4` (`S^z = -2`).
example : lmGround (d := d3) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 0 =
    lmGround (d := d3) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 4 := by
  have h := lm_flip_ground_energy (d := d3) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1)
    (fun _ => by norm_num [d3]) (n := 4) (by rw [dimer_N])
  rwa [dimer_N] at h

-- Known answer through the symmetry: the energy `1` of the fully lowered state bounds the
-- ground energy of the fully raised sector `n = 0` from above.
example : lmGround (d := d3) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 0 ≤ 1 := by
  have h := lm_flip_ground_energy (d := d3) (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1)
    (fun _ => by norm_num [d3]) (n := 4) (by rw [dimer_N])
  rw [dimer_N] at h
  rw [show (4 : ℕ) - 4 = 0 from rfl] at h
  rw [h]
  exact lm_ground_le (d := d3) ⊤ {0} (fun _ _ => 1)
    (v := lmExt (fun _ : LMSector d3 4 => (1 : ℝ)))
    (fun c hc => by by_contra h'; exact hc (dif_neg h'))
    (fun h' => by have := congrFun h' bot.1; simp [lmExt, bot.2] at this)
    (lm_ext_eigen _ _ _ lowered)
