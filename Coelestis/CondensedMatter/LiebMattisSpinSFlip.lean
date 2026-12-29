import Coelestis.CondensedMatter.LiebMattisSpinSOrdering

/-!
# CD-22 · Spin-flip symmetry and the two-sided Lieb–Mattis bound for spin S

Theory: the spin-flip symmetry of the Heisenberg model with arbitrary site spins, and its use
in the Lieb–Mattis theorem (Lieb and Mattis, 1962): the absolute ground level is strictly
excluded from every magnetization sector with `|S^z| > |S_A - S_B|`, on both sides.

Setting: as in `LiebMattisSpinSOrdering`. Site `x` carries spin `S_x = (d x - 1)/2`; a
configuration `c` records lowering counts, and the flip sends `c x` to `d x - 1 - c x`
(`Fin.rev`), that is `m_x ↦ -m_x`. With `N = Σ (d x - 1) = 2 Σ S_x`, it maps the sector with
`n` lowerings onto the sector with `N - n` lowerings (`lmFlipSector`).

Proved:
* `lm_heisenberg_flip`: every matrix entry of `lmHeisenberg G A J` is invariant under flipping
  both configurations, for every graph, sublattice and real exchange. On one site the flip
  sends `S^z` to `-S^z` and exchanges `S⁺` and `S⁻` (`spin_z_rev`, `spin_plus_rev`), so each
  bond `S^z_x S^z_y + (S⁺_x S⁻_y + S⁻_x S⁺_y)/2` is unchanged;
* `lm_flip_sector_eigen`: an eigenvector of sector `n` is carried to an eigenvector of sector
  `N - n` with the same eigenvalue;
* `lm_spin_s_global_ground_two_sided`: under the Lieb–Mattis hypotheses, every eigenvalue in a
  sector with `n < n*` or `N - n* < n` (that is `|S^z| > |S_A - S_B|`) lies strictly above the
  ground energy of the sector `n*`;
* `lm_flip_ground_energy`: the sectors with `n` and `N - n` lowerings have equal ground
  energies, for every graph, sublattice and real exchange.

Not covered: the characterization of `E(S)` as the lowest energy of total spin `S` (in
`LiebMattisSpinSLevels`).

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

/-- On one site the flip `i ↦ d - 1 - i` negates `S^z`. -/
theorem spin_z_rev (m : ℕ) (a b : Fin m) : spinZ m a.rev b.rev = -spinZ m a b := by
  unfold spinZ
  by_cases h : a = b
  · subst h
    rw [diagonal_apply_eq, diagonal_apply_eq, Fin.val_rev]
    have ha : (a : ℕ) + 1 ≤ m := a.2
    rw [Nat.cast_sub ha]
    push_cast
    ring
  · rw [diagonal_apply_ne _ (fun h' => h (Fin.rev_inj.mp h')), diagonal_apply_ne _ h, neg_zero]

/-- On one site the flip exchanges `S⁺` and `S⁻`: `S⁺_{rev a, rev b} = S⁺_{b a}`. -/
theorem spin_plus_rev (m : ℕ) (a b : Fin m) : spinPlus m a.rev b.rev = spinPlus m b a := by
  unfold spinPlus
  have ha : (a : ℕ) < m := a.2
  have hb : (b : ℕ) < m := b.2
  simp only [Fin.val_rev]
  by_cases h : (b : ℕ) + 1 = a
  · rw [if_pos (by omega), if_pos h]
    congr 1
    rw [Nat.cast_sub (by omega : (b : ℕ) + 1 ≤ m), ← h]
    push_cast
    ring
  · rw [if_neg (by omega), if_neg h]

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

variable (d) in
/-- The spin flip on configurations, `c x ↦ d x - 1 - c x`. -/
def lmFlip (c : LMCfg d) : LMCfg d := fun x => (c x).rev

theorem lm_flip_flip (c : LMCfg d) : lmFlip d (lmFlip d c) = c := by
  funext x
  simp [lmFlip]

theorem lm_flip_sum (c : LMCfg d) :
    ∑ x, (lmFlip d c x : ℕ) + ∑ x, (c x : ℕ) = ∑ x, (d x - 1) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have := (c x).2
  simp only [lmFlip, Fin.val_rev]
  omega

/-- **Spin-flip invariance of the spin-S Heisenberg Hamiltonian.** -/
theorem lm_heisenberg_flip (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ)
    (c c' : LMCfg d) :
    lmHeisenberg (d := d) G A J (lmFlip d c) (lmFlip d c') = lmHeisenberg (d := d) G A J c c' := by
  rw [lm_heisenberg_apply, lm_heisenberg_apply]
  refine sum_congr rfl fun p hp => ?_
  have hne : p.1 ≠ p.2 := by
    classical
    exact (mem_filter.mp hp).2.2.ne
  congr 1
  rw [lm_bond_apply hne, lm_bond_apply hne]
  have hiff : (∀ z, z ≠ p.1 → z ≠ p.2 → lmFlip d c z = lmFlip d c' z) ↔
      (∀ z, z ≠ p.1 → z ≠ p.2 → c z = c' z) :=
    ⟨fun h z h1 h2 => Fin.rev_inj.mp (h z h1 h2), fun h z h1 h2 => by
      simp only [lmFlip, h z h1 h2]⟩
  by_cases h : ∀ z, z ≠ p.1 → z ≠ p.2 → c z = c' z
  · rw [if_pos (hiff.mpr h), if_pos h]
    simp only [lmFlip, spin_z_rev, spinMinus, transpose_apply, spin_plus_rev]
    ring
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-- The flip as a bijection from the sector with `n` lowerings onto the sector with `N - n`. -/
def lmFlipSector {n : ℕ} (hn : n ≤ ∑ x, (d x - 1)) :
    LMSector d n ≃ LMSector d (∑ x, (d x - 1) - n) where
  toFun c := ⟨lmFlip d c.1, by have := lm_flip_sum c.1; have := c.2; omega⟩
  invFun c := ⟨lmFlip d c.1, by have := lm_flip_sum c.1; have := c.2; omega⟩
  left_inv c := Subtype.ext (lm_flip_flip c.1)
  right_inv c := Subtype.ext (lm_flip_flip c.1)

/-- Form of `lm_flip_sector_eigen` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_flip_sector_eigen {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHF : ∀ c c', H (lmFlip d c) (lmFlip d c') = H c c') {n : ℕ}
    (hn : n ≤ ∑ x, (d x - 1)) (u : LMSector d n → ℝ) (a : ℝ) (hu : u ≠ 0)
    (hE : lmSecOf H n *ᵥ u = a • u) :
    ∃ u' : LMSector d (∑ x, (d x - 1) - n) → ℝ, u' ≠ 0 ∧
      lmSecOf H (∑ x, (d x - 1) - n) *ᵥ u' = a • u' := by
  let e := lmFlipSector (d := d) hn
  refine ⟨fun c => u (e.symm c), fun h => hu (funext fun c => ?_), funext fun c => ?_⟩
  · have := congrFun h (e c)
    simpa using this
  · have hent : ∀ b, lmSecOf H (∑ x, (d x - 1) - n) c (e b) =
        lmSecOf H n (e.symm c) b := by
      intro b
      simp only [lmSecOf, e, lmFlipSector, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      rw [← hHF (lmFlip d c.1) b.1, lm_flip_flip]
    have h := congrFun hE (e.symm c)
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [← h, ← e.sum_comp]
    refine sum_congr rfl fun b _ => ?_
    rw [hent, Equiv.symm_apply_apply]

/-- **Spin flip carries sector eigenvectors to sector eigenvectors.** For every graph,
sublattice and real exchange, an eigenvector of the sector with `n` lowerings gives an
eigenvector, with the same eigenvalue, of the sector with `N - n` lowerings. -/
theorem lm_flip_sector_eigen (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) {n : ℕ}
    (hn : n ≤ ∑ x, (d x - 1)) (u : LMSector d n → ℝ) (a : ℝ) (hu : u ≠ 0)
    (hE : lmSectorHam (d := d) G A J n *ᵥ u = a • u) :
    ∃ u' : LMSector d (∑ x, (d x - 1) - n) → ℝ, u' ≠ 0 ∧
      lmSectorHam (d := d) G A J (∑ x, (d x - 1) - n) *ᵥ u' = a • u' := by
  exact lm_gen_flip_sector_eigen (lm_heisenberg_flip G A J) hn u a hu hE

private lemma sector_ground_le {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) {n : ℕ}
    {u : LMSector d n → ℝ} {a : ℝ} (hu : u ≠ 0)
    (hE : lmSecOf H n *ᵥ u = a • u) : lmGroundOf H n ≤ a := by
  obtain ⟨c0, hc0⟩ : ∃ c, u c ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  have : Nonempty (LMSector d n) := ⟨c0⟩
  obtain ⟨hbound, -⟩ := real_ground_data ((lm_gen_sec_symm hHS n))
  have h := hbound u
  have hpos : 0 < u ⬝ᵥ u := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    exact fun h => hu (dotProduct_self_eq_zero.mp h.symm)
  have hq : qf (lmSecOf H n) u = a * (u ⬝ᵥ u) := by
    simp only [qf, hE, dotProduct_smul, smul_eq_mul]
  rw [hq] at h
  exact le_of_mul_le_mul_right h hpos

private lemma flip_ground_le {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHF : ∀ c c', H (lmFlip d c) (lmFlip d c') = H c c')
    (hd : ∀ x, 1 ≤ d x) {n : ℕ} (hn : n ≤ ∑ x, (d x - 1)) :
    lmGroundOf H (∑ x, (d x - 1) - n) ≤ lmGroundOf H n := by
  have := lm_sector_nonempty hd hn
  obtain ⟨-, v, hv, hE⟩ := real_ground_data ((lm_gen_sec_symm hHS n))
  obtain ⟨u', hu', hE'⟩ := lm_gen_flip_sector_eigen hHF hn v _ hv hE
  exact sector_ground_le hHS hu' hE'

/-- Form of `lm_flip_ground_energy` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_flip_ground_energy {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHF : ∀ c c', H (lmFlip d c) (lmFlip d c') = H c c')
    (hd : ∀ x, 1 ≤ d x) {n : ℕ} (hn : n ≤ ∑ x, (d x - 1)) :
    lmGroundOf H (∑ x, (d x - 1) - n) = lmGroundOf H n := by
  apply le_antisymm (flip_ground_le hHS hHF hd hn)
  have h := flip_ground_le hHS hHF hd (Nat.sub_le (∑ x, (d x - 1)) n)
  rwa [show ∑ x, (d x - 1) - (∑ x, (d x - 1) - n) = n by omega] at h

/-- **Spin-flip symmetry of sector ground energies for spin S.** For every graph, sublattice
and real exchange, and site dimensions `d x ≥ 1`, the sectors with `n` and `N - n` lowerings
(`S^z` and `-S^z`) have the same ground energy. -/
theorem lm_flip_ground_energy (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ)
    (hd : ∀ x, 1 ≤ d x) {n : ℕ} (hn : n ≤ ∑ x, (d x - 1)) :
    lmGround (d := d) G A J (∑ x, (d x - 1) - n) = lmGround (d := d) G A J n := by
  exact lm_gen_flip_ground_energy (lm_heisenberg_isSymm G A J) (lm_heisenberg_flip G A J) hd hn

/-- Form of `lm_spin_s_global_ground_two_sided` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_two_sided (A : Finset V) {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHP : H * lmTotPlus d = lmTotPlus d * H) (hHZ : H * lmTotZ d = lmTotZ d * H) (hHM : LMMarshall A H) (hHF : ∀ c c', H (lmFlip d c) (lmFlip d c') = H c c') (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ n : ℕ, n ≤ ∑ x, (d x - 1) → (n < ns ∨ ∑ x, (d x - 1) - ns < n) →
      ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
        lmSecOf H n *ᵥ u = a • u → lmGroundOf H ns < a := by
  intro ns n hn hside u a hu hE
  obtain ⟨-, hstrict⟩ := lm_gen_global_ground A hHS hHP hHZ hHM hd
  rcases hside with hlt | hgt
  · exact hstrict n hlt u a hu hE
  · obtain ⟨u', hu', hE'⟩ := lm_gen_flip_sector_eigen hHF hn u a hu hE
    exact hstrict _ (by omega) u' a hu' hE'

/-- **Two-sided Lieb–Mattis bound for spin S.** Under the Lieb–Mattis hypotheses, every
eigenvalue of every magnetization sector with `|S^z| > |S_A - S_B|`, that is `n < n*` or
`N - n* < n`, lies strictly above the ground energy of the sector `n*`. -/
theorem lm_spin_s_global_ground_two_sided (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ n : ℕ, n ≤ ∑ x, (d x - 1) → (n < ns ∨ ∑ x, (d x - 1) - ns < n) →
      ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
        lmSectorHam (d := d) G A J n *ᵥ u = a • u → lmGround (d := d) G A J ns < a := by
  exact lm_gen_two_sided A (lm_heisenberg_isSymm G A J) (lm_heisenberg_commute_plus G A J)
    (lm_heisenberg_commute_z G A J) (lm_heisenberg_marshall G hG A hAB J hJ hd)
    (lm_heisenberg_flip G A J) hd

end

end Coelestis.CondensedMatter
