import Coelestis.CondensedMatter.LiebMattisGlobalOrdering

/-!
# CD-22 · Spin-flip symmetry and the magnetization range of a total-spin multiplet (spin one-half)

Theory: Lieb–Mattis theorem for the bipartite spin-half Heisenberg antiferromagnet (Lieb and
Mattis, 1962), the two steps that complete the spin-half ordering statements of
`LiebMattisGlobalOrdering`.

Setting: finite site set `V` with `N` sites, the imported sector Hamiltonian `heisenberg G A J r`
on configurations `SpinSector V r` with `r` down spins, and the CD-68 ladder-form Casimir
`liebMattisCasimir V r = S⁻S⁺ + S^z(S^z + 1)` with `S^z = liebMattisSz V r = N/2 - r`.

Results:
1. Spin flip. Flipping every spin maps the configuration with down set `s` to the one with down
   set `sᶜ`, a bijection from sector `r` to sector `N - r`. It commutes with every bond exchange,
   so it carries eigenvectors of `heisenberg G A J r` to eigenvectors of
   `heisenberg G A J (N - r)` with the same eigenvalue (`lieb_mattis_spin_flip_eigen`), and the
   two sectors have equal ground energies (`lieb_mattis_spin_flip_ground_energy`). This holds
   for every graph, sublattice and real exchange.
2. Two-sided strict exclusion (`lieb_mattis_global_ground_two_sided`): for the connected
   bipartite antiferromagnet, every eigenvalue in a sector with `|S^z| > |S_A - S_B|` lies
   strictly above the ground energy of the sector `S^z = |S_A - S_B|`.
3. Magnetization range (`lieb_mattis_casimir_sz_bound`): a nonzero vector of Casimir eigenvalue
   `S(S + 1)`, `S ≥ 0`, in sector `r` has `|S^z| ≤ S`. Proof: `‖S⁺v‖² ≥ 0` gives
   `S^z(S^z+1) ≤ S(S+1)`, and the ladder commutator (CD-91.1) rewrites the Casimir as
   `S⁺S⁻ + S^z(S^z - 1)`, so `‖S⁻v‖² ≥ 0` gives `S^z(S^z-1) ≤ S(S+1)`.
4. Lowest level of each spin over all sectors (`lieb_mattis_spin_level_all_sectors`): for
   `S ≥ |S_A - S_B|`, every total-spin-`S` energy eigenvector, in any sector, has energy at
   least the ground energy of the sector `S^z = S`.

Not covered: spins higher than one half; the identification of the ladder Casimir with the
exchange sum is in `LiebMattisCasimirExchange`.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Global spin flip: the down set of a configuration is replaced by its complement. -/
def liebMattisFlip {r : ℕ} (hr : r ≤ Fintype.card V) :
    SpinSector V r ≃ SpinSector V (Fintype.card V - r) where
  toFun s := ⟨s.valᶜ, Set.powersetCard.mem_iff.mpr (by
    rw [Finset.card_compl, Set.powersetCard.mem_iff.mp s.2])⟩
  invFun t := ⟨t.valᶜ, Set.powersetCard.mem_iff.mpr (by
    rw [Finset.card_compl, Set.powersetCard.mem_iff.mp t.2]; omega)⟩
  left_inv s := Subtype.ext (compl_compl _)
  right_inv t := Subtype.ext (compl_compl _)

private lemma mem_swap_smul' (x y i : V) {r : ℕ} (s : SpinSector V r) :
    i ∈ (Equiv.swap x y • s : SpinSector V r).val ↔ Equiv.swap x y i ∈ s.val := by
  simpa only [Set.powersetCard.coe_smul, Equiv.swap_inv, Equiv.Perm.smul_def] using
    (Finset.mem_inv_smul_finset_iff (a := Equiv.swap x y) (b := i) (s := s.val))

private lemma flip_swap {r : ℕ} (hr : r ≤ Fintype.card V) (x y : V) (s : SpinSector V r) :
    liebMattisFlip hr (Equiv.swap x y • s) = Equiv.swap x y • liebMattisFlip hr s := by
  apply Subtype.ext
  ext i
  change i ∈ (Equiv.swap x y • s).valᶜ ↔ i ∈ (Equiv.swap x y • liebMattisFlip hr s).val
  rw [Finset.mem_compl, mem_swap_smul', mem_swap_smul']
  change _ ↔ Equiv.swap x y i ∈ s.valᶜ
  rw [Finset.mem_compl]

private lemma flip_entry (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) {r : ℕ}
    (hr : r ≤ Fintype.card V) (s t : SpinSector V r) :
    heisenberg G A J (Fintype.card V - r) (liebMattisFlip hr s) (liebMattisFlip hr t) =
      heisenberg G A J r s t := by
  unfold heisenberg
  apply Finset.sum_congr rfl
  intro p _
  have h1 : liebMattisFlip hr t = Equiv.swap p.1 p.2 • liebMattisFlip hr s ↔
      t = Equiv.swap p.1 p.2 • s := by
    rw [← flip_swap, (liebMattisFlip hr).injective.eq_iff]
  have h2 : liebMattisFlip hr s = liebMattisFlip hr t ↔ s = t :=
    (liebMattisFlip hr).injective.eq_iff
  simp only [spinHalfBond, h1, h2]

/-- **Spin-flip symmetry.** Flipping all spins carries an eigenvector of the sector with `r`
down spins to a nonzero eigenvector of the sector with `N - r` down spins, same eigenvalue. -/
theorem lieb_mattis_spin_flip_eigen (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ)
    (r : ℕ) (hr : r ≤ Fintype.card V) (u : SpinSector V r → ℝ) (a : ℝ) (hu : u ≠ 0)
    (hH : heisenberg G A J r *ᵥ u = a • u) :
    ∃ u' : SpinSector V (Fintype.card V - r) → ℝ, u' ≠ 0 ∧
      heisenberg G A J (Fintype.card V - r) *ᵥ u' = a • u' := by
  refine ⟨u ∘ (liebMattisFlip hr).symm, fun h => hu (funext fun s => ?_), ?_⟩
  · have := congrFun h (liebMattisFlip hr s)
    simpa using this
  · funext t
    obtain ⟨s, rfl⟩ := (liebMattisFlip hr).surjective t
    have h := congrFun hH s
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Equiv.symm_apply_apply] at h ⊢
    rw [← h, ← Equiv.sum_comp (liebMattisFlip hr)]
    simp only [Equiv.symm_apply_apply, flip_entry]

private lemma ground_le_of_eigen' (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) {r : ℕ}
    (hr : r ≤ Fintype.card V) {u : SpinSector V r → ℝ} {a : ℝ} (hu : u ≠ 0)
    (hEig : heisenberg G A J r *ᵥ u = a • u) :
    groundEnergy (complexMatrix (heisenberg G A J r)) ≤ a := by
  have := spinSector_nonempty (V := V) hr
  obtain ⟨hbound, -⟩ := real_ground_data (heisenberg_isSymm (r := r) G A J)
  have h := hbound u
  have hpos : 0 < u ⬝ᵥ u := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    exact fun h => hu (dotProduct_self_eq_zero.mp h.symm)
  have hq : qf (heisenberg G A J r) u = a * (u ⬝ᵥ u) := by
    simp only [qf, hEig, dotProduct_smul, smul_eq_mul]
  rw [hq] at h
  exact le_of_mul_le_mul_right h hpos

private lemma flip_ground_le (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (r : ℕ)
    (hr : r ≤ Fintype.card V) :
    groundEnergy (complexMatrix (heisenberg G A J (Fintype.card V - r))) ≤
      groundEnergy (complexMatrix (heisenberg G A J r)) := by
  have := spinSector_nonempty (V := V) hr
  obtain ⟨-, v, hv, hEig⟩ := real_ground_data (heisenberg_isSymm (r := r) G A J)
  obtain ⟨u', hu', hEig'⟩ := lieb_mattis_spin_flip_eigen G A J r hr v _ hv hEig
  exact ground_le_of_eigen' G A J (Nat.sub_le _ _) hu' hEig'

/-- **Spin-flip symmetry of ground energies.** The sectors with `r` and `N - r` down spins
have the same ground energy. -/
theorem lieb_mattis_spin_flip_ground_energy (G : SimpleGraph V) (A : Finset V)
    (J : V → V → ℝ) (r : ℕ) (hr : r ≤ Fintype.card V) :
    groundEnergy (complexMatrix (heisenberg G A J (Fintype.card V - r))) =
      groundEnergy (complexMatrix (heisenberg G A J r)) := by
  apply le_antisymm (flip_ground_le G A J r hr)
  have h := flip_ground_le G A J (Fintype.card V - r) (Nat.sub_le _ _)
  rwa [show Fintype.card V - (Fintype.card V - r) = r by omega] at h

/-- **Lieb–Mattis, two-sided strict exclusion (spin one-half).** Every eigenvalue in a sector
with `|S^z| > |S_A - S_B|` (fewer than `r*` or more than `N - r*` down spins) lies strictly
above the ground energy of the sector `S^z = |S_A - S_B|`. -/
theorem lieb_mattis_global_ground_two_sided (G : SimpleGraph V) (hG : G.Connected)
    (A : Finset V) (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) :
    let rs := min A.card Aᶜ.card
    ∀ r : ℕ, r ≤ Fintype.card V → (r < rs ∨ Fintype.card V - rs < r) →
      ∀ (u : SpinSector V r → ℝ) (a : ℝ), u ≠ 0 → heisenberg G A J r *ᵥ u = a • u →
        groundEnergy (complexMatrix (heisenberg G A J rs)) < a := by
  intro rs r hrN hside u a hu hH
  obtain ⟨-, hlt⟩ := lieb_mattis_global_ground G hG A hAB J hJ
  rcases hside with h | h
  · exact hlt r h u a hu hH
  · obtain ⟨u', hu', hH'⟩ := lieb_mattis_spin_flip_eigen G A J r hrN u a hu hH
    exact hlt (Fintype.card V - r) (by omega) u' a hu' hH'

private lemma self_dot_pos {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (fun h => hv (dotProduct_self_eq_zero.mp h.symm))

private lemma self_dot_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Raising bound: `S^z(S^z + 1) ≤ λ` for a nonzero Casimir eigenvector. -/
private lemma casimir_upper (r : ℕ) (v : SpinSector V r → ℝ) (hv : v ≠ 0) (μ : ℝ)
    (hC : liebMattisCasimir V r *ᵥ v = μ • v) :
    liebMattisSz V r * (liebMattisSz V r + 1) ≤ μ := by
  have hp := self_dot_pos hv
  cases r with
  | zero =>
    simp only [liebMattisCasimir, smul_mulVec, one_mulVec] at hC
    have h := sub_eq_zero.mpr hC
    rw [← sub_smul, smul_eq_zero] at h
    rcases h with h | h
    · linarith
    · exact absurd h hv
  | succ k =>
    simp only [liebMattisCasimir] at hC
    rw [add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at hC
    have h := congrArg (fun w => v ⬝ᵥ w) hC
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h
    rw [dotProduct_transpose_mulVec] at h
    have hn := self_dot_nonneg (liebMattisRaise k *ᵥ v)
    nlinarith

/-- Lowering bound: `S^z(S^z - 1) ≤ λ` for a nonzero Casimir eigenvector. -/
private lemma casimir_lower (r : ℕ) (v : SpinSector V r → ℝ) (hv : v ≠ 0) (μ : ℝ)
    (hC : liebMattisCasimir V r *ᵥ v = μ • v) :
    liebMattisSz V r * (liebMattisSz V r - 1) ≤ μ := by
  have hp := self_dot_pos hv
  cases r with
  | zero =>
    have hu := casimir_upper 0 v hv μ hC
    have h0 : 0 ≤ liebMattisSz V 0 := by
      simp only [liebMattisSz, Nat.cast_zero, sub_zero]; positivity
    nlinarith
  | succ j =>
    simp only [liebMattisCasimir] at hC
    rw [add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at hC
    have hcomm := congrArg (fun M => M *ᵥ v) (lieb_mattis_physical_ladder_commutator (V := V) j)
    simp only [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at hcomm
    have hσ : (Fintype.card V : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) = 2 * liebMattisSz V (j + 1) := by
      simp only [liebMattisSz]; push_cast; ring
    rw [hσ] at hcomm
    have hQ : (liebMattisRaise j)ᵀ *ᵥ (liebMattisRaise j *ᵥ v) =
        liebMattisRaise (j + 1) *ᵥ ((liebMattisRaise (j + 1))ᵀ *ᵥ v) -
          (2 * liebMattisSz V (j + 1)) • v := by
      rw [← hcomm]; abel
    rw [hQ] at hC
    have h := congrArg (fun w => v ⬝ᵥ w) hC
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
    have ht := dotProduct_transpose_mulVec (liebMattisRaise (j + 1))ᵀ v
      ((liebMattisRaise (j + 1))ᵀ *ᵥ v)
    rw [transpose_transpose] at ht
    rw [ht] at h
    have hn := self_dot_nonneg ((liebMattisRaise (j + 1))ᵀ *ᵥ v)
    nlinarith

/-- **Magnetization range of a total-spin multiplet.** A nonzero vector of Casimir eigenvalue
`S(S + 1)`, `S ≥ 0`, in any sector has `|S^z| ≤ S`. -/
theorem lieb_mattis_casimir_sz_bound (r : ℕ) (v : SpinSector V r → ℝ) (hv : v ≠ 0)
    (S : ℝ) (hS : 0 ≤ S) (hC : liebMattisCasimir V r *ᵥ v = (S * (S + 1)) • v) :
    |liebMattisSz V r| ≤ S := by
  have h1 := casimir_upper r v hv _ hC
  have h2 := casimir_lower r v hv _ hC
  rw [abs_le]
  constructor
  · by_contra h
    push_neg at h
    nlinarith
  · by_contra h
    push_neg at h
    nlinarith

/-- **Lieb–Mattis lowest level of each spin, all sectors (spin one-half).** For
`r ≤ min(|A|, |B|)` and `S = N/2 - r`, every energy eigenvector of total spin `S`, in any
sector, has energy at least the ground energy of the sector `S^z = S`. -/
theorem lieb_mattis_spin_level_all_sectors (G : SimpleGraph V) (hG : G.Connected)
    (A : Finset V) (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) (r : ℕ)
    (hr : r ≤ min A.card Aᶜ.card) :
    let S := liebMattisSz V r
    ∀ (k : ℕ) (u : SpinSector V k → ℝ) (a : ℝ), u ≠ 0 →
      heisenberg G A J k *ᵥ u = a • u →
      liebMattisCasimir V k *ᵥ u = (S * (S + 1)) • u →
      groundEnergy (complexMatrix (heisenberg G A J r)) ≤ a := by
  intro S k u a hu hH hC
  have hsum : A.card + Aᶜ.card = Fintype.card V := Finset.card_add_card_compl A
  have h2r : 2 * r ≤ Fintype.card V := by
    have h1 := le_trans hr (min_le_left _ _)
    have h2 := le_trans hr (min_le_right _ _)
    omega
  have hS : 0 ≤ S := by
    have : (2 * r : ℝ) ≤ Fintype.card V := by exact_mod_cast h2r
    simp only [S, liebMattisSz]
    linarith
  have hb := lieb_mattis_casimir_sz_bound k u hu S hS hC
  rw [abs_le] at hb
  simp only [S, liebMattisSz] at hb
  obtain ⟨hlo, hhi⟩ := hb
  have hkr : r ≤ k := by
    have : (r : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hkN : r + k ≤ Fintype.card V := by
    have : (r : ℝ) + k ≤ Fintype.card V := by linarith
    exact_mod_cast this
  obtain ⟨n, rfl⟩ : ∃ n, k = r + n := ⟨k - r, by omega⟩
  exact (lieb_mattis_spin_level G hG A hAB J hJ r hr).2 n (by omega) u a hu hH hC

end

end Coelestis.CondensedMatter
