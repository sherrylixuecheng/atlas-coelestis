import Coelestis.CondensedMatter.LiebMattisSpinSOrdering

/-!
# CD-22 · Lowest energy of each total spin for arbitrary site spins

Theory: the level form of the Lieb–Mattis theorem (Lieb and Mattis, 1962). Write `E(S)` for
the lowest energy among states of total spin `S`. For a connected bipartite antiferromagnet
with site spins `S_x ≥ 1/2` and `S ≥ |S_A - S_B|`, `E(S)` is the ground energy `E_n` of the
sector `S^z = S` (`n = Σ S_x - S` lowerings), and it increases strictly with `S`.

Setting: as in `LiebMattisSpinSOrdering`. Total spin is the ladder Casimir
`C = S⁻S⁺ + S^z(S^z + 1)` (`lmCasimir`); a vector "of total spin `S`" is a nonzero vector with
`C v = S(S+1) v`, supported in one magnetization sector (eigenvectors of `S^z`).

Proved:
* `lm_casimir_commute_plus`: `C` commutes with the total raising operator (from su(2) alone);
* `lm_spin_s_casimir_sz_bound`: a vector of total spin `S ≥ 0` in the sector with `k`
  lowerings has `|S^z| = |Σ S_x - k| ≤ S`. Proof: `‖S⁺v‖² = (S(S+1) - m(m+1))‖v‖²` and, by
  `[S⁺, S⁻] = 2S^z`, `‖S⁻v‖² = (S(S+1) - m(m-1))‖v‖²`; both are nonnegative;
* `lm_spin_s_spin_level`: for every graph, sublattice and real exchange, and `2n ≤ Σ(d x - 1)`
  (`S = Σ S_x - n ≥ 0`), every eigenvector of the Hamiltonian of total spin `S`, in any sector,
  has energy at least `E_n`. Proof: raising keeps the energy and the Casimir and does not vanish
  below the top of the multiplet (`‖S⁺v‖² > 0` for `m < S`); after `k - n` raisings the vector
  lies in sector `n`, where the variational bound applies.

Together with `lm_spin_s_ground_casimir` (the sector-`n` ground vector has total spin `S` for
`n ≤ n*`) and `lm_spin_s_sector_order` (`E_{n+1} < E_n` for `n + 1 ≤ n*`), this gives the
Lieb–Mattis ordering: for `S ≥ |S_A - S_B|`, `E(S) = E_n` is attained and increases strictly
with `S`.

The ladder Casimir is the square of the total spin: `lm_casimir_eq_bond_sum` gives
`C = Σ_x Σ_y S_x · S_y` with the bond exchange `lmBond`, and `lm_bond_self` gives the on-site
terms `S_x · S_x = S_x (S_x + 1)`. Both follow from `[S⁺, S⁻] = 2 S^z` and, on one site, the
single-site Casimir.

* `lm_casimir_commute_z`: `C` commutes with `S^z`;
* `lm_spin_s_spin_level_general`: the bound of `lm_spin_s_spin_level` for every eigenvector of
  total spin `S`, with no restriction on its magnetization. Since `H` and `C` commute with the
  diagonal `S^z`, they have no entries between different sectors, so each sector component of
  such a vector is again one, and a nonzero component exists.

Not covered: nothing further at this level; the identification of the ground states with
total spin uses `lm_spin_s_ground_casimir`.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

/-- Ring identity behind `[C, S⁺] = 0`. -/
private lemma casimir_ring {R : Type*} [Ring R] (P M Z : R)
    (hPM : P * M - M * P - (Z + Z) = 0) (hZP : Z * P - P * Z - P = 0) :
    (M * P + Z * (Z + 1)) * P = P * (M * P + Z * (Z + 1)) := by
  have key : (M * P + Z * (Z + 1)) * P - P * (M * P + Z * (Z + 1)) =
      -((P * M - M * P - (Z + Z)) * P) + Z * (Z * P - P * Z - P) +
        (Z * P - P * Z - P) * Z := by
    noncomm_ring
  rw [hPM, hZP] at key
  simp only [zero_mul, mul_zero, neg_zero, add_zero] at key
  exact sub_eq_zero.mp key

/-- Ring identity: the ladder form of `S · S`. -/
private lemma dot_ring {R : Type*} [Ring R] [Module ℝ R] [IsScalarTower ℝ R R]
    [SMulCommClass ℝ R R] (P M Z : R)
    (hPM : P * M - M * P = (2 : ℝ) • Z) :
    Z * Z + (1 / 2 : ℝ) • (P * M + M * P) = M * P + Z * (Z + 1) := by
  have h2 : P * M = M * P + (2 : ℝ) • Z := by rw [← hPM]; abel
  rw [h2, mul_add, mul_one, smul_add, smul_add, smul_smul]
  have hh : (1 / 2 : ℝ) • (M * P) + (1 / 2 : ℝ) • (M * P) = M * P := by
    rw [← add_smul]; norm_num
  norm_num
  conv_rhs => rw [← hh]
  abel

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- **The ladder Casimir commutes with the total raising operator.** -/
theorem lm_casimir_commute_plus : lmCasimir d * lmTotPlus d = lmTotPlus d * lmCasimir d := by
  unfold lmCasimir
  apply casimir_ring
  · rw [lm_tot_plus_minus, two_smul, sub_self]
  · rw [lm_tot_z_plus, sub_self]

/-- `‖S⁺v‖² = ⟨v, S⁻S⁺v⟩`. -/
private lemma norm_plus (v : LMCfg d → ℝ) :
    (lmTotPlus d *ᵥ v) ⬝ᵥ (lmTotPlus d *ᵥ v) = v ⬝ᵥ (lmTotMinus d *ᵥ (lmTotPlus d *ᵥ v)) := by
  rw [lm_totMinus_eq, dotProduct_mulVec v, vecMul_transpose]

/-- `‖S⁻v‖² = ⟨v, S⁺S⁻v⟩`. -/
private lemma norm_minus (v : LMCfg d → ℝ) :
    (lmTotMinus d *ᵥ v) ⬝ᵥ (lmTotMinus d *ᵥ v) = v ⬝ᵥ (lmTotPlus d *ᵥ (lmTotMinus d *ᵥ v)) := by
  rw [dotProduct_mulVec v, ← mulVec_transpose, ← lm_totMinus_eq]

/-- Norms of `S⁺v` and `S⁻v` for a sector vector with Casimir eigenvalue `λ`, `m = S^z`. -/
private lemma ladder_norms {v : LMCfg d → ℝ} {k : ℕ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = k)
    (lam : ℝ) (hC : lmCasimir d *ᵥ v = lam • v) :
    (lmTotPlus d *ᵥ v) ⬝ᵥ (lmTotPlus d *ᵥ v) =
        (lam - (lmSpinMax d - k) * (lmSpinMax d - k + 1)) * (v ⬝ᵥ v) ∧
      (lmTotMinus d *ᵥ v) ⬝ᵥ (lmTotMinus d *ᵥ v) =
        (lam - (lmSpinMax d - k) * (lmSpinMax d - k - 1)) * (v ⬝ᵥ v) := by
  have hZ := lm_totZ_of_supp hv
  have hZZ : lmTotZ d *ᵥ ((lmTotZ d + 1) *ᵥ v) =
      ((lmSpinMax d - k) * (lmSpinMax d - k + 1)) • v := by
    rw [add_mulVec, one_mulVec, hZ, mulVec_add, mulVec_smul, hZ]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hMP : lmTotMinus d *ᵥ (lmTotPlus d *ᵥ v) =
      (lam - (lmSpinMax d - k) * (lmSpinMax d - k + 1)) • v := by
    have h := hC
    unfold lmCasimir at h
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hZZ] at h
    rw [sub_smul, ← h, add_sub_cancel_right]
  have hPM' : lmTotPlus d * lmTotMinus d = lmTotMinus d * lmTotPlus d + (2 : ℝ) • lmTotZ d := by
    have h := lm_tot_plus_minus (d := d)
    rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]
  have hPM : lmTotPlus d *ᵥ (lmTotMinus d *ᵥ v) =
      (lam - (lmSpinMax d - k) * (lmSpinMax d - k - 1)) • v := by
    rw [mulVec_mulVec, hPM', add_mulVec, ← mulVec_mulVec, hMP, smul_mulVec, hZ, smul_smul,
      ← add_smul]
    congr 1
    ring
  constructor
  · rw [norm_plus, hMP, dotProduct_smul, smul_eq_mul]
  · rw [norm_minus, hPM, dotProduct_smul, smul_eq_mul]

private lemma self_pos {v : LMCfg d → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  exact fun h => hv (dotProduct_self_eq_zero.mp h.symm)

/-- **A vector of total spin `S` has `|S^z| ≤ S`.** -/
theorem lm_spin_s_casimir_sz_bound {v : LMCfg d → ℝ} {k : ℕ}
    (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = k) (hvne : v ≠ 0) (S : ℝ) (hS : 0 ≤ S)
    (hC : lmCasimir d *ᵥ v = (S * (S + 1)) • v) : |lmSpinMax d - k| ≤ S := by
  obtain ⟨hp, hm⟩ := ladder_norms hv _ hC
  have hpos := self_pos hvne
  have hp0 : 0 ≤ (lmTotPlus d *ᵥ v) ⬝ᵥ (lmTotPlus d *ᵥ v) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hm0 : 0 ≤ (lmTotMinus d *ᵥ v) ⬝ᵥ (lmTotMinus d *ᵥ v) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [hp] at hp0
  rw [hm] at hm0
  have h1 := nonneg_of_mul_nonneg_left hp0 hpos
  have h2 := nonneg_of_mul_nonneg_left hm0 hpos
  set m := lmSpinMax d - k
  rw [abs_le]
  constructor <;> nlinarith

/-- Form of `lm_spin_s_spin_level` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_spin_level {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHP : H * lmTotPlus d = lmTotPlus d * H) (n : ℕ)
    (hn : 2 * n ≤ ∑ x, (d x - 1)) (hd : ∀ x, 1 ≤ d x) :
    let S := lmSpinMax d - n
    ∀ (k : ℕ) (v : LMCfg d → ℝ) (a : ℝ), (∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = k) → v ≠ 0 →
      H *ᵥ v = a • v → lmCasimir d *ᵥ v = (S * (S + 1)) • v →
      lmGroundOf H n ≤ a := by
  intro S
  have h2S : 2 * lmSpinMax d = ((∑ x, (d x - 1) : ℕ) : ℝ) := by
    rw [lmSpinMax, Finset.mul_sum, Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Nat.cast_sub (hd x)]
    push_cast
    ring
  have hS : 0 ≤ S := by
    have : ((2 * n : ℕ) : ℝ) ≤ ((∑ x, (d x - 1) : ℕ) : ℝ) := by exact_mod_cast hn
    push_cast at this h2S
    simp only [S]
    linarith
  -- raise `j` times, from sector `n + j` down to sector `n`
  have key : ∀ j (v : LMCfg d → ℝ) (a : ℝ), (∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n + j) → v ≠ 0 →
      H *ᵥ v = a • v → lmCasimir d *ᵥ v = (S * (S + 1)) • v →
      lmGroundOf H n ≤ a := by
    intro j
    induction j with
    | zero =>
      intro v a hv hvne hE _
      exact lm_gen_ground_le hHS hv hvne hE
    | succ j ih =>
      intro v a hv hvne hE hC
      have hv' : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = (n + j) + 1 := fun c hc => by
        rw [hv c hc]; ring
      have hbound := lm_spin_s_casimir_sz_bound hv hvne S hS hC
      obtain ⟨hp, -⟩ := ladder_norms hv _ hC
      have hpne : lmTotPlus d *ᵥ v ≠ 0 := by
        intro hz
        rw [hz, dotProduct_zero] at hp
        have hpos := self_pos hvne
        have hm : lmSpinMax d - ((n + (j + 1) : ℕ) : ℝ) < S := by
          simp only [S]; push_cast; linarith
        have hlow : -S ≤ lmSpinMax d - ((n + (j + 1) : ℕ) : ℝ) := (abs_le.mp hbound).1
        have hfac : 0 < S * (S + 1) -
            (lmSpinMax d - ((n + (j + 1) : ℕ) : ℝ)) * (lmSpinMax d - ((n + (j + 1) : ℕ) : ℝ) + 1) := by
          have h1 : 0 < S - (lmSpinMax d - ((n + (j + 1) : ℕ) : ℝ)) := by linarith
          have h2 : 0 < S + (lmSpinMax d - ((n + (j + 1) : ℕ) : ℝ)) + 1 := by linarith
          nlinarith [mul_pos h1 h2]
        have := mul_pos hfac hpos
        linarith
      have hPE : H *ᵥ (lmTotPlus d *ᵥ v) = a • (lmTotPlus d *ᵥ v) := by
        rw [mulVec_mulVec, hHP, ← mulVec_mulVec, hE, mulVec_smul]
      have hPC : lmCasimir d *ᵥ (lmTotPlus d *ᵥ v) = (S * (S + 1)) • (lmTotPlus d *ᵥ v) := by
        rw [mulVec_mulVec, lm_casimir_commute_plus, ← mulVec_mulVec, hC, mulVec_smul]
      exact ih _ a (lm_plus_supp hv') hpne hPE hPC
  intro k v a hv hvne hE hC
  have hbound := lm_spin_s_casimir_sz_bound hv hvne S hS hC
  have hnk : n ≤ k := by
    have h := (abs_le.mp hbound).2
    simp only [S] at h
    have : (n : ℝ) ≤ k := by linarith
    exact_mod_cast this
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnk
  exact key j v a hv hvne hE hC

/-- **Lowest energy of total spin `S` for arbitrary site spins.** For every graph, sublattice
and real exchange, and `2n ≤ Σ(d x - 1)` (so `S = Σ S_x - n ≥ 0`), every eigenvector of the
Hamiltonian with Casimir eigenvalue `S(S+1)`, in any magnetization sector, has energy at least
the ground energy `E_n` of the sector `S^z = S`. -/
theorem lm_spin_s_spin_level (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (n : ℕ)
    (hn : 2 * n ≤ ∑ x, (d x - 1)) (hd : ∀ x, 1 ≤ d x) :
    let S := lmSpinMax d - n
    ∀ (k : ℕ) (v : LMCfg d → ℝ) (a : ℝ), (∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = k) → v ≠ 0 →
      lmHeisenberg (d := d) G A J *ᵥ v = a • v → lmCasimir d *ᵥ v = (S * (S + 1)) • v →
      lmGround (d := d) G A J n ≤ a := by
  exact lm_gen_spin_level (lm_heisenberg_isSymm G A J) (lm_heisenberg_commute_plus G A J) n hn hd

/-- **The ladder Casimir is the square of the total spin.** -/
theorem lm_casimir_eq_bond_sum : lmCasimir d = ∑ x, ∑ y, lmBond (d := d) x y := by
  simp only [lmBond, sum_add_distrib, ← smul_sum, ← Finset.sum_mul_sum]
  rw [← lmTotZ, ← lmTotPlus, ← lmTotMinus, lmCasimir]
  exact (dot_ring _ _ _ lm_tot_plus_minus).symm

/-- **On-site value of the exchange: `S_x · S_x = S_x (S_x + 1)`.** -/
theorem lm_bond_self (x : V) :
    lmBond (d := d) x x =
      ((((d x : ℝ) - 1) / 2) * (((d x : ℝ) - 1) / 2 + 1)) • (1 : Matrix (LMCfg d) (LMCfg d) ℝ) := by
  have h := dot_ring _ _ _ (spin_plus_minus_commutator (d x))
  rw [spin_casimir] at h
  have := congrArg (lmSiteOp d x) h
  simp only [lm_siteOp_add, lm_siteOp_smul, lm_siteOp_one, ← lm_siteOp_mul_same] at this
  rw [lmBond, this]


/-- The component of `v` in the sector with `k` lowerings. -/
noncomputable def secProj (k : ℕ) (v : LMCfg d → ℝ) : LMCfg d → ℝ :=
  fun c => if ∑ x, (c x : ℕ) = k then v c else 0

/-- `S^z` is diagonal. -/
theorem totZ_eq_diagonal :
    lmTotZ d = diagonal fun c : LMCfg d => ∑ x, (((d x : ℝ) - 1) / 2 - ((c x : ℕ) : ℝ)) := by
  ext c c'
  have h := lm_totZ_mulVec (Pi.single c' 1) c
  rw [mulVec_single_one] at h
  rw [show lmTotZ d c c' = (lmTotZ d).col c' c from rfl, h]
  by_cases hcc : c = c'
  · subst hcc; simp
  · simp [Pi.single_apply, hcc, diagonal_apply_ne _ hcc]

/-- A matrix commuting with `S^z` has no entries between different sectors. -/
theorem entry_eq_zero {M : Matrix (LMCfg d) (LMCfg d) ℝ}
    (hM : M * lmTotZ d = lmTotZ d * M) {c c' : LMCfg d}
    (hcc : ∑ x, (c x : ℕ) ≠ ∑ x, (c' x : ℕ)) : M c c' = 0 := by
  have h := congrFun (congrFun hM c) c'
  rw [totZ_eq_diagonal, mul_diagonal, diagonal_mul] at h
  have hne : ∑ x, (((d x : ℝ) - 1) / 2 - ((c' x : ℕ) : ℝ)) ≠
      ∑ x, (((d x : ℝ) - 1) / 2 - ((c x : ℕ) : ℝ)) := by
    simp only [sum_sub_distrib]
    intro heq
    apply hcc
    have : (∑ x, ((c x : ℕ) : ℝ)) = ∑ x, ((c' x : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have h2 : M c c' * (∑ x, (((d x : ℝ) - 1) / 2 - ((c' x : ℕ) : ℝ)) -
      ∑ x, (((d x : ℝ) - 1) / 2 - ((c x : ℕ) : ℝ))) = 0 := by
    rw [mul_sub, h]; ring
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact h3
  · exact absurd (sub_eq_zero.mp h3) hne

/-- A matrix commuting with `S^z` commutes with the sector projections. -/
theorem mulVec_secProj {M : Matrix (LMCfg d) (LMCfg d) ℝ}
    (hM : M * lmTotZ d = lmTotZ d * M) (k : ℕ) (v : LMCfg d → ℝ) :
    M *ᵥ secProj k v = secProj k (M *ᵥ v) := by
  funext c
  simp only [mulVec, dotProduct, secProj]
  by_cases hc : ∑ x, (c x : ℕ) = k
  · rw [if_pos hc]
    refine sum_congr rfl fun c' _ => ?_
    by_cases hc' : ∑ x, (c' x : ℕ) = k
    · rw [if_pos hc']
    · rw [if_neg hc', entry_eq_zero hM (by omega)]
      simp
  · rw [if_neg hc]
    refine sum_eq_zero fun c' _ => ?_
    by_cases hc' : ∑ x, (c' x : ℕ) = k
    · rw [if_pos hc', entry_eq_zero hM (by omega), zero_mul]
    · rw [if_neg hc', mul_zero]

/-- The ladder Casimir commutes with `S^z`. -/
theorem lm_casimir_commute_z : lmCasimir d * lmTotZ d = lmTotZ d * lmCasimir d := by
  have hZP := lm_tot_z_plus (d := d)
  have hZM := lm_tot_z_minus (d := d)
  have key : lmCasimir d * lmTotZ d - lmTotZ d * lmCasimir d =
      -(lmTotMinus d * (lmTotZ d * lmTotPlus d - lmTotPlus d * lmTotZ d - lmTotPlus d)) -
        ((lmTotZ d * lmTotMinus d - lmTotMinus d * lmTotZ d + lmTotMinus d) * lmTotPlus d) := by
    unfold lmCasimir
    noncomm_ring
  rw [hZP, hZM, sub_self, neg_add_cancel, mul_zero, zero_mul, neg_zero, sub_zero] at key
  exact sub_eq_zero.mp key

/-- Form of `lm_spin_s_spin_level_general` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_spin_level_general {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHP : H * lmTotPlus d = lmTotPlus d * H) (hHZ : H * lmTotZ d = lmTotZ d * H)
    (n : ℕ) (hn : 2 * n ≤ ∑ x, (d x - 1)) (hd : ∀ x, 1 ≤ d x) :
    let S := lmSpinMax d - n
    ∀ (v : LMCfg d → ℝ) (a : ℝ), v ≠ 0 →
      H *ᵥ v = a • v → lmCasimir d *ᵥ v = (S * (S + 1)) • v →
      lmGroundOf H n ≤ a := by
  intro S v a hv hE hC
  obtain ⟨c0, hc0⟩ : ∃ c, v c ≠ 0 := by
    by_contra h; push_neg at h; exact hv (funext h)
  set k := ∑ x, (c0 x : ℕ)
  have hsupp : ∀ c, secProj k v c ≠ 0 → ∑ x, (c x : ℕ) = k := by
    intro c hc
    by_contra h
    exact hc (if_neg h)
  have hne : secProj k v ≠ 0 := fun h => hc0 (by
    have := congrFun h c0
    simpa [secProj, k] using this)
  have hsmul : ∀ b : ℝ, secProj k (b • v) = b • secProj k v := by
    intro b; funext c; simp only [secProj, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
  refine lm_gen_spin_level hHS hHP n hn hd k (secProj k v) a hsupp hne ?_ ?_
  · rw [mulVec_secProj (hHZ), hE, hsmul]
  · rw [mulVec_secProj lm_casimir_commute_z, hC, hsmul]

/-- **Lowest energy of total spin `S`, over all vectors.** For every graph, sublattice and
real exchange, and `2n ≤ Σ(d x - 1)` (`S = Σ S_x - n ≥ 0`), every nonzero eigenvector of the
Hamiltonian with Casimir eigenvalue `S(S+1)`, with no restriction on its magnetization, has
energy at least the ground energy `E_n` of the sector `S^z = S`. -/
theorem lm_spin_s_spin_level_general (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ)
    (n : ℕ) (hn : 2 * n ≤ ∑ x, (d x - 1)) (hd : ∀ x, 1 ≤ d x) :
    let S := lmSpinMax d - n
    ∀ (v : LMCfg d → ℝ) (a : ℝ), v ≠ 0 →
      lmHeisenberg (d := d) G A J *ᵥ v = a • v → lmCasimir d *ᵥ v = (S * (S + 1)) • v →
      lmGround (d := d) G A J n ≤ a := by
  exact lm_gen_spin_level_general (lm_heisenberg_isSymm G A J) (lm_heisenberg_commute_plus G A J)
    (lm_heisenberg_commute_z G A J) n hn hd

end

end Coelestis.CondensedMatter
