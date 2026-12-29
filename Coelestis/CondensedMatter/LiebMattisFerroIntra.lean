import Coelestis.CondensedMatter.LiebMattisSpinSMultiplet

/-!
# CD-22 · Lieb–Mattis with ferromagnetic bonds inside the sublattices

Theory: the Lieb–Mattis theorem (Lieb and Mattis, 1962) for arbitrary site spins with the g² = 0
case of the 1962 exchange condition: antiferromagnetic (or vanishing) couplings between the two
sublattices and ferromagnetic (or vanishing) couplings inside each sublattice. The ground level
of the finite system is exactly one multiplet of total spin `|S_A - S_B|`, sector ground states
are nondegenerate and Marshall-positive, and the lowest level of total spin `S` increases with
`S ≥ |S_A - S_B|` in the sense of the Lieb–Mattis ordering.

Setting and assumptions (explicit hypotheses of every headline theorem):
* finite site set `V`, sublattice `A` (complement `B = Aᶜ`), site spins
  `S_x = (d x - 1)/2 ≥ 1/2` (`hd : ∀ x, 2 ≤ d x`);
* inter-sublattice exchange: a finite graph `G` every edge of which joins `A` to
  `B` (`hAB`), with `J x y > 0` on its edges (`hJ`); the inter-sublattice part of the
  Hamiltonian is `lmHeisenberg G A J = Σ_{x ∈ A, x ~ y} J x y S_x · S_y` (couplings off `G`
  vanish, so `G` is the support of the antiferromagnetic bonds);
* intra-sublattice exchange: any `K : V → V → ℝ` with `K x y ≤ 0` whenever `x ≠ y` lie in the
  same sublattice (`hK`); `lmIntra A K = Σ_{x ≠ y, same sublattice} K x y S_x · S_y` over
  ordered pairs (values of `K` between the sublattices are not read);
* connectivity: a connected graph `Gc` (`hGc`) each edge of which is an antiferromagnetic bond
  of `G` or a strictly ferromagnetic same-sublattice pair, `K x y < 0` or `K y x < 0` (`hcov`).
  Taking `Gc` to be the graph of all nonzero couplings, this is the connectivity assumption of
  Lieb–Mattis (1962); `Gc = G` recovers the case of a connected antiferromagnetic graph.
The Hamiltonian is `lmLMHam G A J K = lmHeisenberg G A J + lmIntra A K`; for `K = 0` it is the
Hamiltonian of CD-22.17–CD-22.33 (`lm_ferro_reduces`). `lmSecOf H n` is the matrix of `H` on the
sector with `n` lowerings (`S^z = Σ S_x - n`) and `lmGroundOf H n` its ground energy;
`n* = min(2S_A, 2S_B)` is the sector `S^z = |S_A - S_B|`.

Proved, for `H = lmLMHam G A J K`:
* `lm_ferro_marshall`: every nonempty sector has a simple ground eigenvalue with a
  Marshall-positive ground vector;
* `lm_ferro_sector_order`, `lm_ferro_global_ground`, `lm_ferro_global_ground_two_sided`: the
  sector ground energies decrease strictly down to `n*` and do not decrease after it, every
  sector eigenvalue is `≥ E_{n*}`, strictly when `|S^z| > |S_A - S_B|`;
* `lm_ferro_spin_level`: `E_n` is the lowest energy of total spin `S = Σ S_x - n` over all
  eigenvectors, for `S ≥ 0`;
* `lm_ferro_multiplet_energy`, `lm_ferro_full_ground`, `lm_ferro_ground_spin`,
  `lm_ferro_ground_degeneracy`: the full Hamiltonian has ground energy `E_{n*}`, every ground
  vector has total spin `|S_A - S_B|` (`lm_spin_s_ground_spin_value`), and the ground level is
  exactly `(2|S_A - S_B| + 1)`-fold degenerate.

Proof sketch. The chain of CD-22.17–CD-22.33 is stated in its generic form (`lm_gen_*`) for any
Hamiltonian that is symmetric, commutes with `S⁺` and `S^z`, is spin-flip invariant and has the
Marshall–Perron–Frobenius property `LMMarshall`; here `lmLMHam` is shown to have them. The
intra-sublattice part is a Heisenberg model on the complete graph, so symmetry, commutation and
flip invariance are CD-22.14, CD-22.15 and `lm_heisenberg_flip`. Marshall: an off-diagonal entry
of `S_x · S_y` with `x, y` in one sublattice moves one unit between `x` and `y`, which leaves
`Σ_{z ∈ A} c z` and hence the Marshall sign unchanged, so its sign-changed entry is `K x y`
times a nonnegative number, `≤ 0`. Adding these to the inter-sublattice entries (CD-22.17's
`lm_marshall_offdiag`, `lm_marshall_step`) keeps every sign-changed off-diagonal entry `≤ 0` and
the entries of exchange moves along `G` `< 0`. An exchange move across a strictly ferromagnetic
same-sublattice pair has a strictly negative sign-changed entry as well, so every exchange move
along `Gc` is strictly negative, the moves along the connected `Gc` connect each sector
(`lm_reach`), and the engine `lm_marshall_engine` applies.

Not covered: the threshold case g² > 0 of the 1962 condition (intra-sublattice couplings up to
`g²` and inter-sublattice couplings at least `g²`, in particular intra-sublattice
antiferromagnetic couplings); infinite lattices.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- Intra-sublattice coupling: `K x y` when `x` and `y` lie in the same sublattice, else `0`. -/
noncomputable def lmIntraCoupling (A : Finset V) (K : V → V → ℝ) : V → V → ℝ :=
  fun x y => if (x ∈ A ↔ y ∈ A) then K x y else 0

variable (d) in
/-- The intra-sublattice exchange `Σ_{x ≠ y, same sublattice} K x y S_x · S_y` (ordered pairs),
written as a Heisenberg model on the complete graph. -/
noncomputable def lmIntra (A : Finset V) (K : V → V → ℝ) : Matrix (LMCfg d) (LMCfg d) ℝ :=
  lmHeisenberg (d := d) (⊤ : SimpleGraph V) Finset.univ (lmIntraCoupling A K)

variable (d) in
/-- The Lieb–Mattis Hamiltonian with antiferromagnetic inter-sublattice bonds `J` on `G` and
intra-sublattice bonds `K`. -/
noncomputable def lmLMHam (G : SimpleGraph V) (A : Finset V) (J K : V → V → ℝ) :
    Matrix (LMCfg d) (LMCfg d) ℝ :=
  lmHeisenberg (d := d) G A J + lmIntra d A K

/-- **The intra-sublattice term generalizes the CD-22 Hamiltonian.** With `K = 0`,
`lmLMHam` is the Hamiltonian `lmHeisenberg G A J` of CD-22.14–CD-22.33. -/
theorem lm_ferro_reduces (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) :
    lmLMHam d G A J 0 = lmHeisenberg (d := d) G A J := by
  have h0 : lmIntraCoupling A (0 : V → V → ℝ) = 0 := by
    funext x y; simp [lmIntraCoupling]
  simp [lmLMHam, lmIntra, h0, lmHeisenberg]

/-- `lmLMHam` commutes with the total raising operator. -/
theorem lm_ferro_commute_plus (G : SimpleGraph V) (A : Finset V) (J K : V → V → ℝ) :
    lmLMHam d G A J K * lmTotPlus d = lmTotPlus d * lmLMHam d G A J K := by
  simp only [lmLMHam, lmIntra, add_mul, mul_add, lm_heisenberg_commute_plus]

/-- `lmLMHam` commutes with the total `S^z`. -/
theorem lm_ferro_commute_z (G : SimpleGraph V) (A : Finset V) (J K : V → V → ℝ) :
    lmLMHam d G A J K * lmTotZ d = lmTotZ d * lmLMHam d G A J K := by
  simp only [lmLMHam, lmIntra, add_mul, mul_add, lm_heisenberg_commute_z]

/-! The Hamiltonian `lmLMHam` is admissible (proof-only). -/

variable {A : Finset V}

private lemma g_spinZ_ne (m : ℕ) {a b : Fin m} (h : a ≠ b) : spinZ m a b = 0 := by
  unfold spinZ; exact diagonal_apply_ne _ h

private lemma g_plus_nonneg (m : ℕ) (a b : Fin m) : 0 ≤ spinPlus m a b := by
  unfold spinPlus; split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_refl _

private lemma g_plus_zero (m : ℕ) {a b : Fin m} (h : ¬ (a : ℕ) + 1 = b) :
    spinPlus m a b = 0 := by
  unfold spinPlus; exact if_neg h

private lemma g_minus_apply (m : ℕ) (a b : Fin m) : spinMinus m a b = spinPlus m b a := rfl

/-- A move between two sites of one sublattice keeps the lowering count of `A`. -/
private lemma g_sum_A_eq {x y : V} (hxy : x ≠ y) (hsame : x ∈ A ↔ y ∈ A) {c c' : LMCfg d}
    (hag : ∀ z, z ≠ x → z ≠ y → c z = c' z) (hcons : (c x : ℕ) + c y = c' x + c' y) :
    ∑ z ∈ A, (c z : ℕ) = ∑ z ∈ A, (c' z : ℕ) := by
  by_cases hx : x ∈ A
  · have hy' : y ∈ A.erase x := mem_erase.mpr ⟨hxy.symm, hsame.mp hx⟩
    rw [← add_sum_erase A (fun z => (c z : ℕ)) hx, ← add_sum_erase A (fun z => (c' z : ℕ)) hx,
      ← add_sum_erase _ (fun z => (c z : ℕ)) hy', ← add_sum_erase _ (fun z => (c' z : ℕ)) hy']
    have hrest : ∑ z ∈ (A.erase x).erase y, (c z : ℕ) =
        ∑ z ∈ (A.erase x).erase y, (c' z : ℕ) := sum_congr rfl fun z hz => by
      rw [hag z (ne_of_mem_erase (mem_of_mem_erase hz)) (ne_of_mem_erase hz)]
    omega
  · have hy : y ∉ A := fun h => hx (hsame.mpr h)
    exact sum_congr rfl fun z hz => by
      rw [hag z (fun h => hx (h ▸ hz)) (fun h => hy (h ▸ hz))]

/-- Sign-changed off-diagonal bond entries inside one sublattice are nonnegative. -/
private lemma g_intra_term {x y : V} (hxy : x ≠ y) (hsame : x ∈ A ↔ y ∈ A) {c c' : LMCfg d}
    (hne : c ≠ c') : 0 ≤ lmSign A c * lmBond (d := d) x y c c' * lmSign A c' := by
  rw [lm_bond_apply hxy]
  split_ifs with hag
  · have hZ : spinZ (d x) (c x) (c' x) * spinZ (d y) (c y) (c' y) = 0 := by
      by_cases hcx : c x = c' x
      · by_cases hcy : c y = c' y
        · exfalso; apply hne; funext z
          by_cases hzx : z = x
          · subst hzx; exact hcx
          · by_cases hzy : z = y
            · subst hzy; exact hcy
            · exact hag z hzx hzy
        · rw [g_spinZ_ne _ hcy, mul_zero]
      · rw [g_spinZ_ne _ hcx, zero_mul]
    have hsgn : (c x : ℕ) + c y = c' x + c' y → lmSign A c * lmSign A c' = 1 := fun h => by
      have hs := g_sum_A_eq hxy hsame hag h
      have : lmSign A c' = lmSign A c := by unfold lmSign; rw [hs]
      rw [this, ← sq, lm_sign_sq]
    have t1 : 0 ≤ lmSign A c * lmSign A c' *
        (spinPlus (d x) (c x) (c' x) * spinMinus (d y) (c y) (c' y)) := by
      by_cases h1 : (c x : ℕ) + 1 = c' x
      · by_cases h2 : (c' y : ℕ) + 1 = c y
        · rw [hsgn (by omega), one_mul]
          exact mul_nonneg (g_plus_nonneg _ _ _) (g_plus_nonneg _ _ _)
        · rw [g_minus_apply, g_plus_zero _ h2, mul_zero, mul_zero]
      · rw [g_plus_zero _ h1, zero_mul, mul_zero]
    have t2 : 0 ≤ lmSign A c * lmSign A c' *
        (spinMinus (d x) (c x) (c' x) * spinPlus (d y) (c y) (c' y)) := by
      by_cases h1 : (c' x : ℕ) + 1 = c x
      · by_cases h2 : (c y : ℕ) + 1 = c' y
        · rw [hsgn (by omega), one_mul]
          exact mul_nonneg (g_plus_nonneg _ _ _) (g_plus_nonneg _ _ _)
        · rw [g_plus_zero _ h2, mul_zero, mul_zero]
      · rw [g_minus_apply, g_plus_zero _ h1, zero_mul, mul_zero]
    rw [hZ]
    have key : lmSign A c * (0 + 1 / 2 *
        (spinPlus (d x) (c x) (c' x) * spinMinus (d y) (c y) (c' y) +
          spinMinus (d x) (c x) (c' x) * spinPlus (d y) (c y) (c' y))) * lmSign A c' =
        1 / 2 * (lmSign A c * lmSign A c' *
          (spinPlus (d x) (c x) (c' x) * spinMinus (d y) (c y) (c' y))) +
        1 / 2 * (lmSign A c * lmSign A c' *
          (spinMinus (d x) (c x) (c' x) * spinPlus (d y) (c y) (c' y))) := by ring
    rw [key]
    exact add_nonneg (mul_nonneg (by norm_num) t1) (mul_nonneg (by norm_num) t2)
  · simp

private lemma g_plus_pos (m : ℕ) {a b : Fin m} (h : (a : ℕ) + 1 = b) : 0 < spinPlus m a b := by
  unfold spinPlus
  rw [if_pos h]
  have hb := b.2
  apply Real.sqrt_pos.mpr
  apply mul_pos
  · exact_mod_cast (show 0 < (b : ℕ) by omega)
  · have : ((b : ℕ) : ℝ) < m := by exact_mod_cast hb
    linarith

/-- An exchange move across a same-sublattice pair gives a positive sign-changed bond entry. -/
private lemma g_intra_term_pos {x y : V} (hxy : x ≠ y) (hsame : x ∈ A ↔ y ∈ A) {c c' : LMCfg d}
    (hag : ∀ z, z ≠ x → z ≠ y → c z = c' z)
    (hmove : ((c' x : ℕ) + 1 = c x ∧ (c' y : ℕ) = c y + 1) ∨
      ((c x : ℕ) + 1 = c' x ∧ (c y : ℕ) = c' y + 1)) :
    0 < lmSign A c * lmBond (d := d) x y c c' * lmSign A c' := by
  rw [lm_bond_apply hxy, if_pos hag]
  have hcx : c x ≠ c' x := fun h => by
    rcases hmove with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h] at h1 <;> omega
  have hss : lmSign A c * lmSign A c' = 1 := by
    have hs := g_sum_A_eq hxy hsame hag
      (by rcases hmove with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
    have : lmSign A c' = lmSign A c := by unfold lmSign; rw [hs]
    rw [this, ← sq, lm_sign_sq]
  rw [g_spinZ_ne _ hcx, zero_mul, zero_add]
  have key : ∀ P : ℝ, lmSign A c * (1 / 2 * P) * lmSign A c' =
      1 / 2 * (lmSign A c * lmSign A c') * P := fun P => by ring
  rw [key, hss, mul_one]
  rcases hmove with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [g_plus_zero _ (by omega : ¬ (c x : ℕ) + 1 = c' x), zero_mul, zero_add, g_minus_apply]
    exact mul_pos (by norm_num) (mul_pos (g_plus_pos _ h1) (g_plus_pos _ h2.symm))
  · rw [g_minus_apply (d x), g_plus_zero _ (by omega : ¬ (c' x : ℕ) + 1 = c x), zero_mul,
      add_zero, g_minus_apply]
    exact mul_pos (by norm_num) (mul_pos (g_plus_pos _ h1) (g_plus_pos _ h2.symm))

/-- One sign-changed term of the intra-sublattice sum is nonpositive off the diagonal. -/
private lemma g_intra_bond_nonpos (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) {c c' : LMCfg d} (hne : c ≠ c')
    (p : V × V) :
    lmSign A c * (lmIntraCoupling A K p.1 p.2 * lmBond (d := d) p.1 p.2 c c') *
      lmSign A c' ≤ 0 := by
  by_cases hpe : p.1 = p.2
  · rw [hpe, lm_bond_self, Matrix.smul_apply, Matrix.one_apply_ne hne]
    simp
  have hpne : p.1 ≠ p.2 := hpe
  simp only [lmIntraCoupling]
  split_ifs with hs
  · have h1 := g_intra_term (A := A) hpne hs hne
    have h2 := hK p.1 p.2 hpne hs
    calc lmSign A c * (K p.1 p.2 * lmBond (d := d) p.1 p.2 c c') * lmSign A c' =
        K p.1 p.2 * (lmSign A c * lmBond (d := d) p.1 p.2 c c' * lmSign A c') := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2 h1
  · simp

/-- **Marshall sign rule for ferromagnetic intra-sublattice bonds.** -/
private lemma g_intra_signed (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) {c c' : LMCfg d} (hne : c ≠ c') :
    lmSign A c * lmIntra d A K c c' * lmSign A c' ≤ 0 := by
  unfold lmIntra
  rw [lm_heisenberg_apply, Finset.mul_sum, Finset.sum_mul]
  exact sum_nonpos fun p _ => g_intra_bond_nonpos K hK hne p

/-- An exchange move along a strictly ferromagnetic same-sublattice pair gives a strictly
negative sign-changed intra-sublattice entry. -/
private lemma g_intra_signed_neg (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) {x y : V} (hxy : x ≠ y)
    (hsame : x ∈ A ↔ y ∈ A) (hKneg : K x y < 0 ∨ K y x < 0) {c c' : LMCfg d}
    (h1 : (c' x : ℕ) + 1 = c x) (h2 : (c' y : ℕ) = c y + 1)
    (hrest : ∀ z, z ≠ x → z ≠ y → c' z = c z) :
    lmSign A c * lmIntra d A K c c' * lmSign A c' < 0 := by
  have hne : c ≠ c' := by intro h; rw [h] at h1; omega
  have hag : ∀ z, z ≠ x → z ≠ y → c z = c' z := fun z hx hy => (hrest z hx hy).symm
  have mem : ∀ u v : V, u ≠ v → (u, v) ∈ spinBonds (⊤ : SimpleGraph V) univ := fun u v huv => by
    unfold spinBonds; simpa using huv
  obtain ⟨p, hp, hneg⟩ : ∃ p ∈ spinBonds (⊤ : SimpleGraph V) univ,
      lmSign A c * (lmIntraCoupling A K p.1 p.2 * lmBond (d := d) p.1 p.2 c c') *
        lmSign A c' < 0 := by
    rcases hKneg with hk | hk
    · refine ⟨(x, y), mem x y hxy, ?_⟩
      have hpos := g_intra_term_pos (A := A) hxy hsame hag (Or.inl ⟨h1, h2⟩)
      show lmSign A c * (lmIntraCoupling A K x y * lmBond (d := d) x y c c') * lmSign A c' < 0
      rw [show lmIntraCoupling A K x y = K x y from if_pos hsame]
      calc lmSign A c * (K x y * lmBond (d := d) x y c c') * lmSign A c' =
          K x y * (lmSign A c * lmBond (d := d) x y c c' * lmSign A c') := by ring
        _ < 0 := mul_neg_of_neg_of_pos hk hpos
    · refine ⟨(y, x), mem y x hxy.symm, ?_⟩
      have hpos := g_intra_term_pos (A := A) hxy.symm hsame.symm
        (fun z hzy hzx => hag z hzx hzy) (Or.inr ⟨by omega, h1.symm⟩)
      show lmSign A c * (lmIntraCoupling A K y x * lmBond (d := d) y x c c') * lmSign A c' < 0
      rw [show lmIntraCoupling A K y x = K y x from if_pos hsame.symm]
      calc lmSign A c * (K y x * lmBond (d := d) y x c c') * lmSign A c' =
          K y x * (lmSign A c * lmBond (d := d) y x c c' * lmSign A c') := by ring
        _ < 0 := mul_neg_of_neg_of_pos hk hpos
  unfold lmIntra
  rw [lm_heisenberg_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.add_sum_erase _ _ hp]
  have hrest' := sum_nonpos fun q (_ : q ∈ (spinBonds (⊤ : SimpleGraph V) univ).erase p) =>
    g_intra_bond_nonpos (A := A) K hK hne q
  linarith

private lemma g_step_sum {G : SimpleGraph V} {c c' : LMCfg d} (hst : LMStep G c c') :
    ∑ z, (c' z : ℕ) = ∑ z, (c z : ℕ) := by
  obtain ⟨x, y, hadj, h1, h2, hrest⟩ := hst
  have hxy := hadj.ne
  have hpt : ∀ w, (c' w : ℕ) + (if w = x then 1 else 0) = c w + (if w = y then 1 else 0) := by
    intro w
    by_cases hwx : w = x
    · subst hwx; rw [if_pos rfl, if_neg hxy, h1, add_zero]
    · by_cases hwy : w = y
      · subst hwy; rw [if_neg hwx, if_pos rfl, h2]
      · rw [if_neg hwx, if_neg hwy, hrest w hwx hwy]
  have h := Finset.sum_congr rfl (fun w (_ : w ∈ univ) => hpt w)
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _),
    if_pos (mem_univ _)] at h
  omega

private lemma g_ferro_symm (G : SimpleGraph V) (A : Finset V) (J K : V → V → ℝ) :
    (lmLMHam d G A J K).IsSymm :=
  (lm_heisenberg_isSymm G A J).add (lm_heisenberg_isSymm _ _ _)

private lemma g_ferro_flip (G : SimpleGraph V) (A : Finset V) (J K : V → V → ℝ)
    (c c' : LMCfg d) :
    lmLMHam d G A J K (lmFlip d c) (lmFlip d c') = lmLMHam d G A J K c c' := by
  simp only [lmLMHam, lmIntra, Matrix.add_apply, lm_heisenberg_flip]

/-- Marshall–Perron–Frobenius property of `lmLMHam`. -/
private lemma g_ferro_marshall (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) :
    LMMarshall A (lmLMHam d G A J K) := by
  intro n hn
  have : Nonempty (LMSector d n) := lm_sector_nonempty (fun x => by have := hd x; omega) hn
  let Step : LMSector d n → LMSector d n → Prop := fun c c' => LMStep Gc c.1 c'.1
  have hconn : ∀ c c' : LMSector d n, Relation.ReflTransGen Step c c' := by
    intro c c'
    have lift : ∀ b, Relation.ReflTransGen (LMStep Gc) c.1 b →
        ∃ hb : ∑ x, (b x : ℕ) = n, Relation.ReflTransGen Step c ⟨b, hb⟩ := by
      intro b h
      induction h with
      | refl => exact ⟨c.2, Relation.ReflTransGen.refl⟩
      | tail _ hst ih =>
        obtain ⟨hb, hr⟩ := ih
        exact ⟨(g_step_sum hst).trans hb, hr.tail hst⟩
    obtain ⟨_, hr⟩ := lift c'.1 (lm_reach Gc hGc hd c.1 c'.1 (c.2.trans c'.2.symm))
    exact hr
  have hsplit : ∀ c c' : LMCfg d, lmSign A c * lmLMHam d G A J K c c' * lmSign A c' =
      lmSign A c * lmHeisenberg (d := d) G A J c c' * lmSign A c' +
        lmSign A c * lmIntra d A K c c' * lmSign A c' := fun c c' => by
    simp only [lmLMHam, Matrix.add_apply]
    ring
  exact lm_marshall_engine (lm_gen_sec_symm (g_ferro_symm G A J K) n)
    (fun c => lmSign A c.1) (fun c => lm_sign_sq A c.1)
    (fun c c' hne => by
      have hne' : c.1 ≠ c'.1 := fun h => hne (Subtype.ext h)
      change lmSign A c.1 * lmLMHam d G A J K c.1 c'.1 * lmSign A c'.1 ≤ 0
      rw [hsplit]
      exact add_nonpos (lm_marshall_offdiag G A hAB J hJ hne') (g_intra_signed K hK hne'))
    Step (fun c c' hst => by
      obtain ⟨x, y, hadj, h1, h2, hrest⟩ := hst
      have hne' : c.1 ≠ c'.1 := by intro h; rw [h] at h1; omega
      change lmSign A c.1 * lmLMHam d G A J K c.1 c'.1 * lmSign A c'.1 < 0
      rw [hsplit]
      rcases hcov x y hadj with hGxy | ⟨hsame, hKneg⟩
      · exact add_neg_of_neg_of_nonpos
          (lm_marshall_step G A hAB J hJ ⟨x, y, hGxy, h1, h2, hrest⟩) (g_intra_signed K hK hne')
      · exact add_neg_of_nonpos_of_neg (lm_marshall_offdiag G A hAB J hJ hne')
          (g_intra_signed_neg K hK hadj.ne hsame hKneg h1 h2 hrest))
    hconn

/-! Headline results for `lmLMHam`. -/

/-- **Marshall sign rule with ferromagnetic intra-sublattice bonds.** Every nonempty
magnetization sector has a simple complex ground eigenvalue with a normalized real ground vector
`u`, `lmSign A c * u c > 0` for every configuration `c`. -/
theorem lm_ferro_marshall (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hn : n ≤ ∑ x, (d x - 1)) :
    (∃ u : LMSector d n → ℝ, u ⬝ᵥ u = 1 ∧
      lmSecOf (lmLMHam d G A J K) n *ᵥ u = lmGroundOf (lmLMHam d G A J K) n • u ∧
      ∀ c, 0 < lmSign A c.1 * u c) ∧
    Module.finrank ℂ (Module.End.eigenspace
      (complexMatrix (lmSecOf (lmLMHam d G A J K) n)).mulVecLin
        (lmGroundOf (lmLMHam d G A J K) n : ℂ)) = 1 :=
  g_ferro_marshall G A hAB J hJ K hK Gc hGc hcov hd n hn

/-- **Lieb–Mattis sector ordering with ferromagnetic intra-sublattice bonds.** `E_{n+1} < E_n`
for `n + 1 ≤ n*`, and `E_n ≤ E_{n+1}` for `n* ≤ n < 2(S_A + S_B)`. -/
theorem lm_ferro_sector_order (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    (∀ n : ℕ, n + 1 ≤ ns →
      lmGroundOf (lmLMHam d G A J K) (n + 1) < lmGroundOf (lmLMHam d G A J K) n) ∧
    (∀ n : ℕ, ns ≤ n → n + 1 ≤ ∑ x, (d x - 1) →
      lmGroundOf (lmLMHam d G A J K) n ≤ lmGroundOf (lmLMHam d G A J K) (n + 1)) :=
  lm_gen_sector_order A (g_ferro_symm G A J K)
    (lm_ferro_commute_plus G A J K) (lm_ferro_commute_z G A J K)
    (g_ferro_marshall G A hAB J hJ K hK Gc hGc hcov hd) hd

/-- **Lieb–Mattis global ground sector with ferromagnetic intra-sublattice bonds.** Every
eigenvalue of every sector is at least `E_{n*}`, strictly above it for `n < n*`. -/
theorem lm_ferro_global_ground (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    (∀ n : ℕ, n ≤ ∑ x, (d x - 1) → ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
      lmSecOf (lmLMHam d G A J K) n *ᵥ u = a • u → lmGroundOf (lmLMHam d G A J K) ns ≤ a) ∧
    (∀ n : ℕ, n < ns → ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
      lmSecOf (lmLMHam d G A J K) n *ᵥ u = a • u → lmGroundOf (lmLMHam d G A J K) ns < a) :=
  lm_gen_global_ground A (g_ferro_symm G A J K)
    (lm_ferro_commute_plus G A J K) (lm_ferro_commute_z G A J K)
    (g_ferro_marshall G A hAB J hJ K hK Gc hGc hcov hd) hd

/-- **Two-sided exclusion with ferromagnetic intra-sublattice bonds.** Every eigenvalue of every
sector with `|S^z| > |S_A - S_B|` (`n < n*` or `N - n* < n`) lies strictly above `E_{n*}`. -/
theorem lm_ferro_global_ground_two_sided (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ n : ℕ, n ≤ ∑ x, (d x - 1) → (n < ns ∨ ∑ x, (d x - 1) - ns < n) →
      ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
        lmSecOf (lmLMHam d G A J K) n *ᵥ u = a • u → lmGroundOf (lmLMHam d G A J K) ns < a :=
  lm_gen_two_sided A (g_ferro_symm G A J K)
    (lm_ferro_commute_plus G A J K) (lm_ferro_commute_z G A J K)
    (g_ferro_marshall G A hAB J hJ K hK Gc hGc hcov hd) (g_ferro_flip G A J K) hd

/-- **Lowest level of each total spin with ferromagnetic intra-sublattice bonds.** For
`2n ≤ Σ(d x - 1)` (`S = Σ S_x - n ≥ 0`), every nonzero eigenvector of the full Hamiltonian with
Casimir eigenvalue `S(S+1)`, of any magnetization, has energy at least `E_n`. -/
theorem lm_ferro_spin_level (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hn : 2 * n ≤ ∑ x, (d x - 1)) :
    let S := lmSpinMax d - n
    ∀ (v : LMCfg d → ℝ) (a : ℝ), v ≠ 0 →
      lmLMHam d G A J K *ᵥ v = a • v → lmCasimir d *ᵥ v = (S * (S + 1)) • v →
      lmGroundOf (lmLMHam d G A J K) n ≤ a :=
  lm_gen_spin_level_general (g_ferro_symm G A J K) (lm_ferro_commute_plus G A J K)
    (lm_ferro_commute_z G A J K) n hn (fun x => by have := hd x; omega)

/-- **Ground multiplet sectors with ferromagnetic intra-sublattice bonds.** Every sector with
`n* ≤ n ≤ N - n*` has ground energy `E_{n*}`. -/
theorem lm_ferro_multiplet_energy (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ n : ℕ, ns ≤ n → n ≤ ∑ x, (d x - 1) - ns →
      lmGroundOf (lmLMHam d G A J K) n = lmGroundOf (lmLMHam d G A J K) ns :=
  lm_gen_multiplet_energy A (g_ferro_symm G A J K)
    (lm_ferro_commute_plus G A J K) (lm_ferro_commute_z G A J K)
    (g_ferro_marshall G A hAB J hJ K hK Gc hGc hcov hd) hd

/-- **Ground level of the full Hamiltonian with ferromagnetic intra-sublattice bonds.** Every
eigenvalue of `lmLMHam` is at least `E_{n*}`. -/
theorem lm_ferro_full_ground (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ (v : LMCfg d → ℝ) (a : ℝ), v ≠ 0 → lmLMHam d G A J K *ᵥ v = a • v →
      lmGroundOf (lmLMHam d G A J K) ns ≤ a :=
  lm_gen_full_ground A (g_ferro_symm G A J K)
    (lm_ferro_commute_plus G A J K) (lm_ferro_commute_z G A J K)
    (g_ferro_marshall G A hAB J hJ K hK Gc hGc hcov hd) hd

/-- **Lieb–Mattis with ferromagnetic intra-sublattice bonds: every ground vector has total spin
`|S_A - S_B|`.** Every eigenvector of energy `E_{n*}` has Casimir eigenvalue `M(M+1)`,
`M = Σ S_x - n* = |S_A - S_B|` (`lm_spin_s_ground_spin_value`). -/
theorem lm_ferro_ground_spin (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ v : LMCfg d → ℝ, lmLMHam d G A J K *ᵥ v = lmGroundOf (lmLMHam d G A J K) ns • v →
      lmCasimir d *ᵥ v = ((lmSpinMax d - ns) * (lmSpinMax d - ns + 1)) • v :=
  lm_gen_ground_spin A (g_ferro_symm G A J K)
    (lm_ferro_commute_plus G A J K) (lm_ferro_commute_z G A J K)
    (g_ferro_marshall G A hAB J hJ K hK Gc hGc hcov hd) (g_ferro_flip G A J K) hd

/-- **Degeneracy of the ground level with ferromagnetic intra-sublattice bonds.** The
eigenspace of `lmLMHam` at `E_{n*}` has dimension `N - 2n* + 1 = 2|S_A - S_B| + 1`. -/
theorem lm_ferro_ground_degeneracy (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (lmLMHam d G A J K))
      (lmGroundOf (lmLMHam d G A J K) ns)) = ∑ x, (d x - 1) - 2 * ns + 1 :=
  lm_gen_ground_degeneracy A (g_ferro_symm G A J K)
    (lm_ferro_commute_plus G A J K) (lm_ferro_commute_z G A J K)
    (g_ferro_marshall G A hAB J hJ K hK Gc hGc hcov hd) (g_ferro_flip G A J K) hd

end

end Coelestis.CondensedMatter
