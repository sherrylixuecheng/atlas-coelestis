import Coelestis.CondensedMatter.LiebMattisSpinSConnectivity
import QM.ManyBody.Lattice.MarshallGround

/-!
# CD-22 · Marshall sign rule and simple sector ground states for spin S

Theory: the Marshall–Perron–Frobenius step of the general-spin Lieb–Mattis theorem
(Lieb and Mattis, 1962): in every magnetization sector of a bipartite antiferromagnetic
Heisenberg model with arbitrary site spins, the ground state is nondegenerate and, after the
Marshall sign change, strictly positive.

Setting: finite connected graph `G` on `V`, sublattice `A` with every edge joining `A` to its
complement (`hAB`), exchange `J x y > 0` on edges, local dimensions `d x ≥ 2` (site spin
`S_x = (d x - 1)/2 ≥ 1/2`). The sector `LMSector d n` collects configurations whose lowering
counts add up to `n`, that is total `S^z = Σ S_x - n`; it is nonempty exactly when
`n ≤ Σ (d x - 1)`. `lmSectorHam G A J n` is the matrix of `lmHeisenberg` on the sector, and
`lmSign A c = (-1)^(Σ_{x ∈ A} c x)` is the Marshall sign.

Proved:
* `lm_marshall_engine`: a real symmetric matrix whose sign-changed off-diagonal entries are
  nonpositive, and strictly negative along a relation connecting all basis states, has a simple
  complex ground eigenvalue with a strictly sign-definite real ground vector;
* `lm_marshall_spin_s`: the spin-S sector statement above, for every nonempty sector.

Proof sketch: the bond `S_u · S_v` with `u ∈ A`, `v ∉ A` has nonnegative off-diagonal entries,
nonzero only for exchange moves, which change `Σ_{x ∈ A} c x` by one; hence the sign-changed
entries are nonpositive, and strictly negative for exchange moves along an edge. Exchange moves
connect each sector (`lm_reach`). The engine follows the spin-one-half argument of the vendored
`QM.ManyBody.marshall_spin_half` (lean_dft, Apache 2.0, M. A. L. Marques), whose private helper
`simple_of_no_node` is reproduced here with attribution.

Not covered: identification of the sector ground states with total spin, and the Lieb–Mattis
ordering for spin above one half.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

section engine
variable {C : Type*} [Fintype C] [DecidableEq C]

/- Reproduced from `QM.ManyBody.simple_of_no_node` (lean_dft, `QM/ManyBody/Lattice/Marshall.lean`,
Apache 2.0, Copyright (c) 2026 Miguel A. L. Marques), where it is private. -/
private theorem simple_of_no_node [Nonempty C]
    {H : Matrix C C ℝ} {e : ℝ} {v : C → ℝ} (hv : v ≠ 0) (he : H *ᵥ v = e • v)
    (node : ∀ {w : C → ℝ}, H *ᵥ w = e • w → ∀ i, w i = 0 → w = 0) :
    Module.finrank ℂ (Module.End.eigenspace (complexMatrix H).mulVecLin (e : ℂ)) = 1 := by
  classical
  let L := Module.End.eigenspace (complexMatrix H).mulVecLin (e : ℂ)
  let i : C := Classical.choice inferInstance
  let b : L := ⟨fun j => (v j : ℂ), Module.End.mem_eigenspace_iff.mpr (complexify_eigen he)⟩
  have bi : (b : C → ℂ) i ≠ 0 := by
    change (v i : ℂ) ≠ 0
    exact_mod_cast (fun hi => hv (node he i hi) : v i ≠ 0)
  have eval_inj (z : L) (hz : (z : C → ℂ) i = 0) : z = 0 := by
    obtain ⟨hre, him⟩ := complex_eigen_parts (H := H) (Module.End.mem_eigenspace_iff.mp z.property)
    have hr := node hre i (by simp [hz])
    have hi := node him i (by simp [hz])
    apply Subtype.ext
    funext j
    exact Complex.ext (congrFun hr j) (congrFun hi j)
  have hb : b ≠ 0 := fun h => bi (by rw [h]; rfl)
  apply (finrank_eq_one_iff_of_ne_zero' (K := ℂ) b hb).mpr
  intro z
  let c := (z : C → ℂ) i / (b : C → ℂ) i
  refine ⟨c, (sub_eq_zero.mp (eval_inj (z - c • b) ?_)).symm⟩
  change (z : C → ℂ) i - c * (b : C → ℂ) i = 0
  rw [show c * (b : C → ℂ) i = (z : C → ℂ) i from div_mul_cancel₀ _ bi, sub_self]

/-- **Marshall–Perron–Frobenius engine.** A real symmetric matrix `H`, signs `ε` with
`ε² = 1`, sign-changed off-diagonal entries `≤ 0`, strictly negative along a relation `Step`
whose reflexive–transitive closure joins every pair of basis states: the complex ground
eigenvalue is simple and has a normalized real eigenvector with `ε c * u c > 0` for all `c`. -/
theorem lm_marshall_engine [Nonempty C] {H : Matrix C C ℝ} (hH : H.IsSymm) (ε : C → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hoff : ∀ i j, i ≠ j → signedMatrix H ε i j ≤ 0)
    (Step : C → C → Prop) (hstep : ∀ i j, Step i j → signedMatrix H ε i j < 0)
    (hconn : ∀ i j, Relation.ReflTransGen Step i j) :
    let e := groundEnergy (complexMatrix H)
    (∃ u : C → ℝ, u ⬝ᵥ u = 1 ∧ H *ᵥ u = e • u ∧ ∀ c, 0 < ε c * u c) ∧
      Module.finrank ℂ (Module.End.eigenspace (complexMatrix H).mulVecLin (e : ℂ)) = 1 := by
  intro e
  obtain ⟨bound, v, hv, he⟩ := real_ground_data hH
  have eig_abs {u : C → ℝ} (hu : H *ᵥ u = e • u) :
      signedMatrix H ε *ᵥ (fun j => |twist ε u j|) = e • (fun j => |twist ε u j|) := by
    apply abs_eigen_of_nonpos (signed_isSymm hH ε) hoff (signed_bound bound ε hε)
    apply (signed_eigen_iff ε hε _ _).mpr
    simpa only [twist_twice ε hε] using hu
  have node {u : C → ℝ} (hu : H *ᵥ u = e • u) (i) (hi : u i = 0) : u = 0 := by
    let w := fun j => |twist ε u j|
    have vanish : ∀ j, w j = 0 := by
      intro j
      induction hconn i j with
      | refl => simp [w, twist, hi]
      | tail _ hst ih =>
        exact zero_of_negative_bond hoff (fun _ => abs_nonneg _) (eig_abs hu)
          (hstep _ _ hst) ih
    have hz : twist ε u = 0 := funext fun j => abs_eq_zero.mp (vanish j)
    rw [← twist_twice ε hε u, hz]
    funext j
    exact mul_zero _
  constructor
  · let w := fun j => |twist ε v j|
    have pos (j) : 0 < w j := by
      apply abs_pos.mpr
      refine mul_ne_zero (fun h => ?_) (fun h => hv (node he j h))
      have := hε j
      rw [h] at this
      norm_num at this
    let u := twist ε w
    have hu : H *ᵥ u = e • u := (signed_eigen_iff ε hε w e).mp (eig_abs he)
    have sign (j) : 0 < ε j * u j := by
      change 0 < twist ε (twist ε w) j
      rw [twist_twice ε hε]
      exact pos j
    have hn : 0 < u ⬝ᵥ u := by
      rw [show u ⬝ᵥ u = w ⬝ᵥ w from twist_dot ε hε w w]
      exact Finset.sum_pos (fun j _ => mul_pos (pos j) (pos j)) Finset.univ_nonempty
    let c := (Real.sqrt (u ⬝ᵥ u))⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hn)
    refine ⟨c • u, ?_, ?_, fun j => ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      dsimp [c]
      field_simp
      nlinarith [Real.sq_sqrt hn.le]
    · rw [mulVec_smul, hu, smul_comm]
    · change 0 < ε j * (c * u j)
      rw [mul_left_comm]
      exact mul_pos hc (sign j)
  · exact simple_of_no_node hv he node

end engine

section model
variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- The magnetization sector: configurations with `n` lowerings in total. -/
abbrev LMSector (d : V → ℕ) (n : ℕ) := {c : LMCfg d // ∑ x, (c x : ℕ) = n}

/-- The Heisenberg matrix on a magnetization sector. -/
noncomputable def lmSectorHam (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (n : ℕ) :
    Matrix (LMSector d n) (LMSector d n) ℝ :=
  fun c c' => lmHeisenberg (d := d) G A J c.1 c'.1

/-- The Marshall sign `(-1)^(Σ_{x ∈ A} c x)`. -/
noncomputable def lmSign (A : Finset V) (c : LMCfg d) : ℝ := (-1) ^ (∑ x ∈ A, (c x : ℕ))

theorem lm_sign_sq (A : Finset V) (c : LMCfg d) : lmSign A c ^ 2 = 1 := by
  unfold lmSign
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- Entry of a bond exchange. -/
theorem lm_bond_apply {x y : V} (hxy : x ≠ y) (c c' : LMCfg d) :
    lmBond (d := d) x y c c' =
      if ∀ z, z ≠ x → z ≠ y → c z = c' z then
        spinZ (d x) (c x) (c' x) * spinZ (d y) (c y) (c' y) +
          1 / 2 * (spinPlus (d x) (c x) (c' x) * spinMinus (d y) (c y) (c' y) +
            spinMinus (d x) (c x) (c' x) * spinPlus (d y) (c y) (c' y))
      else 0 := by
  unfold lmBond
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply, lm_siteOp_mul_ne_apply hxy, lm_siteOp_mul_ne_apply hxy,
    lm_siteOp_mul_ne_apply hxy]
  split_ifs <;> simp

private lemma spinZ_symm (m : ℕ) (a b : Fin m) : spinZ m a b = spinZ m b a := by
  unfold spinZ
  by_cases h : a = b
  · subst h; rfl
  · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]

private lemma spinZ_ne (m : ℕ) {a b : Fin m} (h : a ≠ b) : spinZ m a b = 0 := by
  unfold spinZ; exact diagonal_apply_ne _ h

private lemma plus_nonneg (m : ℕ) (a b : Fin m) : 0 ≤ spinPlus m a b := by
  unfold spinPlus; split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_refl _

private lemma plus_zero (m : ℕ) {a b : Fin m} (h : ¬ (a : ℕ) + 1 = b) : spinPlus m a b = 0 := by
  unfold spinPlus; exact if_neg h

private lemma plus_pos (m : ℕ) {a b : Fin m} (h : (a : ℕ) + 1 = b) : 0 < spinPlus m a b := by
  unfold spinPlus
  rw [if_pos h]
  have hb := b.2
  apply Real.sqrt_pos.mpr
  apply mul_pos
  · exact_mod_cast (show 0 < (b : ℕ) by omega)
  · have : ((b : ℕ) : ℝ) < m := by exact_mod_cast hb
    linarith

private lemma minus_apply (m : ℕ) (a b : Fin m) : spinMinus m a b = spinPlus m b a := rfl

/-- Bond entries are symmetric. -/
theorem lm_bond_symm {x y : V} (hxy : x ≠ y) (c c' : LMCfg d) :
    lmBond (d := d) x y c' c = lmBond (d := d) x y c c' := by
  rw [lm_bond_apply hxy, lm_bond_apply hxy]
  by_cases h : ∀ z, z ≠ x → z ≠ y → c z = c' z
  · have h' : ∀ z, z ≠ x → z ≠ y → c' z = c z := fun z hx hy => (h z hx hy).symm
    rw [if_pos h, if_pos h', spinZ_symm (d x), spinZ_symm (d y), minus_apply, minus_apply,
      minus_apply, minus_apply]
    ring
  · have h' : ¬ ∀ z, z ≠ x → z ≠ y → c' z = c z :=
      fun h' => h fun z hx hy => (h' z hx hy).symm
    rw [if_neg h, if_neg h']

private lemma bond_mem {G : SimpleGraph V} {A : Finset V} {p : V × V} (hp : p ∈ spinBonds G A) :
    p.1 ∈ A ∧ G.Adj p.1 p.2 := by
  classical
  exact (mem_filter.mp hp).2

private lemma bond_of {G : SimpleGraph V} {A : Finset V} {x y : V} (hx : x ∈ A)
    (hxy : G.Adj x y) : (x, y) ∈ spinBonds G A := by
  classical
  exact mem_filter.mpr ⟨mem_univ _, hx, hxy⟩

theorem lm_heisenberg_apply (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ)
    (c c' : LMCfg d) :
    lmHeisenberg (d := d) G A J c c' = ∑ p ∈ spinBonds G A, J p.1 p.2 * lmBond (d := d) p.1 p.2 c c' := by
  unfold lmHeisenberg
  rw [Matrix.sum_apply]
  rfl

theorem lm_sectorHam_isSymm (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (n : ℕ) :
    (lmSectorHam (d := d) G A J n).IsSymm := by
  ext c c'
  rw [transpose_apply]
  unfold lmSectorHam
  rw [lm_heisenberg_apply, lm_heisenberg_apply]
  refine sum_congr rfl fun p hp => ?_
  rw [lm_bond_symm (bond_mem hp).2.ne]

/-- The Marshall sign flips when one unit moves between `u ∈ A` and `v ∉ A`. -/
private lemma sign_flip {A : Finset V} {u v : V} (hu : u ∈ A) (hv : v ∉ A) {c c' : LMCfg d}
    (hag : ∀ z, z ≠ u → z ≠ v → c z = c' z)
    (hmove : (c u : ℕ) + 1 = c' u ∨ (c' u : ℕ) + 1 = c u) :
    lmSign A c * lmSign A c' = -1 := by
  have hsplit (b : LMCfg d) : ∑ x ∈ A, (b x : ℕ) = b u + ∑ x ∈ A.erase u, (b x : ℕ) :=
    (Finset.add_sum_erase A _ hu).symm
  have hrest : ∑ x ∈ A.erase u, (c x : ℕ) = ∑ x ∈ A.erase u, (c' x : ℕ) :=
    sum_congr rfl fun z hz => by
      rw [hag z (ne_of_mem_erase hz) (fun h => hv (h ▸ mem_of_mem_erase hz))]
  unfold lmSign
  rw [hsplit c, hsplit c', hrest, ← pow_add]
  rcases hmove with h | h
  · rw [← h, show (c u : ℕ) + ∑ x ∈ A.erase u, (c' x : ℕ) +
        ((c u : ℕ) + 1 + ∑ x ∈ A.erase u, (c' x : ℕ)) =
        2 * ((c u : ℕ) + ∑ x ∈ A.erase u, (c' x : ℕ)) + 1 by ring, pow_succ, pow_mul]
    norm_num
  · rw [← h, show (c' u : ℕ) + 1 + ∑ x ∈ A.erase u, (c' x : ℕ) +
        ((c' u : ℕ) + ∑ x ∈ A.erase u, (c' x : ℕ)) =
        2 * ((c' u : ℕ) + ∑ x ∈ A.erase u, (c' x : ℕ)) + 1 by ring, pow_succ, pow_mul]
    norm_num

/-- Sign-changed bond entries are nonpositive off the diagonal. -/
private lemma bond_signed_nonpos {A : Finset V} {u v : V} (hu : u ∈ A) (hv : v ∉ A)
    (huv : u ≠ v) {j : ℝ} (hj : 0 ≤ j) {c c' : LMCfg d} (hne : c ≠ c') :
    lmSign A c * (j * lmBond (d := d) u v c c') * lmSign A c' ≤ 0 := by
  rw [lm_bond_apply huv]
  split_ifs with hag
  · have hZ : spinZ (d u) (c u) (c' u) * spinZ (d v) (c v) (c' v) = 0 := by
      by_cases hcu : c u = c' u
      · by_cases hcv : c v = c' v
        · exfalso; apply hne; funext z
          by_cases hzu : z = u
          · subst hzu; exact hcu
          · by_cases hzv : z = v
            · subst hzv; exact hcv
            · exact hag z hzu hzv
        · rw [spinZ_ne _ hcv, mul_zero]
      · rw [spinZ_ne _ hcu, zero_mul]
    have t1 : lmSign A c * lmSign A c' *
        (spinPlus (d u) (c u) (c' u) * spinMinus (d v) (c v) (c' v)) ≤ 0 := by
      by_cases h : (c u : ℕ) + 1 = c' u
      · rw [sign_flip hu hv hag (Or.inl h), neg_one_mul, neg_nonpos]
        exact mul_nonneg (plus_nonneg _ _ _) (plus_nonneg _ _ _)
      · rw [plus_zero _ h, zero_mul, mul_zero]
    have t2 : lmSign A c * lmSign A c' *
        (spinMinus (d u) (c u) (c' u) * spinPlus (d v) (c v) (c' v)) ≤ 0 := by
      by_cases h : (c' u : ℕ) + 1 = c u
      · rw [sign_flip hu hv hag (Or.inr h), neg_one_mul, neg_nonpos]
        exact mul_nonneg (plus_nonneg _ _ _) (plus_nonneg _ _ _)
      · rw [minus_apply, plus_zero _ h, zero_mul, mul_zero]
    rw [hZ]
    have key : lmSign A c * (j * (0 + 1 / 2 *
        (spinPlus (d u) (c u) (c' u) * spinMinus (d v) (c v) (c' v) +
          spinMinus (d u) (c u) (c' u) * spinPlus (d v) (c v) (c' v)))) * lmSign A c' =
        j / 2 * (lmSign A c * lmSign A c' *
          (spinPlus (d u) (c u) (c' u) * spinMinus (d v) (c v) (c' v))) +
        j / 2 * (lmSign A c * lmSign A c' *
          (spinMinus (d u) (c u) (c' u) * spinPlus (d v) (c v) (c' v))) := by ring
    rw [key]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) t1)
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) t2)
  · simp

/-- Sign-changed bond entries are strictly negative for an exchange move across the bond. -/
private lemma bond_signed_neg {A : Finset V} {u v : V} (hu : u ∈ A) (hv : v ∉ A)
    (huv : u ≠ v) {j : ℝ} (hj : 0 < j) {c c' : LMCfg d}
    (hag : ∀ z, z ≠ u → z ≠ v → c z = c' z)
    (hmove : ((c' u : ℕ) + 1 = c u ∧ (c' v : ℕ) = c v + 1) ∨
      ((c u : ℕ) + 1 = c' u ∧ (c v : ℕ) = c' v + 1)) :
    lmSign A c * (j * lmBond (d := d) u v c c') * lmSign A c' < 0 := by
  rw [lm_bond_apply huv, if_pos hag]
  have hcu : c u ≠ c' u := fun h => by
    rcases hmove with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h] at h1 <;> omega
  rw [spinZ_ne _ hcu, zero_mul, zero_add]
  rcases hmove with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hflip := sign_flip hu hv hag (Or.inr h1)
    rw [plus_zero _ (by omega : ¬ (c u : ℕ) + 1 = c' u), zero_mul, zero_add]
    have hp : 0 < spinMinus (d u) (c u) (c' u) * spinPlus (d v) (c v) (c' v) :=
      mul_pos (plus_pos _ h1) (plus_pos _ h2.symm)
    have key : lmSign A c * (j * (1 / 2 * (spinMinus (d u) (c u) (c' u) *
        spinPlus (d v) (c v) (c' v)))) * lmSign A c' = j / 2 * (lmSign A c * lmSign A c') *
          (spinMinus (d u) (c u) (c' u) * spinPlus (d v) (c v) (c' v)) := by ring
    rw [key, hflip]
    nlinarith
  · have hflip := sign_flip hu hv hag (Or.inl h1)
    rw [minus_apply (d u), plus_zero _ (by omega : ¬ (c' u : ℕ) + 1 = c u), zero_mul, add_zero]
    have hp : 0 < spinPlus (d u) (c u) (c' u) * spinMinus (d v) (c v) (c' v) :=
      mul_pos (plus_pos _ h1) (plus_pos _ h2.symm)
    have key : lmSign A c * (j * (1 / 2 * (spinPlus (d u) (c u) (c' u) *
        spinMinus (d v) (c v) (c' v)))) * lmSign A c' = j / 2 * (lmSign A c * lmSign A c') *
          (spinPlus (d u) (c u) (c' u) * spinMinus (d v) (c v) (c' v)) := by ring
    rw [key, hflip]
    nlinarith

private lemma signed_sum (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (c c' : LMCfg d) :
    lmSign A c * lmHeisenberg (d := d) G A J c c' * lmSign A c' =
      ∑ p ∈ spinBonds G A, lmSign A c * (J p.1 p.2 * lmBond (d := d) p.1 p.2 c c') *
        lmSign A c' := by
  rw [lm_heisenberg_apply, Finset.mul_sum, Finset.sum_mul]

/-- **Marshall sign rule for spin S.** Off-diagonal entries of the sign-changed Hamiltonian are
nonpositive. -/
theorem lm_marshall_offdiag (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) {c c' : LMCfg d} (hne : c ≠ c') :
    lmSign A c * lmHeisenberg (d := d) G A J c c' * lmSign A c' ≤ 0 := by
  rw [signed_sum]
  refine sum_nonpos fun p hp => ?_
  obtain ⟨hpA, hadj⟩ := bond_mem hp
  exact bond_signed_nonpos hpA ((hAB _ _ hadj).mp hpA) hadj.ne (hJ _ _ hadj).le hne

/-- Exchange moves give strictly negative sign-changed entries. -/
theorem lm_marshall_step (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) {c c' : LMCfg d} (hst : LMStep G c c') :
    lmSign A c * lmHeisenberg (d := d) G A J c c' * lmSign A c' < 0 := by
  have hne : c ≠ c' := by
    obtain ⟨x, y, _, h1, _, _⟩ := hst
    intro h; rw [h] at h1; omega
  obtain ⟨x, y, hadj, h1, h2, hrest⟩ := hst
  have hag : ∀ z, z ≠ x → z ≠ y → c z = c' z := fun z hx hy => (hrest z hx hy).symm
  -- the bond carrying the move, oriented from `A`
  obtain ⟨p, hp, hneg⟩ : ∃ p ∈ spinBonds G A,
      lmSign A c * (J p.1 p.2 * lmBond (d := d) p.1 p.2 c c') * lmSign A c' < 0 := by
    by_cases hx : x ∈ A
    · exact ⟨(x, y), bond_of hx hadj, bond_signed_neg hx ((hAB _ _ hadj).mp hx) hadj.ne
        (hJ _ _ hadj) hag (Or.inl ⟨h1, h2⟩)⟩
    · have hy : y ∈ A := (hAB y x hadj.symm).mpr hx
      exact ⟨(y, x), bond_of hy hadj.symm, bond_signed_neg hy ((hAB _ _ hadj.symm).mp hy)
        hadj.symm.ne (hJ _ _ hadj.symm) (fun z hzy hzx => hag z hzx hzy)
        (Or.inr ⟨by omega, h1.symm⟩)⟩
  rw [signed_sum, ← Finset.add_sum_erase _ _ hp]
  have hrest' : ∑ q ∈ (spinBonds G A).erase p,
      lmSign A c * (J q.1 q.2 * lmBond (d := d) q.1 q.2 c c') * lmSign A c' ≤ 0 :=
    sum_nonpos fun q hq => by
      obtain ⟨hqA, hadj'⟩ := bond_mem (mem_of_mem_erase hq)
      exact bond_signed_nonpos hqA ((hAB _ _ hadj').mp hqA) hadj'.ne (hJ _ _ hadj').le hne
  linarith

private lemma step_sum {G : SimpleGraph V} {c c' : LMCfg d} (hst : LMStep G c c') :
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

/-- A sector with `n ≤ Σ (d x - 1)` is nonempty. -/
theorem lm_sector_nonempty (hd : ∀ x, 1 ≤ d x) {n : ℕ} (hn : n ≤ ∑ x, (d x - 1)) :
    Nonempty (LMSector d n) := by
  induction n with
  | zero => exact ⟨⟨fun x => ⟨0, hd x⟩, by simp⟩⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    obtain ⟨x, hx⟩ : ∃ x, (c x : ℕ) + 1 < d x := by
      by_contra hcon
      push_neg at hcon
      have : ∑ x, (d x - 1) ≤ ∑ x, (c x : ℕ) :=
        sum_le_sum fun x _ => by have := hcon x; omega
      omega
    let c' : LMCfg d := Function.update c x ⟨c x + 1, hx⟩
    have hpt : ∀ w, (c' w : ℕ) = c w + (if w = x then 1 else 0) := by
      intro w
      by_cases hwx : w = x
      · subst hwx; simp [c']
      · simp [c', Function.update_of_ne hwx, hwx]
    refine ⟨⟨c', ?_⟩⟩
    rw [sum_congr rfl (fun w _ => hpt w), sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), hc]

/-- **Simple, Marshall-positive sector ground states for spin S.** On a connected bipartite
graph with antiferromagnetic exchange and site spins at least one half, every nonempty
magnetization sector has a simple complex ground eigenvalue, with a normalized real ground
vector `u` satisfying `lmSign A c * u c > 0` for every configuration `c`. -/
theorem lm_marshall_spin_s (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hn : n ≤ ∑ x, (d x - 1)) :
    let H := lmSectorHam (d := d) G A J n
    let e := groundEnergy (complexMatrix H)
    (∃ u : LMSector d n → ℝ, u ⬝ᵥ u = 1 ∧ H *ᵥ u = e • u ∧ ∀ c, 0 < lmSign A c.1 * u c) ∧
      Module.finrank ℂ (Module.End.eigenspace (complexMatrix H).mulVecLin (e : ℂ)) = 1 := by
  have : Nonempty (LMSector d n) := lm_sector_nonempty (fun x => by have := hd x; omega) hn
  let Step : LMSector d n → LMSector d n → Prop := fun c c' => LMStep G c.1 c'.1
  have hconn : ∀ c c' : LMSector d n, Relation.ReflTransGen Step c c' := by
    intro c c'
    have lift : ∀ b, Relation.ReflTransGen (LMStep G) c.1 b →
        ∃ hb : ∑ x, (b x : ℕ) = n, Relation.ReflTransGen Step c ⟨b, hb⟩ := by
      intro b h
      induction h with
      | refl => exact ⟨c.2, Relation.ReflTransGen.refl⟩
      | tail _ hst ih =>
        obtain ⟨hb, hr⟩ := ih
        exact ⟨(step_sum hst).trans hb, hr.tail hst⟩
    obtain ⟨_, hr⟩ := lift c'.1 (lm_reach G hG hd c.1 c'.1 (c.2.trans c'.2.symm))
    exact hr
  exact lm_marshall_engine (lm_sectorHam_isSymm G A J n) (fun c => lmSign A c.1)
    (fun c => lm_sign_sq A c.1)
    (fun c c' hne => lm_marshall_offdiag G A hAB J hJ (fun h => hne (Subtype.ext h)))
    Step (fun c c' hst => lm_marshall_step G A hAB J hJ hst) hconn

end model

end Coelestis.CondensedMatter
