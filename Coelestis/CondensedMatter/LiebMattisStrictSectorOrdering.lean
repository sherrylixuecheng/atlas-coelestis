import Mathlib
import Coelestis.CondensedMatter.LiebMattisMarshallGroundSpin
import Coelestis.CondensedMatter.LiebMattisSectorLadder

/-!
# CD-22 · Strict energy ordering at a highest-weight sector ground state

A positive-magnetization energy eigenvector descends to the next sector
at the same energy. The adjoint raising map does not kill the descended
vector. If the next sector has a simple ground state killed by raising,
the descended vector therefore lies strictly above that ground energy.
This gives the adjacent-sector comparison used above the Lieb–Mattis
ground spin once the highest-weight reference and sector simplicity
have been identified.

## CD-22 · Descent of an energy eigenstate in positive magnetization

For an adjoint pair of spin-ladder operators with the spin commutator,
a nonzero eigenstate of positive magnetization cannot vanish under
lowering. When the Hamiltonian commutes with lowering, the resulting
state has the same energy and one unit less magnetization.
The operators and their commutation relations are explicit hypotheses.
The bipartite reference multiplet and the ordering of its sector
energies require further construction.
-/

set_option autoImplicit false
open scoped InnerProductSpace

namespace Coelestis.CondensedMatter

theorem lieb_mattis_ladder_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H Z R L : E →ₗ[ℝ] E) (v : E) (hv : v ≠ 0) (e m : ℝ) (hm : 0 < m)
    (hH : H v = e • v) (hZ : Z v = m • v)
    (hAdj : ∀ x y, ⟪R x, y⟫_ℝ = ⟪x, L y⟫_ℝ)
    (hRL : ∀ x, R (L x) - L (R x) = (2 : ℝ) • Z x)
    (hZL : ∀ x, Z (L x) - L (Z x) = -L x)
    (hHL : ∀ x, H (L x) = L (H x)) :
    L v ≠ 0 ∧ H (L v) = e • L v ∧ Z (L v) = (m - 1) • L v := by
  have h := congrArg (fun x => ⟪x, v⟫_ℝ) (hRL v)
  have h₁ : ⟪R (L v), v⟫_ℝ = ‖L v‖ ^ 2 := by
    rw [hAdj, real_inner_self_eq_norm_sq]
  have h₂ : ⟪L (R v), v⟫_ℝ = ‖R v‖ ^ 2 := by
    rw [real_inner_comm, ← hAdj, real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, h₁, h₂, hZ, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h
  have hp : 0 < 2 * (m * ‖v‖ ^ 2) :=
    mul_pos (by norm_num) (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    simp only [hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    linarith [sq_nonneg ‖R v‖]
  · rw [hHL, hH, map_smul]
  · have h := hZL v
    rw [hZ, map_smul] at h
    rw [sub_smul, one_smul]
    exact (sub_eq_iff_eq_add.mp h).trans (by abel)

/-- When the lower sector ground ray is annihilated by raising, a
nonzero descended vector has strictly higher energy. -/
theorem lieb_mattis_strict_descent_energy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H Z R L : E →ₗ[ℝ] E) (v w : E) (e e₀ m : ℝ)
    (hAdj : ∀ x y, ⟪R x, y⟫_ℝ = ⟪x, L y⟫_ℝ)
    (hL : L v ≠ 0) (hH : H (L v) = e • L v) (hZ : Z (L v) = m • L v)
    (hw : R w = 0)
    (hmin : ∀ (u : E) (a : ℝ), u ≠ 0 → Z u = m • u → H u = a • u → e₀ ≤ a)
    (hsimple : ∀ u : E, Z u = m • u → H u = e₀ • u → ∃ c : ℝ, u = c • w) :
    e₀ < e := by
  apply lt_of_le_of_ne (hmin _ _ hL hZ hH)
  intro he
  have hEig : H (L v) = e₀ • L v := by simpa only [he] using hH
  obtain ⟨c, hc⟩ := hsimple _ hZ hEig
  have hzero : R (L v) = 0 := by rw [hc, map_smul, hw, smul_zero]
  have h := hAdj (L v) v
  rw [hzero, inner_zero_left, real_inner_self_eq_norm_sq] at h
  exact (sq_pos_of_pos (norm_pos_iff.mpr hL)).ne' h.symm

/-- Strict adjacent-sector ordering whenever the lower sector has a
simple highest-weight ground state. -/
theorem lieb_mattis_strict_adjacent_energy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H Z R L : E →ₗ[ℝ] E) (v w : E) (e e₀ m : ℝ)
    (hv : v ≠ 0) (hm : 0 < m)
    (hH : H v = e • v) (hZ : Z v = m • v)
    (hAdj : ∀ x y, ⟪R x, y⟫_ℝ = ⟪x, L y⟫_ℝ)
    (hRL : ∀ x, R (L x) - L (R x) = (2 : ℝ) • Z x)
    (hZL : ∀ x, Z (L x) - L (Z x) = -L x)
    (hHL : ∀ x, H (L x) = L (H x))
    (hw : R w = 0)
    (hmin : ∀ (u : E) (a : ℝ), u ≠ 0 → Z u = (m - 1) • u →
      H u = a • u → e₀ ≤ a)
    (hsimple : ∀ u : E, Z u = (m - 1) • u → H u = e₀ • u → ∃ c : ℝ, u = c • w) :
    e₀ < e := by
  obtain ⟨hnz, hHe, hZe⟩ := lieb_mattis_ladder_descent H Z R L v hv e m hm hH hZ
    hAdj hRL hZL hHL
  exact lieb_mattis_strict_descent_energy H Z R L v w e e₀ (m - 1)
    hAdj hnz hHe hZe hw hmin hsimple

end Coelestis.CondensedMatter

/-!
## CD-22 · Lieb–Mattis ground spin of the bipartite spin-half Heisenberg antiferromagnet

Theory: for a connected bipartite antiferromagnetic Heisenberg model on a finite lattice
with sublattices `A` and `B = Aᶜ`, the ground state carries total spin `|S_A - S_B|`
(Lieb and Mattis, 1962).

Setting and assumptions (each an explicit hypothesis below):
* spin one-half on every site, in the Ising basis `SpinSector V r` of configurations with
  `r` down spins, and the imported Hamiltonian `heisenberg G A J r`
  (`Σ_{x ∈ A, x ~ y} J x y (S_x · S_y)` on the sector);
* `G` a finite connected simple graph (`hG`), bipartite with respect to `A` (`hAB`);
* antiferromagnetic exchange, `0 < J x y` on every edge (`hJ`).

Total spin is measured by the Casimir in ladder form
`liebMattisCasimir V r = S⁻S⁺ + S^z (S^z + 1)`, where `S⁺` is the total raising matrix
`liebMattisRaise` of CD-87 (matrix element one for flipping one down spin up),
`S⁻ = (S⁺)ᵀ` and `S^z = N/2 - r` on the sector (`liebMattisSz`). On sector `0`
the raising term vanishes.

Version proved: spin one-half sites, in the magnetization sector `r = min(|A|, |B|)`,
that is `S^z = |S_A - S_B|` with `S_A = |A|/2`, `S_B = |B|/2`. In that sector
1. the ground energy is nondegenerate (complex ground eigenspace of dimension one);
2. the normalized ground vector has strict Marshall signs;
3. it is an eigenvector of the Casimir with eigenvalue `S(S+1)`, `S = |S_A - S_B|`.

Proof sketch: pair every site of the smaller sublattice with a distinct site of the larger
one. The product of singlets on the pairs with all surplus spins up has Marshall-signed
coordinates that are nonnegative and not all zero, and it is killed by `S⁺`, because the
two terms raising either end of an empty pair cancel. Hence it is a Casimir eigenvector
with eigenvalue `S(S+1)`. The Casimir commutes with the Hamiltonian since `S⁺`
intertwines adjacent sectors (CD-87). The upstream Marshall theorem gives a simple,
strictly Marshall-positive sector ground state; its positive overlap with the reference
transfers the Casimir eigenvalue (`lieb_mattis_marshall_ground_spin`).

Not covered: that the ground energy of this sector is the ground energy of the full
Hamiltonian on all sectors (so that the global ground multiplet has spin `|S_A - S_B|`),
the ordering `E(S)` of the lowest levels of each spin (CD-68 is conditional), spins
higher than one half, and the identification of the ladder-form Casimir with the
exchange sum `(Σ_x S_x)²`, which is the standard su(2) identity and is used here as the
definition.

Catalogue ids: CD-68.3–CD-68.6 (toward CD-22). Written by Claude Opus 5.5 medium, building on the drafts
`LiebMattisMarshallGroundSpin`, `LiebMattisReferenceOverlap` and `LiebMattisSectorLadder`
by GPT-6.2 Sol medium, and on the Marshall theorem of lean_dft (M. A. L. Marques).
-/

set_option autoImplicit false
open Matrix QM.ManyBody QM.ManyBody.Marshall QM.Finite
open scoped Pointwise

namespace Coelestis.CondensedMatter

/-- Total magnetization `S^z = N/2 - r` of the sector with `r` down spins among `N` sites. -/
noncomputable def liebMattisSz (V : Type*) [Fintype V] (r : ℕ) : ℝ :=
  (Fintype.card V : ℝ) / 2 - r

/-- The total-spin Casimir on the sector with `r` down spins, in ladder form
`S⁻S⁺ + S^z (S^z + 1)`. The raising term is absent on the fully polarized sector. -/
noncomputable def liebMattisCasimir (V : Type*) [Fintype V] [DecidableEq V] :
    (r : ℕ) → Matrix (SpinSector V r) (SpinSector V r) ℝ
  | 0 => (liebMattisSz V 0 * (liebMattisSz V 0 + 1)) • 1
  | k + 1 => (liebMattisRaise (V := V) k)ᵀ * liebMattisRaise (V := V) k +
      (liebMattisSz V (k + 1) * (liebMattisSz V (k + 1) + 1)) • 1

/-- Support of the paired reference: every down spin lies on a pair `(i, π i)` with
`i ∈ M`, and each pair carries exactly one down spin. -/
def liebMattisPairedSupport {V : Type*} [DecidableEq V] {r : ℕ} (M : Finset V)
    (π : V → V) (t : SpinSector V r) : Prop :=
  (∀ x ∈ t.val, x ∈ M ∨ x ∈ M.image π) ∧ ∀ i ∈ M, (i ∈ t.val ↔ π i ∉ t.val)

/-- The product of singlets on the pairs `(i, π i)`, `i ∈ M`, with all other spins up,
in the Ising basis. Its coordinates carry the Marshall sign of `A`. -/
noncomputable def liebMattisSectorReference {V : Type*} [DecidableEq V] (A M : Finset V)
    (π : V → V) (r : ℕ) (t : SpinSector V r) : ℝ := by
  classical
  exact if liebMattisPairedSupport M π t then marshallSign A t else 0

private lemma mem_swap_smul {V : Type*} [DecidableEq V] {r : ℕ} (x y i : V)
    (s : SpinSector V r) :
    i ∈ (Equiv.swap x y • s : SpinSector V r).val ↔ Equiv.swap x y i ∈ s.val := by
  simpa only [Set.powersetCard.coe_smul, Equiv.swap_inv, Equiv.Perm.smul_def] using
    (Finset.mem_inv_smul_finset_iff (a := Equiv.swap x y) (b := i) (s := s.val))

/-- Exchanging the two ends of one pair reverses the sign of the reference. -/
private lemma reference_swap {V : Type*} [Fintype V] [DecidableEq V] (A M : Finset V) (π : V → V)
    {r : ℕ} (hπM : ∀ i ∈ M, π i ∉ M) (hinj : Set.InjOn π M)
    (hMA : ∀ i ∈ M, (i ∈ A ↔ π i ∉ A)) {i0 : V} (hi0 : i0 ∈ M) (t : SpinSector V r) :
    liebMattisSectorReference A M π r (Equiv.swap i0 (π i0) • t) =
      -liebMattisSectorReference A M π r t := by
  have hsupp : ∀ s : SpinSector V r, liebMattisPairedSupport M π s →
      liebMattisPairedSupport M π (Equiv.swap i0 (π i0) • s) := by
    intro s hs
    unfold liebMattisPairedSupport at hs ⊢
    obtain ⟨h1, h2⟩ := hs
    refine ⟨fun x hx => ?_, fun i hi => ?_⟩
    · rw [mem_swap_smul] at hx
      by_cases hx1 : x = i0
      · exact Or.inl (by rw [hx1]; exact hi0)
      by_cases hx2 : x = π i0
      · exact Or.inr (Finset.mem_image.mpr ⟨i0, hi0, hx2.symm⟩)
      rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2] at hx
      exact h1 x hx
    · rw [mem_swap_smul, mem_swap_smul]
      by_cases hii : i = i0
      · rw [hii, Equiv.swap_apply_left, Equiv.swap_apply_right]
        have h := h2 i0 hi0
        tauto
      · have hne1 : i ≠ π i0 := fun h => hπM i0 hi0 (by rw [← h]; exact hi)
        have hne2 : π i ≠ i0 := fun h => hπM i hi (by rw [h]; exact hi0)
        have hne3 : π i ≠ π i0 := fun h =>
          hii (hinj (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hi0) h)
        rw [Equiv.swap_apply_of_ne_of_ne hii hne1, Equiv.swap_apply_of_ne_of_ne hne2 hne3]
        exact h2 i hi
  have hsupp' : liebMattisPairedSupport M π (Equiv.swap i0 (π i0) • t) ↔
      liebMattisPairedSupport M π t := by
    refine ⟨fun h => ?_, hsupp t⟩
    have h' := hsupp _ h
    rwa [smul_smul, Equiv.swap_mul_self, one_smul] at h'
  unfold liebMattisSectorReference
  by_cases ht : liebMattisPairedSupport M π t
  · have hpair : i0 ∈ t.val ↔ π i0 ∉ t.val := by
      unfold liebMattisPairedSupport at ht
      exact ht.2 i0 hi0
    have hne : Equiv.swap i0 (π i0) • t ≠ t := by
      intro he
      have h1 : i0 ∈ (Equiv.swap i0 (π i0) • t).val ↔ i0 ∈ t.val := by rw [he]
      rw [mem_swap_smul, Equiv.swap_apply_left] at h1
      tauto
    have hflip : marshallSign A (Equiv.swap i0 (π i0) • t) = -marshallSign A t := by
      by_cases hA : i0 ∈ A
      · exact marshallSign_swap A hA ((hMA i0 hi0).mp hA) t hne
      · have hB : π i0 ∈ A := by
          by_contra h
          exact hA ((hMA i0 hi0).mpr h)
        have hne' : Equiv.swap (π i0) i0 • t ≠ t := by rwa [Equiv.swap_comm]
        have h := marshallSign_swap A hB hA t hne'
        rwa [Equiv.swap_comm] at h
    rw [if_pos (hsupp'.mpr ht), if_pos ht, hflip]
  · rw [if_neg (mt hsupp'.mp ht), if_neg ht, neg_zero]

/-- The paired reference is a highest-weight vector: total raising annihilates it. -/
theorem lieb_mattis_reference_highest_weight {V : Type*} [Fintype V] [DecidableEq V]
    (A M : Finset V) (π : V → V) (k : ℕ) (hcard : M.card = k + 1)
    (hπM : ∀ i ∈ M, π i ∉ M) (hinj : Set.InjOn π M)
    (hMA : ∀ i ∈ M, (i ∈ A ↔ π i ∉ A)) :
    liebMattisRaise k *ᵥ liebMattisSectorReference A M π (k + 1) = 0 := by
  funext u
  obtain ⟨i0, hi0, hu1, hu2⟩ : ∃ i0 ∈ M, i0 ∉ u.val ∧ π i0 ∉ u.val := by
    by_contra hcon
    push_neg at hcon
    have hle : M.card ≤ u.val.card := by
      refine Finset.card_le_card_of_injOn (fun i => if i ∈ u.val then i else π i) ?_ ?_
      · intro i hi
        have hi' : i ∈ M := Finset.mem_coe.mp hi
        show (if i ∈ u.val then i else π i) ∈ u.val
        by_cases h : i ∈ u.val
        · rw [if_pos h]; exact h
        · rw [if_neg h]; exact hcon i hi' h
      · intro i hi j hj hij
        have hi' : i ∈ M := Finset.mem_coe.mp hi
        have hj' : j ∈ M := Finset.mem_coe.mp hj
        by_cases h1 : i ∈ u.val <;> by_cases h2 : j ∈ u.val
        · simpa only [if_pos h1, if_pos h2] using hij
        · simp only [if_pos h1, if_neg h2] at hij
          exact absurd (show π j ∈ M by rw [← hij]; exact hi') (hπM j hj')
        · simp only [if_neg h1, if_pos h2] at hij
          exact absurd (show π i ∈ M by rw [hij]; exact hj') (hπM i hi')
        · simp only [if_neg h1, if_neg h2] at hij
          exact hinj (Finset.mem_coe.mpr hi') (Finset.mem_coe.mpr hj') hij
    have hu : u.val.card = k := u.2
    omega
  let g : SpinSector V (k + 1) → ℝ := fun t =>
    liebMattisRaise k u t * liebMattisSectorReference A M π (k + 1) t
  have hg : ∀ t, g (Equiv.swap i0 (π i0) • t) = -g t := by
    intro t
    have hx1 : ∀ x ∈ u.val, x ≠ i0 := fun x hx he => hu1 (by rw [← he]; exact hx)
    have hx2 : ∀ x ∈ u.val, x ≠ π i0 := fun x hx he => hu2 (by rw [← he]; exact hx)
    have hsub : u.val ⊆ (Equiv.swap i0 (π i0) • t).val ↔ u.val ⊆ t.val := by
      constructor
      · intro h x hx
        have hx' := h hx
        rw [mem_swap_smul, Equiv.swap_apply_of_ne_of_ne (hx1 x hx) (hx2 x hx)] at hx'
        exact hx'
      · intro h x hx
        rw [mem_swap_smul, Equiv.swap_apply_of_ne_of_ne (hx1 x hx) (hx2 x hx)]
        exact h hx
    simp only [g, liebMattisRaise, hsub, reference_swap A M π hπM hinj hMA hi0, mul_neg]
  have hsum := Equiv.sum_comp
    (MulAction.toPerm (Equiv.swap i0 (π i0)) : Equiv.Perm (SpinSector V (k + 1))) g
  simp only [MulAction.toPerm_apply, hg, Finset.sum_neg_distrib] at hsum
  change ∑ t, g t = 0
  linarith

private lemma casimir_transpose {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) :
    (liebMattisCasimir V r)ᵀ = liebMattisCasimir V r := by
  cases r with
  | zero => simp [liebMattisCasimir]
  | succ k => simp [liebMattisCasimir, Matrix.transpose_mul]

private lemma commute_of_intertwine {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Hm : Matrix m m ℝ) (Hn : Matrix n n ℝ) (R : Matrix m n ℝ)
    (hint : Hm * R = R * Hn) (hm : Hmᵀ = Hm) (hn : Hnᵀ = Hn) :
    Commute Hn (Rᵀ * R) := by
  have htr : Rᵀ * Hm = Hn * Rᵀ := by
    have h := congrArg Matrix.transpose hint
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, hm, hn] at h
  change Hn * (Rᵀ * R) = Rᵀ * R * Hn
  calc Hn * (Rᵀ * R) = Hn * Rᵀ * R := (Matrix.mul_assoc _ _ _).symm
    _ = Rᵀ * Hm * R := by rw [htr]
    _ = Rᵀ * (Hm * R) := Matrix.mul_assoc _ _ _
    _ = Rᵀ * (R * Hn) := by rw [hint]
    _ = Rᵀ * R * Hn := (Matrix.mul_assoc _ _ _).symm

/-- The total-spin Casimir commutes with the Heisenberg Hamiltonian in every sector. -/
theorem lieb_mattis_casimir_commute {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (r : ℕ) :
    Commute (heisenberg G A J r) (liebMattisCasimir V r) := by
  cases r with
  | zero =>
    simp only [liebMattisCasimir]
    exact (Commute.one_right _).smul_right _
  | succ k =>
    simp only [liebMattisCasimir]
    exact (commute_of_intertwine (heisenberg G A J k) (heisenberg G A J (k + 1))
      (liebMattisRaise k) (lieb_mattis_raise_intertwines_heisenberg G A J k)
      (heisenberg_isSymm (r := k) G A J).eq
      (heisenberg_isSymm (r := k + 1) G A J).eq).add_right
      ((Commute.one_right _).smul_right _)

private lemma reference_casimir {V : Type*} [Fintype V] [DecidableEq V]
    (A M : Finset V) (π : V → V) (r : ℕ) (hcard : M.card = r)
    (hπM : ∀ i ∈ M, π i ∉ M) (hinj : Set.InjOn π M)
    (hMA : ∀ i ∈ M, (i ∈ A ↔ π i ∉ A)) :
    liebMattisCasimir V r *ᵥ liebMattisSectorReference A M π r =
      (liebMattisSz V r * (liebMattisSz V r + 1)) • liebMattisSectorReference A M π r := by
  cases r with
  | zero =>
    simp only [liebMattisCasimir]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  | succ k =>
    simp only [liebMattisCasimir]
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      lieb_mattis_reference_highest_weight A M π k hcard hπM hinj hMA, Matrix.mulVec_zero,
      zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma exists_pairing {V : Type*} [Fintype V] [DecidableEq V] (M : Finset V)
    (h : M.card ≤ Mᶜ.card) :
    ∃ π : V → V, (∀ i ∈ M, π i ∉ M) ∧ Set.InjOn π M := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := {x // x ∈ M}) (β := {x // x ∈ Mᶜ}) (by simpa only [Fintype.card_coe] using h)
  refine ⟨fun x => if hx : x ∈ M then (e ⟨x, hx⟩ : V) else x, fun i hi => ?_,
    fun i hi j hj hij => ?_⟩
  · simp only [dif_pos hi]
    exact Finset.mem_compl.mp (e ⟨i, hi⟩).2
  · have hi' : i ∈ M := Finset.mem_coe.mp hi
    have hj' : j ∈ M := Finset.mem_coe.mp hj
    simp only [dif_pos hi', dif_pos hj'] at hij
    exact congrArg Subtype.val (e.injective (Subtype.ext hij))

/-- Lieb–Mattis in a sector, for a given pairing of a sublattice-adapted set `M` of size
`r` into its complement: the sector ground state is Marshall-positive and has Casimir
eigenvalue `S(S+1)` with `S = S^z = N/2 - r`. -/
theorem lieb_mattis_sector_ground_spin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y)
    (M : Finset V) (π : V → V) (r : ℕ) (hcard : M.card = r)
    (hπM : ∀ i ∈ M, π i ∉ M) (hinj : Set.InjOn π M)
    (hMA : ∀ i ∈ M, (i ∈ A ↔ π i ∉ A)) :
    let H := heisenberg G A J r
    let E := groundEnergy (complexMatrix H)
    ∃ v : SpinSector V r → ℝ, v ⬝ᵥ v = 1 ∧ H *ᵥ v = E • v ∧
      (∀ j, 0 < marshallSign A j * v j) ∧
      liebMattisCasimir V r *ᵥ v = (liebMattisSz V r * (liebMattisSz V r + 1)) • v := by
  have hr : r ≤ Fintype.card V := by rw [← hcard]; exact Finset.card_le_univ M
  have hQw := reference_casimir A M π r hcard hπM hinj hMA
  have hwnn : ∀ j, 0 ≤ marshallSign A j * liebMattisSectorReference A M π r j := by
    intro j
    unfold liebMattisSectorReference
    split_ifs
    · rw [← pow_two, marshallSign_sq]
      norm_num
    · rw [mul_zero]
  have hwpos : ∃ j, 0 < marshallSign A j * liebMattisSectorReference A M π r j := by
    refine ⟨⟨M, hcard⟩, ?_⟩
    have hs : liebMattisPairedSupport M π (⟨M, hcard⟩ : SpinSector V r) := by
      unfold liebMattisPairedSupport
      exact ⟨fun x hx => Or.inl hx, fun i hi => ⟨fun _ => hπM i hi, fun _ => hi⟩⟩
    unfold liebMattisSectorReference
    rw [if_pos hs, ← pow_two, marshallSign_sq]
    norm_num
  exact lieb_mattis_marshall_ground_spin G hG A hAB J hJ r hr (liebMattisCasimir V r)
    (liebMattisSectorReference A M π r) (liebMattisSz V r) (casimir_transpose r)
    (lieb_mattis_casimir_commute G A J r) LinearMap.id
    (Matrix.toLin' (liebMattisCasimir V r -
      (liebMattisSz V r * (liebMattisSz V r + 1)) •
        (1 : Matrix (SpinSector V r) (SpinSector V r) ℝ)))
    (fun f => by
      rw [LinearMap.id_apply, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_add_cancel])
    (by
      rw [Matrix.toLin'_apply, Matrix.sub_mulVec, hQw, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_self])
    hwnn hwpos

/-- **Lieb–Mattis theorem (CD-22), spin one-half, ground-spin sector.** For a finite
connected bipartite spin-half Heisenberg antiferromagnet, in the sector with
`S^z = |S_A - S_B|` (that is `min(|A|, |B|)` down spins) the ground energy is
nondegenerate, its normalized ground vector has strict Marshall signs, and that vector has
total spin `S = |S_A - S_B| = ||A| - |B|| / 2`. -/
theorem lieb_mattis_ground_spin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) :
    let r := min A.card Aᶜ.card
    let H := heisenberg G A J r
    let E := groundEnergy (complexMatrix H)
    let S : ℝ := |(A.card : ℝ) - (Aᶜ.card : ℝ)| / 2
    Module.finrank ℂ (Module.End.eigenspace (complexMatrix H).mulVecLin (E : ℂ)) = 1 ∧
    ∃ v : SpinSector V r → ℝ, v ⬝ᵥ v = 1 ∧ H *ᵥ v = E • v ∧
      (∀ j, 0 < marshallSign A j * v j) ∧
      liebMattisCasimir V r *ᵥ v = (S * (S + 1)) • v := by
  intro r H E S
  have hr : r ≤ Fintype.card V := (min_le_left _ _).trans (Finset.card_le_univ A)
  obtain ⟨-, hrank⟩ := marshall_spin_half G hG A hAB J hJ r hr
  refine ⟨hrank, ?_⟩
  obtain ⟨M, hMcard, hMle, hMA0⟩ :
      ∃ M : Finset V, M.card = r ∧ M.card ≤ Mᶜ.card ∧ (M = A ∨ M = Aᶜ) := by
    by_cases h : A.card ≤ Aᶜ.card
    · exact ⟨A, (min_eq_left h).symm, h, Or.inl rfl⟩
    · have hle : Aᶜ.card ≤ A.card := (not_le.mp h).le
      exact ⟨Aᶜ, (min_eq_right hle).symm, by rw [compl_compl]; exact hle, Or.inr rfl⟩
  obtain ⟨π, hπM, hinj⟩ := exists_pairing M hMle
  have hMA : ∀ i ∈ M, (i ∈ A ↔ π i ∉ A) := by
    intro i hi
    rcases hMA0 with hM | hM
    · have hiA : i ∈ A := by rw [← hM]; exact hi
      have hpA : π i ∉ A := fun h => hπM i hi (by rw [hM]; exact h)
      exact ⟨fun _ => hpA, fun _ => hiA⟩
    · have hiA : i ∉ A := by
        have hi' : i ∈ Aᶜ := by rw [← hM]; exact hi
        exact Finset.mem_compl.mp hi'
      have hpA : π i ∈ A := by
        have h := hπM i hi
        rw [hM, Finset.mem_compl, not_not] at h
        exact h
      exact ⟨fun h => absurd h hiA, fun h => absurd hpA h⟩
  have hS : liebMattisSz V r = S := by
    have hsum : (A.card : ℝ) + (Aᶜ.card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast Finset.card_add_card_compl A
    show (Fintype.card V : ℝ) / 2 - (r : ℝ) = |(A.card : ℝ) - (Aᶜ.card : ℝ)| / 2
    rw [← hsum]
    by_cases h : A.card ≤ Aᶜ.card
    · have hr' : r = A.card := min_eq_left h
      have h' : (A.card : ℝ) ≤ (Aᶜ.card : ℝ) := by exact_mod_cast h
      rw [hr', abs_of_nonpos (show (A.card : ℝ) - (Aᶜ.card : ℝ) ≤ 0 by linarith)]
      ring
    · have hle : Aᶜ.card ≤ A.card := (not_le.mp h).le
      have hr' : r = Aᶜ.card := min_eq_right hle
      have h' : (Aᶜ.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hle
      rw [hr', abs_of_nonneg (show 0 ≤ (A.card : ℝ) - (Aᶜ.card : ℝ) by linarith)]
      ring
  obtain ⟨v, hv1, hv2, hv3, hv4⟩ :=
    lieb_mattis_sector_ground_spin G hG A hAB J hJ M π r hMcard hπM hinj hMA
  exact ⟨v, hv1, hv2, hv3, by rw [← hS]; exact hv4⟩

end Coelestis.CondensedMatter
