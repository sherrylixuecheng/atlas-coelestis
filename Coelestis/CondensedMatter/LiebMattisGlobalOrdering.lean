import Coelestis.CondensedMatter.LiebMattisStrictSectorOrdering
import Coelestis.CondensedMatter.LiebMattisPhysicalCommutator

/-!
# CD-22 · Lieb–Mattis global ground sector and spin-level ordering (spin one-half)

Theory: for a connected bipartite antiferromagnetic Heisenberg model on a finite graph with
sublattices `A` and `B = Aᶜ`, the absolute ground state has total spin `|S_A - S_B|`, and the
lowest energy `E(S)` of total spin `S` increases strictly for `S ≥ |S_A - S_B|`
(Lieb and Mattis, 1962).

Setting and assumptions (explicit hypotheses):
* spin one-half on every site; the Hamiltonian is the imported sector matrix
  `heisenberg G A J r` on the Ising configurations `SpinSector V r` with `r` down spins;
* `G` a finite connected simple graph (`hG`), bipartite with respect to `A` (`hAB`);
* antiferromagnetic exchange `0 < J x y` on every edge (`hJ`).

Total spin is measured by the ladder-form Casimir `liebMattisCasimir V r = S⁻S⁺ + S^z(S^z + 1)`
of CD-68, with `S^z = liebMattisSz V r = N/2 - r`, and `S⁺ = liebMattisRaise` (CD-87).
Write `E_r` for the ground energy of sector `r` and `r* = min(|A|, |B|)`, so that sector `r*`
is `S^z = |S_A - S_B|`.

Results proved here:
1. `lieb_mattis_global_ground`: every energy eigenvalue in every sector `r ≤ N` is at least
   `E_{r*}`, and strictly above it in the sectors `r < r*` (`S^z > |S_A - S_B|`). Together
   with CD-68.3 (`lieb_mattis_ground_spin`, nondegenerate sector ground state of total spin
   `|S_A - S_B|`) the absolute ground level is that of the spin `|S_A - S_B|` multiplet.
2. `lieb_mattis_sector_energy_order`: `E_{r+1} < E_r` for `r < r*`, and `E_r ≤ E_{r+1}` for
   `r* ≤ r < N`.
3. `lieb_mattis_spin_level`: for `r ≤ r*` and `S = N/2 - r`, the sector ground vector is
   Marshall-positive with Casimir eigenvalue `S(S+1)`, and every eigenvector of Casimir
   eigenvalue `S(S+1)` in a sector with `-S ≤ S^z ≤ S` has energy at least `E_r`. So
   `E(S) = E_r` is the lowest energy of total spin `S`, and by 2 it increases strictly
   with `S` for `S ≥ |S_A - S_B|`.

Proof sketch. Marshall–Perron–Frobenius (imported `marshall_spin_half`) gives each sector a
simple, strictly Marshall-positive ground vector. Raising (or lowering) such a vector cannot
vanish once the sector is beyond (or below) a sublattice size: its overlap with the image of a
sign-definite configuration indicator is a sum of positive terms. Raising and lowering
intertwine the sector Hamiltonians, so they carry ground vectors to eigenvectors of the same
energy, giving the monotonicity. Strictness below `r*` uses that the ground vector of sector
`r + 1 ≤ r*` is highest weight (CD-68.4), so a lowered ground vector of sector `r` cannot be
proportional to it. For the spin levels, the ladder commutator (CD-91.1) shows that raising a
Casimir eigenvector keeps the Casimir eigenvalue, and that it does not vanish below the top
of the multiplet.

Version: a finite connected exchange graph, bipartite with respect to `A`, with
antiferromagnetic bonds `J > 0` on every edge. The 1962 theorem also allows ferromagnetic
couplings inside a sublattice (with `J ≥ 0` between the sublattices); those intra-sublattice
ferromagnetic bonds are not covered here.

Not covered: intra-sublattice ferromagnetic bonds (above), strict exclusion of the ground level
from the sectors `S^z < -|S_A - S_B|` (the spin-flip mirror of the strict part of 1), spins
higher than one half, and the identification of the ladder-form Casimir with `(Σ_x S_x)²`.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium, on the drafts of CD-68, CD-87 and CD-91
(GPT-6.2 Sol medium; CD-68.3–CD-68.6 by Claude Opus 5.5 medium) and the Marshall theorem of
lean_dft (M. A. L. Marques).
-/

set_option autoImplicit false
open Matrix QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Variational bound: the sector ground energy lies below every real eigenvalue. -/
lemma liebMattis_ground_le_of_eigen (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) {r : ℕ}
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

/-- A matrix does not kill a strictly sign-definite vector when it has a test vector whose
pairing terms are all nonnegative and one positive. -/
private lemma mulVec_ne_zero_of_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι κ ℝ) (ε v : κ → ℝ) (u : ι → ℝ) (hε : ∀ t, ε t ^ 2 = 1)
    (hv : ∀ t, 0 < ε t * v t) (hnn : ∀ s t, 0 ≤ u s * P s t * ε t)
    (hex : ∃ s t, 0 < u s * P s t * ε t) : P *ᵥ v ≠ 0 := by
  intro hz
  have h0 : u ⬝ᵥ (P *ᵥ v) = 0 := by rw [hz, dotProduct_zero]
  have hterm : ∀ s t, u s * (P s t * v t) = (u s * P s t * ε t) * (ε t * v t) := by
    intro s t
    linear_combination (-(u s * P s t * v t)) * hε t
  have hsum : u ⬝ᵥ (P *ᵥ v) = ∑ s, ∑ t, (u s * P s t * ε t) * (ε t * v t) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, hterm]
  obtain ⟨s0, t0, hpos⟩ := hex
  have hpos' : 0 < ∑ s, ∑ t, (u s * P s t * ε t) * (ε t * v t) := by
    apply Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg (hnn s t) (hv t).le)
    refine ⟨s0, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun t _ => mul_nonneg (hnn s0 t) (hv t).le)
      ⟨t0, Finset.mem_univ _, mul_pos hpos (hv t0)⟩
  rw [← hsum, h0] at hpos'
  exact lt_irrefl _ hpos'

/-- On configurations containing a whole sublattice, the Marshall sign depends only on the
number of down spins. -/
private lemma sign_eq_of_superset (A M : Finset V) (hM : M = A ∨ M = Aᶜ) {r : ℕ}
    (s t : SpinSector V r) (hs : M ⊆ s.val) (ht : M ⊆ t.val) :
    marshallSign A s = marshallSign A t := by
  unfold marshallSign
  congr 1
  rcases hM with hM | hM <;> subst hM
  · rw [Finset.inter_eq_right.mpr hs, Finset.inter_eq_right.mpr ht]
  · have key : ∀ u : SpinSector V r, Aᶜ ⊆ u.val → (u.val ∩ A).card + Aᶜ.card = r := by
      intro u hu
      have hsd : u.val \ A = Aᶜ := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_compl]
        exact ⟨fun h => h.2, fun h => ⟨hu (Finset.mem_compl.mpr h), h⟩⟩
      have h := Finset.card_sdiff_add_card_inter u.val A
      rw [hsd, u.2] at h
      omega
    have h1 := key s hs
    have h2 := key t ht
    omega

/-- Raising a strictly Marshall-positive vector of sector `r + 1` does not vanish when
`r` is at least the size of one sublattice. -/
private lemma raise_ne_zero (A M : Finset V) (hM : M = A ∨ M = Aᶜ) {r : ℕ}
    (hMr : M.card ≤ r) (hrN : r + 1 ≤ Fintype.card V)
    (v : SpinSector V (r + 1) → ℝ) (hv : ∀ t, 0 < marshallSign A t * v t) :
    liebMattisRaise r *ᵥ v ≠ 0 := by
  obtain ⟨t0, hMt0, -, ht0⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ M)
    (by omega : M.card ≤ r + 1) (by simpa using hrN)
  obtain ⟨s0, hMs0, hs0t0, hs0⟩ := Finset.exists_subsuperset_card_eq hMt0
    (by omega : M.card ≤ r) (by omega : r ≤ t0.card)
  let T0 : SpinSector V (r + 1) := ⟨t0, ht0⟩
  let κ : ℝ := marshallSign A T0
  let u : SpinSector V r → ℝ := fun s => if M ⊆ s.val then κ else 0
  have hκ : κ ^ 2 = 1 := marshallSign_sq A T0
  have hval : ∀ s t, u s * liebMattisRaise r s t * marshallSign A t =
      if M ⊆ s.val ∧ s.val ⊆ t.val then 1 else 0 := by
    intro s t
    simp only [u, liebMattisRaise]
    by_cases h1 : M ⊆ s.val
    · by_cases h2 : s.val ⊆ t.val
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, mul_one,
          sign_eq_of_superset A M hM t T0 (h1.trans h2) hMt0, ← pow_two, hκ]
      · simp [h2]
    · simp [h1]
  apply mulVec_ne_zero_of_pos (liebMattisRaise r) (marshallSign A) v u (marshallSign_sq A) hv
  · intro s t
    rw [hval]
    split_ifs <;> norm_num
  · refine ⟨⟨s0, hs0⟩, T0, ?_⟩
    rw [hval, if_pos ⟨hMs0, hs0t0⟩]
    norm_num

/-- Lowering a strictly Marshall-positive vector of sector `r` does not vanish when
`r + 1 ≤ |A|`. -/
private lemma lower_ne_zero (A : Finset V) {r : ℕ} (hrA : r + 1 ≤ A.card)
    (v : SpinSector V r → ℝ) (hv : ∀ s, 0 < marshallSign A s * v s) :
    (liebMattisRaise r)ᵀ *ᵥ v ≠ 0 := by
  obtain ⟨t0, ht0A, ht0⟩ := Finset.exists_subset_card_eq hrA
  obtain ⟨s0, hs0t0, hs0⟩ := Finset.exists_subset_card_eq (by omega : r ≤ t0.card)
  let κ : ℝ := (-1) ^ r
  let w : SpinSector V (r + 1) → ℝ := fun t => if t.val ⊆ A then κ else 0
  have hsign : ∀ s : SpinSector V r, s.val ⊆ A → marshallSign A s = κ := by
    intro s hs
    unfold marshallSign
    rw [Finset.inter_eq_left.mpr hs, s.2]
  have hκ : κ ^ 2 = 1 := by
    show ((-1 : ℝ) ^ r) ^ 2 = 1
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hval : ∀ t s, w t * (liebMattisRaise r)ᵀ t s * marshallSign A s =
      if t.val ⊆ A ∧ s.val ⊆ t.val then 1 else 0 := by
    intro t s
    simp only [w, transpose_apply, liebMattisRaise]
    by_cases h1 : t.val ⊆ A
    · by_cases h2 : s.val ⊆ t.val
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, mul_one, hsign s (h2.trans h1),
          ← pow_two, hκ]
      · simp [h2]
    · simp [h1]
  apply mulVec_ne_zero_of_pos _ (marshallSign A) v w (marshallSign_sq A) hv
  · intro t s
    rw [hval]
    split_ifs <;> norm_num
  · refine ⟨⟨t0, ht0⟩, ⟨s0, hs0⟩, ?_⟩
    rw [hval, if_pos ⟨ht0A, hs0t0⟩]
    norm_num

/-- Raising carries an eigenvector of sector `r + 1` to one of sector `r` with the same energy. -/
private lemma raise_eigen (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (r : ℕ)
    (v : SpinSector V (r + 1) → ℝ) (a : ℝ) (hv : heisenberg G A J (r + 1) *ᵥ v = a • v) :
    heisenberg G A J r *ᵥ (liebMattisRaise r *ᵥ v) = a • (liebMattisRaise r *ᵥ v) := by
  rw [mulVec_mulVec, lieb_mattis_raise_intertwines_heisenberg, ← mulVec_mulVec, hv,
    mulVec_smul]

/-- Lowering carries an eigenvector of sector `r` to one of sector `r + 1` with the same energy. -/
private lemma lower_eigen (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (r : ℕ)
    (v : SpinSector V r → ℝ) (a : ℝ) (hv : heisenberg G A J r *ᵥ v = a • v) :
    heisenberg G A J (r + 1) *ᵥ ((liebMattisRaise r)ᵀ *ᵥ v) =
      a • ((liebMattisRaise r)ᵀ *ᵥ v) := by
  have hComm := congrArg Matrix.transpose (lieb_mattis_raise_intertwines_heisenberg G A J r)
  simp only [Matrix.transpose_mul, (heisenberg_isSymm G A J (r := r)).eq,
    (heisenberg_isSymm G A J (r := r + 1)).eq] at hComm
  rw [mulVec_mulVec, ← hComm, ← mulVec_mulVec, hv, mulVec_smul]

/-- Real simplicity of the sector ground level. -/
private lemma real_simple (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) {r : ℕ} (hr : r ≤ Fintype.card V)
    {v u : SpinSector V r → ℝ} (hvne : v ≠ 0)
    (hv : heisenberg G A J r *ᵥ v =
      groundEnergy (complexMatrix (heisenberg G A J r)) • v)
    (hu : heisenberg G A J r *ᵥ u =
      groundEnergy (complexMatrix (heisenberg G A J r)) • u) :
    ∃ k : ℝ, u = k • v := by
  obtain ⟨-, hrank⟩ := marshall_spin_half G hG A hAB J hJ r hr
  let H := heisenberg G A J r
  let E := groundEnergy (complexMatrix H)
  let L := Module.End.eigenspace (complexMatrix H).mulVecLin (E : ℂ)
  let vc : L :=
    ⟨fun j => (v j : ℂ), Module.End.mem_eigenspace_iff.mpr (complexify_eigen hv)⟩
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hvne (funext hcon)
  have hvc : vc ≠ 0 := by
    intro hz
    exact (Complex.ofReal_ne_zero.mpr hj)
      (congrArg (fun w : L => (w : SpinSector V r → ℂ) j) hz)
  let uc : L :=
    ⟨fun j => (u j : ℂ), Module.End.mem_eigenspace_iff.mpr (complexify_eigen hu)⟩
  obtain ⟨k, hk⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ℂ) vc hvc).mp hrank uc
  refine ⟨k.re, funext fun i => ?_⟩
  have he := congrArg (fun f : L => ((f : SpinSector V r → ℂ) i).re) hk
  change ((k * (v i : ℂ)).re = (u i : ℂ).re) at he
  simpa [Pi.smul_apply, smul_eq_mul, Complex.mul_re] using he.symm

/-- A sublattice-crossing pairing of `r ≤ min(|A|, |B|)` sites of `A`. -/
private lemma exists_cross_pairing (A : Finset V) {r : ℕ} (hr : r ≤ min A.card Aᶜ.card) :
    ∃ (M : Finset V) (π : V → V), M.card = r ∧ (∀ i ∈ M, π i ∉ M) ∧ Set.InjOn π M ∧
      (∀ i ∈ M, (i ∈ A ↔ π i ∉ A)) := by
  obtain ⟨M, hMA, hMc⟩ := Finset.exists_subset_card_eq (le_trans hr (min_le_left _ _))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := {x // x ∈ M}) (β := {x // x ∈ Aᶜ})
    (by simpa only [Fintype.card_coe, hMc] using le_trans hr (min_le_right _ _))
  let π : V → V := fun x => if hx : x ∈ M then (e ⟨x, hx⟩ : V) else x
  have hπ : ∀ i (hi : i ∈ M), π i ∉ A := by
    intro i hi
    simp only [π, dif_pos hi]
    exact Finset.mem_compl.mp (e ⟨i, hi⟩).2
  refine ⟨M, π, hMc, fun i hi h => hπ i hi (hMA h), fun i hi j hj hij => ?_,
    fun i hi => ⟨fun _ => hπ i hi, fun _ => hMA hi⟩⟩
  have hi' : i ∈ M := Finset.mem_coe.mp hi
  have hj' : j ∈ M := Finset.mem_coe.mp hj
  simp only [π, dif_pos hi', dif_pos hj'] at hij
  exact congrArg Subtype.val (e.injective (Subtype.ext hij))

/-- The sector ground vector for `r ≤ r*` is a highest-weight vector. -/
private lemma ground_highest_weight (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) (r : ℕ)
    (hr : r + 1 ≤ min A.card Aᶜ.card) :
    ∃ w : SpinSector V (r + 1) → ℝ, w ≠ 0 ∧
      heisenberg G A J (r + 1) *ᵥ w =
        groundEnergy (complexMatrix (heisenberg G A J (r + 1))) • w ∧
      liebMattisRaise r *ᵥ w = 0 := by
  obtain ⟨M, π, hMc, hπM, hinj, hMA⟩ := exists_cross_pairing A hr
  obtain ⟨w, hw1, hw2, -, hw4⟩ :=
    lieb_mattis_sector_ground_spin G hG A hAB J hJ M π (r + 1) hMc hπM hinj hMA
  refine ⟨w, fun h => by simp [h] at hw1, hw2, ?_⟩
  have hC : (liebMattisRaise r)ᵀ *ᵥ (liebMattisRaise r *ᵥ w) = 0 := by
    simp only [liebMattisCasimir] at hw4
    rw [add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at hw4
    exact add_eq_right.mp hw4
  have hn := dotProduct_transpose_mulVec (liebMattisRaise r) w (liebMattisRaise r *ᵥ w)
  rw [hC, dotProduct_zero] at hn
  exact dotProduct_self_eq_zero.mp hn.symm

/-- Ground energies do not decrease when one more spin is lowered beyond `r*`. -/
private lemma ground_le_succ (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) (r : ℕ)
    (hr : min A.card Aᶜ.card ≤ r) (hrN : r + 1 ≤ Fintype.card V) :
    groundEnergy (complexMatrix (heisenberg G A J r)) ≤
      groundEnergy (complexMatrix (heisenberg G A J (r + 1))) := by
  obtain ⟨⟨v, hv1, hv2, hv3⟩, -⟩ := marshall_spin_half G hG A hAB J hJ (r + 1) hrN
  obtain ⟨M, hM, hMc⟩ : ∃ M : Finset V, (M = A ∨ M = Aᶜ) ∧ M.card ≤ r := by
    by_cases h : A.card ≤ Aᶜ.card
    · exact ⟨A, Or.inl rfl, by rw [min_eq_left h] at hr; exact hr⟩
    · exact ⟨Aᶜ, Or.inr rfl, by rw [min_eq_right (not_le.mp h).le] at hr; exact hr⟩
  exact liebMattis_ground_le_of_eigen G A J (by omega) (raise_ne_zero A M hM hMc hrN v hv3)
    (raise_eigen G A J r v _ hv2)

/-- Strict decrease of ground energies up to `r*`. -/
private lemma ground_succ_lt (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) (r : ℕ)
    (hr : r + 1 ≤ min A.card Aᶜ.card) :
    groundEnergy (complexMatrix (heisenberg G A J (r + 1))) <
      groundEnergy (complexMatrix (heisenberg G A J r)) := by
  have hAc : r + 1 ≤ A.card := le_trans hr (min_le_left _ _)
  have hN : r + 1 ≤ Fintype.card V := le_trans hAc (Finset.card_le_univ A)
  obtain ⟨⟨v, -, hv2, hv3⟩, -⟩ := marshall_spin_half G hG A hAB J hJ r (by omega)
  have hL := lower_ne_zero A hAc v hv3
  have hLe := lower_eigen G A J r v _ hv2
  apply lt_of_le_of_ne (liebMattis_ground_le_of_eigen G A J hN hL hLe)
  intro heq
  obtain ⟨w, hw0, hw1, hw2⟩ := ground_highest_weight G hG A hAB J hJ r hr
  rw [← heq] at hLe
  obtain ⟨k, hk⟩ := real_simple G hG A hAB J hJ hN hw0 hw1 hLe
  have hRL : liebMattisRaise r *ᵥ ((liebMattisRaise r)ᵀ *ᵥ v) = 0 := by
    rw [hk, mulVec_smul, hw2, smul_zero]
  have hn := dotProduct_transpose_mulVec (liebMattisRaise r)ᵀ v
    ((liebMattisRaise r)ᵀ *ᵥ v)
  rw [transpose_transpose, hRL, dotProduct_zero] at hn
  exact hL (dotProduct_self_eq_zero.mp hn.symm)

/-- **Lieb–Mattis sector ordering (CD-22), spin one-half.** With `r* = min(|A|, |B|)`, the
sector ground energies `E_r` decrease strictly for `r ≤ r*` and do not decrease for
`r ≥ r*`. -/
theorem lieb_mattis_sector_energy_order (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) :
    (∀ r : ℕ, r + 1 ≤ min A.card Aᶜ.card →
      groundEnergy (complexMatrix (heisenberg G A J (r + 1))) <
        groundEnergy (complexMatrix (heisenberg G A J r))) ∧
    (∀ r : ℕ, min A.card Aᶜ.card ≤ r → r + 1 ≤ Fintype.card V →
      groundEnergy (complexMatrix (heisenberg G A J r)) ≤
        groundEnergy (complexMatrix (heisenberg G A J (r + 1)))) :=
  ⟨ground_succ_lt G hG A hAB J hJ, ground_le_succ G hG A hAB J hJ⟩

/-- **Lieb–Mattis global ground sector (CD-22), spin one-half.** Every eigenvalue of the
Heisenberg Hamiltonian in every magnetization sector is at least the ground energy of the
sector `S^z = |S_A - S_B|` (`r* = min(|A|, |B|)` down spins), and strictly above it in every
sector with `S^z > |S_A - S_B|`. -/
theorem lieb_mattis_global_ground (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) :
    let rs := min A.card Aᶜ.card
    (∀ r : ℕ, r ≤ Fintype.card V → ∀ (u : SpinSector V r → ℝ) (a : ℝ), u ≠ 0 →
      heisenberg G A J r *ᵥ u = a • u →
        groundEnergy (complexMatrix (heisenberg G A J rs)) ≤ a) ∧
    (∀ r : ℕ, r < rs → ∀ (u : SpinSector V r → ℝ) (a : ℝ), u ≠ 0 →
      heisenberg G A J r *ᵥ u = a • u →
        groundEnergy (complexMatrix (heisenberg G A J rs)) < a) := by
  intro rs
  let E : ℕ → ℝ := fun r => groundEnergy (complexMatrix (heisenberg G A J r))
  have hlt' : ∀ n r, r + n + 1 ≤ rs → E (r + n + 1) < E r := by
    intro n
    induction n with
    | zero => exact fun r hr => ground_succ_lt G hG A hAB J hJ r hr
    | succ n ih =>
      intro r hr
      have h1 : E (r + (n + 1) + 1) < E (r + n + 1) :=
        ground_succ_lt G hG A hAB J hJ (r + n + 1) (by omega)
      exact h1.trans (ih r (by omega))
  have hlt : ∀ r, r < rs → E rs < E r := by
    intro r hr
    have h := hlt' (rs - r - 1) r (by omega)
    rwa [show r + (rs - r - 1) + 1 = rs by omega] at h
  have hge' : ∀ n, rs + n ≤ Fintype.card V → E rs ≤ E (rs + n) := by
    intro n
    induction n with
    | zero => exact fun _ => le_rfl
    | succ n ih =>
      intro hn
      exact (ih (by omega)).trans
        (ground_le_succ G hG A hAB J hJ (rs + n) (by omega) (by omega))
  have hge : ∀ r, rs ≤ r → r ≤ Fintype.card V → E rs ≤ E r := by
    intro r hr hrN
    have h := hge' (r - rs) (by omega)
    rwa [show rs + (r - rs) = r by omega] at h
  have hle : ∀ r, r ≤ Fintype.card V → E rs ≤ E r := by
    intro r hrN
    rcases lt_or_ge r rs with h | h
    · exact (hlt r h).le
    · exact hge r h hrN
  refine ⟨fun r hrN u a hu hEig => (hle r hrN).trans (liebMattis_ground_le_of_eigen G A J hrN hu hEig),
    fun r hr u a hu hEig => ?_⟩
  have hrN : r ≤ Fintype.card V :=
    le_trans hr.le (le_trans (min_le_left _ _) (Finset.card_le_univ A))
  exact (hlt r hr).trans_le (liebMattis_ground_le_of_eigen G A J hrN hu hEig)

/-- Raising a Casimir eigenvector strictly below the top of its multiplet does not vanish. -/
private lemma raise_ne_zero_of_casimir (k : ℕ) (u : SpinSector V (k + 1) → ℝ) (μ : ℝ)
    (hu : u ≠ 0) (hC : liebMattisCasimir V (k + 1) *ᵥ u = μ • u)
    (hμ : liebMattisSz V (k + 1) * (liebMattisSz V (k + 1) + 1) < μ) :
    liebMattisRaise k *ᵥ u ≠ 0 := by
  intro hz
  simp only [liebMattisCasimir] at hC
  rw [add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, zero_add, smul_mulVec,
    one_mulVec] at hC
  have h := sub_eq_zero.mpr hC
  rw [← sub_smul, smul_eq_zero] at h
  rcases h with h | h
  · linarith
  · exact hu h

/-- Raising keeps the Casimir eigenvalue (away from the fully polarized sector). -/
private lemma raise_casimir (j : ℕ) (u : SpinSector V (j + 1 + 1) → ℝ) (μ : ℝ)
    (hC : liebMattisCasimir V (j + 1 + 1) *ᵥ u = μ • u) :
    liebMattisCasimir V (j + 1) *ᵥ (liebMattisRaise (j + 1) *ᵥ u) =
      μ • (liebMattisRaise (j + 1) *ᵥ u) := by
  simp only [liebMattisCasimir] at hC ⊢
  rw [add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at hC
  have hRR : (liebMattisRaise (j + 1))ᵀ *ᵥ (liebMattisRaise (j + 1) *ᵥ u) =
      (μ - liebMattisSz V (j + 1 + 1) * (liebMattisSz V (j + 1 + 1) + 1)) • u := by
    rw [sub_smul, ← hC, add_sub_cancel_right]
  have hQQ : ∀ x : SpinSector V (j + 1) → ℝ,
      (liebMattisRaise j)ᵀ *ᵥ (liebMattisRaise j *ᵥ x) =
        liebMattisRaise (j + 1) *ᵥ ((liebMattisRaise (j + 1))ᵀ *ᵥ x) -
          ((Fintype.card V : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) • x := by
    intro x
    have h := congrArg (fun M => M *ᵥ x) (lieb_mattis_physical_ladder_commutator (V := V) j)
    simp only [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at h
    rw [← h]
    abel
  have hσ : liebMattisSz V (j + 1 + 1) = liebMattisSz V (j + 1) - 1 := by
    simp only [liebMattisSz]; push_cast; ring
  have hσ₁ : (Fintype.card V : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) = 2 * liebMattisSz V (j + 1) := by
    simp only [liebMattisSz]; push_cast; ring
  rw [add_mulVec, ← mulVec_mulVec, hQQ, hRR, mulVec_smul, smul_mulVec, one_mulVec, hσ₁, hσ,
    ← sub_smul, ← add_smul]
  congr 1
  ring

/-- Every Casimir eigenvector of eigenvalue `S(S+1)`, `S = N/2 - r`, lying in a sector
`r + n` with `S^z ≥ -S`, has energy at least the ground energy of sector `r`. -/
private lemma ground_le_of_spin (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (r : ℕ) :
    ∀ n : ℕ, 2 * r + n ≤ Fintype.card V → ∀ (u : SpinSector V (r + n) → ℝ) (a : ℝ), u ≠ 0 →
      heisenberg G A J (r + n) *ᵥ u = a • u →
      liebMattisCasimir V (r + n) *ᵥ u =
        (liebMattisSz V r * (liebMattisSz V r + 1)) • u →
      groundEnergy (complexMatrix (heisenberg G A J r)) ≤ a := by
  intro n
  induction n with
  | zero =>
    intro hn u a hu hH _
    exact liebMattis_ground_le_of_eigen G A J (by omega) hu hH
  | succ n ih =>
    intro hn u a hu hH hC
    have hμ : liebMattisSz V (r + n + 1) * (liebMattisSz V (r + n + 1) + 1) <
        liebMattisSz V r * (liebMattisSz V r + 1) := by
      have hNn : (2 * r + n + 1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
      simp only [liebMattisSz]
      push_cast
      nlinarith
    have hRu := raise_ne_zero_of_casimir (r + n) u _ hu hC hμ
    have hHu := raise_eigen G A J (r + n) u a hH
    cases n with
    | zero => exact liebMattis_ground_le_of_eigen G A J (by omega) hRu hHu
    | succ m =>
      exact ih (by omega) _ a hRu hHu (raise_casimir (r + m) u _ hC)

/-- **Lieb–Mattis spin levels (CD-22), spin one-half.** For `r ≤ min(|A|, |B|)` and
`S = N/2 - r ≥ |S_A - S_B|`, the ground vector of the sector `S^z = S` is strictly
Marshall-positive with total spin `S`, and no eigenvector of total spin `S` in a sector with
`-S ≤ S^z ≤ S` lies below it: the sector ground energy is the lowest energy `E(S)` of total
spin `S`. By `lieb_mattis_sector_energy_order`, `E(S)` increases strictly with `S`. -/
theorem lieb_mattis_spin_level (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) (r : ℕ)
    (hr : r ≤ min A.card Aᶜ.card) :
    let S := liebMattisSz V r
    let E := groundEnergy (complexMatrix (heisenberg G A J r))
    (∃ v : SpinSector V r → ℝ, v ⬝ᵥ v = 1 ∧ heisenberg G A J r *ᵥ v = E • v ∧
      (∀ j, 0 < marshallSign A j * v j) ∧
      liebMattisCasimir V r *ᵥ v = (S * (S + 1)) • v) ∧
    ∀ n : ℕ, 2 * r + n ≤ Fintype.card V → ∀ (u : SpinSector V (r + n) → ℝ) (a : ℝ), u ≠ 0 →
      heisenberg G A J (r + n) *ᵥ u = a • u →
      liebMattisCasimir V (r + n) *ᵥ u = (S * (S + 1)) • u → E ≤ a := by
  intro S E
  obtain ⟨M, π, hMc, hπM, hinj, hMA⟩ := exists_cross_pairing A hr
  exact ⟨lieb_mattis_sector_ground_spin G hG A hAB J hJ M π r hMc hπM hinj hMA,
    ground_le_of_spin G A J r⟩

end

end Coelestis.CondensedMatter
