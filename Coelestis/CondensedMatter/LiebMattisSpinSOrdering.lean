import Coelestis.CondensedMatter.LiebMattisSpinSReference

/-!
# CD-22 · The Lieb–Mattis theorem for arbitrary site spins

Theory: Lieb and Mattis (1962). For a connected bipartite antiferromagnetic Heisenberg model
with sublattice spins `S_A = Σ_{x ∈ A} S_x`, `S_B = Σ_{x ∉ A} S_x`, the sector ground energies
`E_n` (sector with `n` lowerings, `S^z = S_A + S_B - n`) decrease strictly down to the sector
`n* = min(2 S_A, 2 S_B)` (`S^z = |S_A - S_B|`) and do not decrease after it; the ground state of
each sector `n ≤ n*` is a highest-weight state, of total spin `S_A + S_B - n`. Hence the
absolute ground level is that of the spin `|S_A - S_B|` multiplet.

Setting and assumptions (explicit hypotheses):
* `G` a finite connected simple graph (`hG`), bipartite with respect to `A` (`hAB`);
* antiferromagnetic exchange `0 < J x y` on every edge (`hJ`);
* site dimensions `d x ≥ 2`, that is spins `S_x = (d x - 1)/2 ≥ 1/2`, possibly site dependent.
The Hamiltonian is `lmHeisenberg G A J = Σ_{x ∈ A, x ~ y} J x y S_x · S_y` on the full
configuration space, `lmSectorHam G A J n` its sector matrix and `lmGround G A J n` the sector
ground energy.

Proved:
* `lm_spin_s_highest_weight`: for `n ≤ n*` every sector ground vector, extended to the full
  space, is annihilated by `S⁺`; `lm_spin_s_ground_casimir`: it has Casimir eigenvalue
  `M(M+1)` with `M = S_A + S_B - n`;
* `lm_spin_s_sector_order`: `E_{n+1} < E_n` for `n + 1 ≤ n*`, and `E_n ≤ E_{n+1}` for
  `n* ≤ n < 2(S_A + S_B)`;
* `lm_spin_s_global_ground`: every eigenvalue in every sector is at least `E_{n*}`, strictly
  above it in the sectors `n < n*`.

Proof sketch. Sectors are the eigenspaces of the diagonal total `S^z`, and the commutation
relations move vectors between them. Sector ground vectors are Marshall-positive and simple
(`lm_marshall_spin_s`). For `n ≤ n*`, `S⁻S⁺ψ` is again a ground vector, so a multiple of `ψ`;
its pairing with the Marshall-nonnegative highest-weight reference vector `w` of the sector is
`⟨S⁺w, S⁺ψ⟩ = 0`, while `⟨w, ψ⟩ > 0`, so `S⁻S⁺ψ = 0` and `S⁺ψ = 0`. Lowering a sector ground
vector with `n + 1 ≤ n*` gives a vector of energy `E_n` in sector `n + 1`, nonzero because
`S⁺S⁻ψ = 2(S - n)ψ`; if `E_{n+1} = E_n` it would be a multiple of the highest-weight ground
vector of sector `n + 1`, contradicting `S⁺S⁻ψ ≠ 0`. Beyond `n*`, raising the ground vector of
sector `n + 1` cannot vanish: its pairing with `(S_A⁻)^a (S_B⁻)^(2S_B) Ω` (or the same with the
sublattices exchanged) equals the pairing of the sign-definite vector
`(S_A⁻)^(a+1) (S_B⁻)^(2S_B) Ω` with the Marshall-positive ground vector.

Version: a finite connected exchange graph, bipartite with respect to `A`, with
antiferromagnetic bonds `J > 0` on every edge. The 1962 theorem also allows ferromagnetic
couplings inside a sublattice (with `J ≥ 0` between the sublattices); those intra-sublattice
ferromagnetic bonds are not covered here.

Not covered: intra-sublattice ferromagnetic bonds (above), strict increase beyond `n*` (the
mirror image of the strict part under spin flip) and the variational characterization of `E(S)`
as the lowest energy of total spin `S`.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

variable (d) in
/-- The maximal total spin `Σ_x S_x`. -/
noncomputable def lmSpinMax : ℝ := ∑ x, (((d x : ℝ) - 1) / 2)

/-- Ground energy of a magnetization sector. -/
noncomputable def lmGround (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (n : ℕ) : ℝ :=
  groundEnergy (complexMatrix (lmSectorHam (d := d) G A J n))

variable (d) in
/-- The ladder-form total-spin Casimir `S⁻S⁺ + S^z(S^z + 1)`. -/
noncomputable def lmCasimir : Matrix (LMCfg d) (LMCfg d) ℝ :=
  lmTotMinus d * lmTotPlus d + lmTotZ d * (lmTotZ d + 1)

/-- Extension by zero of a sector vector. -/
noncomputable def lmExt {n : ℕ} (u : LMSector d n → ℝ) : LMCfg d → ℝ :=
  fun c => if h : ∑ x, (c x : ℕ) = n then u ⟨c, h⟩ else 0

/-- The matrix of any `H` on the sector with `n` lowerings. -/
noncomputable def lmSecOf (H : Matrix (LMCfg d) (LMCfg d) ℝ) (n : ℕ) :
    Matrix (LMSector d n) (LMSector d n) ℝ :=
  fun c c' => H c.1 c'.1

/-- Ground energy of any `H` on the sector with `n` lowerings. -/
noncomputable def lmGroundOf (H : Matrix (LMCfg d) (LMCfg d) ℝ) (n : ℕ) : ℝ :=
  groundEnergy (complexMatrix (lmSecOf H n))

/-- The Marshall–Perron–Frobenius property of `H` for the sublattice `A`: every nonempty
sector has a simple complex ground eigenvalue with a Marshall-positive real ground vector. -/
def LMMarshall (A : Finset V) (H : Matrix (LMCfg d) (LMCfg d) ℝ) : Prop :=
  ∀ n, n ≤ ∑ x, (d x - 1) →
    (∃ u : LMSector d n → ℝ, u ⬝ᵥ u = 1 ∧ lmSecOf H n *ᵥ u = lmGroundOf H n • u ∧
      ∀ c, 0 < lmSign A c.1 * u c) ∧
    Module.finrank ℂ (Module.End.eigenspace (complexMatrix (lmSecOf H n)).mulVecLin
      (lmGroundOf H n : ℂ)) = 1

theorem lm_heisenberg_isSymm (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) :
    (lmHeisenberg (d := d) G A J).IsSymm := by
  ext c c'
  rw [transpose_apply, lm_heisenberg_apply, lm_heisenberg_apply]
  refine sum_congr rfl fun p hp => ?_
  have hne : p.1 ≠ p.2 := by
    classical
    exact (mem_filter.mp hp).2.2.ne
  rw [lm_bond_symm hne]

theorem lm_heisenberg_commute_minus (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) :
    lmHeisenberg (d := d) G A J * lmTotMinus d = lmTotMinus d * lmHeisenberg (d := d) G A J := by
  have h := congrArg Matrix.transpose (lm_heisenberg_commute_plus (d := d) G A J)
  rw [transpose_mul, transpose_mul, (lm_heisenberg_isSymm G A J).eq] at h
  rw [lm_totMinus_eq]
  exact h.symm

/-- A symmetric `H` commuting with `S⁺` commutes with `S⁻`. -/
theorem lm_gen_commute_minus {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm)
    (hHP : H * lmTotPlus d = lmTotPlus d * H) : H * lmTotMinus d = lmTotMinus d * H := by
  have h := congrArg Matrix.transpose hHP
  rw [transpose_mul, transpose_mul, hHS.eq] at h
  rw [lm_totMinus_eq]
  exact h.symm

/-- Sector matrices of a symmetric `H` are symmetric. -/
theorem lm_gen_sec_symm {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (n : ℕ) :
    (lmSecOf H n).IsSymm := by
  ext c c'
  simp only [transpose_apply, lmSecOf]
  exact congrFun (congrFun hHS.eq c.1) c'.1

/-- The Heisenberg Hamiltonian has the Marshall property (`lm_marshall_spin_s`). -/
theorem lm_heisenberg_marshall (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    LMMarshall A (lmHeisenberg (d := d) G A J) :=
  fun n hn => lm_marshall_spin_s G hG A hAB J hJ hd n hn

/-- The total `S^z` is diagonal with entry `Σ_x (S_x - c x)`. -/
theorem lm_totZ_mulVec (v : LMCfg d → ℝ) (c : LMCfg d) :
    (lmTotZ d *ᵥ v) c = (∑ x, (((d x : ℝ) - 1) / 2 - ((c x : ℕ) : ℝ))) * v c := by
  unfold lmTotZ
  rw [sum_mulVec, Finset.sum_apply, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single c]
  · simp [lmSiteOp, spinZ]
  · intro c' _ hne
    simp only [lmSiteOp]
    split_ifs with hag
    · have hx : c x ≠ c' x := fun h => hne (funext fun z => by
        by_cases hz : z = x
        · subst hz; exact h.symm
        · exact (hag z hz).symm)
      rw [spinZ, diagonal_apply_ne _ hx, zero_mul]
    · rw [zero_mul]
  · intro h; exact absurd (mem_univ c) h

theorem lm_supp_of_totZ {v : LMCfg d → ℝ} {n : ℕ}
    (hv : lmTotZ d *ᵥ v = (lmSpinMax d - n) • v) (c : LMCfg d) (hc : v c ≠ 0) :
    ∑ x, (c x : ℕ) = n := by
  have h := congrFun hv c
  rw [lm_totZ_mulVec, Pi.smul_apply, smul_eq_mul] at h
  have h' := mul_right_cancel₀ hc h
  rw [sum_sub_distrib, lmSpinMax] at h'
  have : ((∑ x, (c x : ℕ) : ℕ) : ℝ) = n := by push_cast; linarith
  exact_mod_cast this

theorem lm_totZ_of_supp {v : LMCfg d → ℝ} {n : ℕ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n) :
    lmTotZ d *ᵥ v = (lmSpinMax d - n) • v := by
  funext c
  rw [lm_totZ_mulVec, Pi.smul_apply, smul_eq_mul]
  by_cases hc : v c = 0
  · rw [hc, mul_zero, mul_zero]
  · rw [sum_sub_distrib, ← Nat.cast_sum, hv c hc, lmSpinMax]

private lemma comm_MP {R : Type*} [Ring R] (Z M P : R) (hZM : Z * M - M * Z = -M)
    (hZP : Z * P - P * Z = P) : Z * (M * P) = M * P * Z := by
  have key : Z * (M * P) - M * P * Z = (Z * M - M * Z + M) * P + M * (Z * P - P * Z - P) := by
    noncomm_ring
  rw [hZM, hZP, neg_add_cancel, sub_self, zero_mul, mul_zero, add_zero] at key
  exact sub_eq_zero.mp key

/-- Raising moves a vector from sector `n + 1` to sector `n`. -/
theorem lm_plus_supp {v : LMCfg d → ℝ} {n : ℕ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n + 1) :
    ∀ c, (lmTotPlus d *ᵥ v) c ≠ 0 → ∑ x, (c x : ℕ) = n := by
  apply lm_supp_of_totZ
  have hzp : lmTotZ d * lmTotPlus d = lmTotPlus d * lmTotZ d + lmTotPlus d := by
    have h := lm_tot_z_plus (d := d)
    rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]
  rw [mulVec_mulVec, hzp, add_mulVec, ← mulVec_mulVec, lm_totZ_of_supp hv, mulVec_smul]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Lowering moves a vector from sector `n` to sector `n + 1`. -/
theorem lm_minus_supp {v : LMCfg d → ℝ} {n : ℕ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n) :
    ∀ c, (lmTotMinus d *ᵥ v) c ≠ 0 → ∑ x, (c x : ℕ) = n + 1 := by
  apply lm_supp_of_totZ
  have hzm : lmTotZ d * lmTotMinus d = lmTotMinus d * lmTotZ d - lmTotMinus d := by
    rw [sub_eq_add_neg, ← lm_tot_z_minus]; abel
  rw [mulVec_mulVec, hzm, sub_mulVec, ← mulVec_mulVec, lm_totZ_of_supp hv, mulVec_smul]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Form of `lm_heisenberg_supp` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_supp {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHZ : H * lmTotZ d = lmTotZ d * H)
    {v : LMCfg d → ℝ} {n : ℕ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n) :
    ∀ c, (H *ᵥ v) c ≠ 0 → ∑ x, (c x : ℕ) = n := by
  apply lm_supp_of_totZ
  rw [mulVec_mulVec, ← hHZ, ← mulVec_mulVec, lm_totZ_of_supp hv,
    mulVec_smul]

/-- The Hamiltonian preserves sectors. -/
theorem lm_heisenberg_supp (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ)
    {v : LMCfg d → ℝ} {n : ℕ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n) :
    ∀ c, (lmHeisenberg (d := d) G A J *ᵥ v) c ≠ 0 → ∑ x, (c x : ℕ) = n := by
  exact lm_gen_supp (lm_heisenberg_commute_z G A J) hv

theorem ext_supp {n : ℕ} (u : LMSector d n → ℝ) :
    ∀ c, lmExt u c ≠ 0 → ∑ x, (c x : ℕ) = n := fun c hc => by
  by_contra h; exact hc (dif_neg h)

theorem sum_ext {n : ℕ} (f : LMCfg d → ℝ) (u : LMSector d n → ℝ) :
    ∑ c, f c * lmExt u c = ∑ c : LMSector d n, f c.1 * u c := by
  have hne : ∀ c ∈ (univ : Finset (LMCfg d)), f c * lmExt u c ≠ 0 →
      ∑ x, (c x : ℕ) = n := fun c _ hc => ext_supp u c (right_ne_zero_of_mul hc)
  rw [← Finset.sum_filter_of_ne hne,
    Finset.sum_subtype (p := fun c : LMCfg d => ∑ x, (c x : ℕ) = n) _ (fun c => by simp)]
  refine Fintype.sum_congr _ _ fun c => ?_
  simp [lmExt, c.2]

theorem ext_res {n : ℕ} {v : LMCfg d → ℝ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n) :
    lmExt (fun c : LMSector d n => v c.1) = v := by
  funext c
  unfold lmExt
  split_ifs with h
  · rfl
  · by_contra hc; exact h (hv c (Ne.symm hc))

theorem ext_ne_zero {n : ℕ} {u : LMSector d n → ℝ} (hu : u ≠ 0) : lmExt u ≠ 0 := by
  intro h
  apply hu
  funext c
  have := congrFun h c.1
  simpa [lmExt, c.2] using this

/-- Form of `lm_ext_eigen` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_ext_eigen {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHZ : H * lmTotZ d = lmTotZ d * H) {n : ℕ}
    {u : LMSector d n → ℝ} {a : ℝ} (hu : lmSecOf H n *ᵥ u = a • u) :
    H *ᵥ lmExt u = a • lmExt u := by
  funext c
  by_cases hc : ∑ x, (c x : ℕ) = n
  · have h := congrFun hu ⟨c, hc⟩
    simp only [mulVec, dotProduct, lmSecOf, Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [sum_ext, h]
    simp [lmExt, hc]
  · rw [Pi.smul_apply, smul_eq_mul, show lmExt u c = 0 from dif_neg hc, mul_zero]
    by_contra h
    exact hc (lm_gen_supp hHZ (ext_supp u) c h)

theorem lm_ext_eigen (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) {n : ℕ}
    {u : LMSector d n → ℝ} {a : ℝ} (hu : lmSectorHam (d := d) G A J n *ᵥ u = a • u) :
    lmHeisenberg (d := d) G A J *ᵥ lmExt u = a • lmExt u := by
  exact lm_gen_ext_eigen (lm_heisenberg_commute_z G A J) hu

/-- Form of `res_eigen` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_res_eigen {H : Matrix (LMCfg d) (LMCfg d) ℝ} {n : ℕ}
    {v : LMCfg d → ℝ} {a : ℝ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n)
    (hE : H *ᵥ v = a • v) :
    lmSecOf H n *ᵥ (fun c : LMSector d n => v c.1) =
      a • (fun c : LMSector d n => v c.1) := by
  funext c
  have h := sum_ext (H c.1) (fun c : LMSector d n => v c.1)
  rw [ext_res hv] at h
  have h2 := congrFun hE c.1
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2 ⊢
  simp only [lmSecOf]
  rw [← h, h2]

theorem res_eigen (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) {n : ℕ}
    {v : LMCfg d → ℝ} {a : ℝ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n)
    (hE : lmHeisenberg (d := d) G A J *ᵥ v = a • v) :
    lmSectorHam (d := d) G A J n *ᵥ (fun c : LMSector d n => v c.1) =
      a • (fun c : LMSector d n => v c.1) := by
  exact lm_gen_res_eigen hv hE

/-- Form of `lm_ground_le` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_ground_le {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) {n : ℕ}
    {v : LMCfg d → ℝ} {a : ℝ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n) (hvne : v ≠ 0)
    (hE : H *ᵥ v = a • v) : lmGroundOf H n ≤ a := by
  obtain ⟨c0, hc0⟩ : ∃ c, v c ≠ 0 := by
    by_contra h; push_neg at h; exact hvne (funext h)
  have : Nonempty (LMSector d n) := ⟨⟨c0, hv c0 hc0⟩⟩
  let u : LMSector d n → ℝ := fun c => v c.1
  have hune : u ≠ 0 := fun h => hc0 (congrFun h ⟨c0, hv c0 hc0⟩)
  obtain ⟨hbound, -⟩ := real_ground_data ((lm_gen_sec_symm hHS n))
  have h := hbound u
  have hpos : 0 < u ⬝ᵥ u := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    exact fun h => hune (dotProduct_self_eq_zero.mp h.symm)
  have hq : qf (lmSecOf H n) u = a * (u ⬝ᵥ u) := by
    simp only [qf, u, lm_gen_res_eigen hv hE, dotProduct_smul, smul_eq_mul]
  rw [hq] at h
  exact le_of_mul_le_mul_right h hpos

/-- Variational bound in the full space: a nonzero sector-`n` eigenvector has energy at
least `E_n`. -/
theorem lm_ground_le (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) {n : ℕ}
    {v : LMCfg d → ℝ} {a : ℝ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n) (hvne : v ≠ 0)
    (hE : lmHeisenberg (d := d) G A J *ᵥ v = a • v) : lmGround (d := d) G A J n ≤ a := by
  exact lm_gen_ground_le (lm_heisenberg_isSymm G A J) hv hvne hE

/-- Real eigenvectors in a one-dimensional complex eigenspace are proportional. -/
theorem real_simple {C : Type*} [Fintype C] [DecidableEq C] {H : Matrix C C ℝ} {e : ℝ}
    (hrank : Module.finrank ℂ (Module.End.eigenspace (complexMatrix H).mulVecLin (e : ℂ)) = 1)
    {v u : C → ℝ} (hvne : v ≠ 0) (hv : H *ᵥ v = e • v) (hu : H *ᵥ u = e • u) :
    ∃ k : ℝ, u = k • v := by
  let L := Module.End.eigenspace (complexMatrix H).mulVecLin (e : ℂ)
  let vc : L := ⟨fun j => (v j : ℂ), Module.End.mem_eigenspace_iff.mpr (complexify_eigen hv)⟩
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hvne (funext hcon)
  have hvc : vc ≠ 0 := by
    intro hz
    exact (Complex.ofReal_ne_zero.mpr hj) (congrArg (fun w : L => (w : C → ℂ) j) hz)
  let uc : L := ⟨fun j => (u j : ℂ), Module.End.mem_eigenspace_iff.mpr (complexify_eigen hu)⟩
  obtain ⟨k, hk⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ℂ) vc hvc).mp hrank uc
  refine ⟨k.re, funext fun i => ?_⟩
  have he := congrArg (fun f : L => ((f : C → ℂ) i).re) hk
  change ((k * (v i : ℂ)).re = (u i : ℂ).re) at he
  simpa [Pi.smul_apply, smul_eq_mul, Complex.mul_re] using he.symm

/-- Sector ground data in the full space: a Marshall-positive ground vector `ψ`, and every
sector-`n` eigenvector of energy `E_n` is a multiple of it. -/
private lemma ground_data (A : Finset V) {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHP : H * lmTotPlus d = lmTotPlus d * H) (hHZ : H * lmTotZ d = lmTotZ d * H) (hHM : LMMarshall A H) (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hn : n ≤ ∑ x, (d x - 1)) :
    ∃ ψ : LMCfg d → ℝ, (∀ c, ψ c ≠ 0 → ∑ x, (c x : ℕ) = n) ∧
      (∀ c, ∑ x, (c x : ℕ) = n → 0 < lmSign A c * ψ c) ∧
      H *ᵥ ψ = lmGroundOf H n • ψ ∧
      ∀ v : LMCfg d → ℝ, (∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n) →
        H *ᵥ v = lmGroundOf H n • v →
        ∃ k : ℝ, v = k • ψ := by
  obtain ⟨⟨u, hu1, hu2, hu3⟩, hrank⟩ := hHM n hn
  have hune : u ≠ 0 := by
    intro h; rw [h] at hu1; simp at hu1
  refine ⟨lmExt u, ext_supp u, fun c hc => ?_, lm_gen_ext_eigen hHZ hu2, fun v hv hE => ?_⟩
  · have := hu3 ⟨c, hc⟩
    simpa [lmExt, hc] using this
  · obtain ⟨k, hk⟩ := real_simple hrank hune hu2 (lm_gen_res_eigen hv hE)
    refine ⟨k, ?_⟩
    rw [← ext_res hv, hk]
    funext c
    simp only [lmExt, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp

/-- Pairing of a Marshall-nonnegative sector vector with a Marshall-positive one. -/
private lemma pair_pos (A : Finset V) {n : ℕ} {ψ v : LMCfg d → ℝ}
    (hψpos : ∀ c, ∑ x, (c x : ℕ) = n → 0 < lmSign A c * ψ c)
    (hψsupp : ∀ c, ψ c ≠ 0 → ∑ x, (c x : ℕ) = n)
    (hv : ∀ c, 0 ≤ lmSign A c * v c) (hvsupp : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n)
    (hvne : v ≠ 0) : 0 < v ⬝ᵥ ψ := by
  obtain ⟨c0, hc0⟩ : ∃ c, v c ≠ 0 := by
    by_contra h; push_neg at h; exact hvne (funext h)
  have key : ∀ c, v c * ψ c = (lmSign A c * v c) * (lmSign A c * ψ c) := fun c => by
    rw [show (lmSign A c * v c) * (lmSign A c * ψ c) = lmSign A c ^ 2 * (v c * ψ c) by ring,
      lm_sign_sq, one_mul]
  have hψnn : ∀ c, 0 ≤ lmSign A c * ψ c := fun c => by
    by_cases h : ψ c = 0
    · rw [h, mul_zero]
    · exact (hψpos c (hψsupp c h)).le
  have hsgn : lmSign A c0 ≠ 0 := fun h => by have := lm_sign_sq A c0; rw [h] at this; norm_num at this
  unfold dotProduct
  rw [sum_congr rfl (fun c _ => key c)]
  refine Finset.sum_pos' (fun c _ => mul_nonneg (hv c) (hψnn c)) ⟨c0, mem_univ _, ?_⟩
  exact mul_pos (lt_of_le_of_ne (hv c0) (Ne.symm (mul_ne_zero hsgn hc0)))
    (hψpos c0 (hvsupp c0 hc0))

/-- `2 S = 2 Σ S_x` is the maximal lowering count. -/
lemma lm_two_spinMax (hd : ∀ x, 1 ≤ d x) :
    2 * lmSpinMax d = ((∑ x, (d x - 1) : ℕ) : ℝ) := by
  rw [lmSpinMax, Finset.mul_sum, Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Nat.cast_sub (hd x)]
  push_cast
  ring

private lemma total_split (A : Finset V) :
    ∑ x, (d x - 1) = ∑ x ∈ A, (d x - 1) + ∑ x ∈ Aᶜ, (d x - 1) :=
  (Finset.sum_add_sum_compl A _).symm

/-- Form of `lm_spin_s_highest_weight` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_highest_weight (A : Finset V) {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHP : H * lmTotPlus d = lmTotPlus d * H) (hHZ : H * lmTotZ d = lmTotZ d * H) (hHM : LMMarshall A H) (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hnA : n ≤ ∑ x ∈ A, (d x - 1)) (hnB : n ≤ ∑ x ∈ Aᶜ, (d x - 1))
    {v : LMCfg d → ℝ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n)
    (hE : H *ᵥ v = lmGroundOf H n • v) :
    lmTotPlus d *ᵥ v = 0 := by
  have hd1 : ∀ x, 1 ≤ d x := fun x => by have := hd x; omega
  have hn : n ≤ ∑ x, (d x - 1) := by rw [total_split A]; omega
  obtain ⟨ψ, hψs, hψp, -, hsimple⟩ := ground_data A hHS hHP hHZ hHM hd n hn
  obtain ⟨w, hw0, hws, hwm, hwne⟩ := lm_reference_vector A hd1 n hnA hnB
  have hZMP : lmTotZ d * (lmTotMinus d * lmTotPlus d) =
      lmTotMinus d * lmTotPlus d * lmTotZ d :=
    comm_MP (lmTotZ d) (lmTotMinus d) (lmTotPlus d) lm_tot_z_minus lm_tot_z_plus
  have hφz : lmTotZ d *ᵥ ((lmTotMinus d * lmTotPlus d) *ᵥ v) =
      (lmSpinMax d - n) • ((lmTotMinus d * lmTotPlus d) *ᵥ v) := by
    rw [mulVec_mulVec v (lmTotZ d), hZMP, ← mulVec_mulVec v (lmTotMinus d * lmTotPlus d),
      lm_totZ_of_supp hv, mulVec_smul]
  have hHMP : H * (lmTotMinus d * lmTotPlus d) =
      lmTotMinus d * lmTotPlus d * H := by
    rw [← mul_assoc, (lm_gen_commute_minus hHS hHP), mul_assoc, hHP,
      ← mul_assoc]
  have hφE : H *ᵥ ((lmTotMinus d * lmTotPlus d) *ᵥ v) =
      lmGroundOf H n • ((lmTotMinus d * lmTotPlus d) *ᵥ v) := by
    rw [mulVec_mulVec v (H), hHMP,
      ← mulVec_mulVec v (lmTotMinus d * lmTotPlus d), hE, mulVec_smul]
  obtain ⟨k, hk⟩ := hsimple _ (lm_supp_of_totZ hφz) hφE
  have hdot : ∀ u : LMCfg d → ℝ,
      u ⬝ᵥ ((lmTotMinus d * lmTotPlus d) *ᵥ v) = (lmTotPlus d *ᵥ u) ⬝ᵥ (lmTotPlus d *ᵥ v) := by
    intro u
    rw [← mulVec_mulVec, lm_totMinus_eq, dotProduct_mulVec, vecMul_transpose]
  have hpair : w ⬝ᵥ ((lmTotMinus d * lmTotPlus d) *ᵥ v) = 0 := by
    rw [hdot, hw0, zero_dotProduct]
  have hwψ := pair_pos A hψp hψs hwm hws hwne
  have hk0 : k = 0 := by
    rw [hk, dotProduct_smul, smul_eq_mul] at hpair
    exact (mul_eq_zero.mp hpair).resolve_right hwψ.ne'
  rw [hk0, zero_smul] at hk
  have hsq : (lmTotPlus d *ᵥ v) ⬝ᵥ (lmTotPlus d *ᵥ v) = 0 := by
    rw [← hdot, hk, dotProduct_zero]
  exact dotProduct_self_eq_zero.mp hsq

/-- **Sector ground states up to `n*` are highest weight.** -/
theorem lm_spin_s_highest_weight (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hnA : n ≤ ∑ x ∈ A, (d x - 1)) (hnB : n ≤ ∑ x ∈ Aᶜ, (d x - 1))
    {v : LMCfg d → ℝ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n)
    (hE : lmHeisenberg (d := d) G A J *ᵥ v = lmGround (d := d) G A J n • v) :
    lmTotPlus d *ᵥ v = 0 := by
  exact lm_gen_highest_weight A (lm_heisenberg_isSymm G A J) (lm_heisenberg_commute_plus G A J)
    (lm_heisenberg_commute_z G A J) (lm_heisenberg_marshall G hG A hAB J hJ hd) hd n hnA hnB hv hE

/-- Form of `lm_spin_s_ground_casimir` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_ground_casimir (A : Finset V) {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHP : H * lmTotPlus d = lmTotPlus d * H) (hHZ : H * lmTotZ d = lmTotZ d * H) (hHM : LMMarshall A H) (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hnA : n ≤ ∑ x ∈ A, (d x - 1)) (hnB : n ≤ ∑ x ∈ Aᶜ, (d x - 1))
    {v : LMCfg d → ℝ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n)
    (hE : H *ᵥ v = lmGroundOf H n • v) :
    lmCasimir d *ᵥ v = ((lmSpinMax d - n) * (lmSpinMax d - n + 1)) • v := by
  have hP := lm_gen_highest_weight A hHS hHP hHZ hHM hd n hnA hnB hv hE
  have hZ := lm_totZ_of_supp hv
  unfold lmCasimir
  rw [add_mulVec, ← mulVec_mulVec, hP, mulVec_zero, zero_add, ← mulVec_mulVec, add_mulVec,
    one_mulVec, hZ, mulVec_add, mulVec_smul, hZ]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Spin of the sector ground states up to `n*`.** The ladder Casimir has eigenvalue
`M(M+1)` with `M = Σ S_x - n`. -/
theorem lm_spin_s_ground_casimir (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hnA : n ≤ ∑ x ∈ A, (d x - 1)) (hnB : n ≤ ∑ x ∈ Aᶜ, (d x - 1))
    {v : LMCfg d → ℝ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n)
    (hE : lmHeisenberg (d := d) G A J *ᵥ v = lmGround (d := d) G A J n • v) :
    lmCasimir d *ᵥ v = ((lmSpinMax d - n) * (lmSpinMax d - n + 1)) • v := by
  exact lm_gen_ground_casimir A (lm_heisenberg_isSymm G A J) (lm_heisenberg_commute_plus G A J)
    (lm_heisenberg_commute_z G A J) (lm_heisenberg_marshall G hG A hAB J hJ hd) hd n hnA hnB hv hE

/-- Raising a Marshall-positive vector of sector `n + 1` beyond `n*` does not vanish. -/
private lemma raise_ne_zero (A s : Finset V) (hs : s = A ∨ s = Aᶜ) (hd : ∀ x, 1 ≤ d x)
    {n : ℕ} (hsc : ∑ x ∈ sᶜ, (d x - 1) ≤ n) (hn : n + 1 ≤ ∑ x, (d x - 1))
    {ψ : LMCfg d → ℝ} (hψp : ∀ c, ∑ x, (c x : ℕ) = n + 1 → 0 < lmSign A c * ψ c)
    (hψs : ∀ c, ψ c ≠ 0 → ∑ x, (c x : ℕ) = n + 1) : lmTotPlus d *ᵥ ψ ≠ 0 := by
  set NC := ∑ x ∈ sᶜ, (d x - 1)
  set a := n - NC
  have hT' : lmTotMinus d *ᵥ lmT s hd a NC = lmT s hd (a + 1) NC := by
    rw [lm_totMinus_split s, add_mulVec, lm_subMinus_T, lm_T_full, add_zero]
  have hne : lmT s hd (a + 1) NC ≠ 0 := by
    refine lm_T_ne_zero s hd (a + 1) NC ?_ le_rfl
    have := total_split (d := d) s
    omega
  have hsupp : ∀ c, lmT s hd (a + 1) NC c ≠ 0 → ∑ x, (c x : ℕ) = n + 1 ∧
      ∑ x ∈ s, (c x : ℕ) = a + 1 := fun c hc => by
    obtain ⟨h1, h2⟩ := lm_T_supp s hd (a + 1) NC c hc
    exact ⟨by omega, h1⟩
  obtain ⟨c0, hc0⟩ : ∃ c, lmT s hd (a + 1) NC c ≠ 0 := by
    by_contra h; push_neg at h; exact hne (funext h)
  -- the Marshall sign is constant on the support
  have hconst : ∀ c, lmT s hd (a + 1) NC c ≠ 0 → lmSign A c = lmSign A c0 := by
    intro c hc
    obtain ⟨h1, h2⟩ := hsupp c hc
    obtain ⟨h1', h2'⟩ := hsupp c0 hc0
    unfold lmSign
    congr 1
    rcases hs with hs | hs
    · subst hs; omega
    · subst hs
      have e1 := Finset.sum_add_sum_compl A (fun x => (c x : ℕ))
      have e2 := Finset.sum_add_sum_compl A (fun x => (c0 x : ℕ))
      omega
  set σ := lmSign A c0
  have hσ : σ ^ 2 = 1 := lm_sign_sq A c0
  let v : LMCfg d → ℝ := fun c => σ * lmT s hd (a + 1) NC c
  have hv : ∀ c, 0 ≤ lmSign A c * v c := fun c => by
    by_cases hc : lmT s hd (a + 1) NC c = 0
    · simp [v, hc]
    · rw [hconst c hc]
      simp only [v]
      rw [← mul_assoc, ← sq, hσ, one_mul]
      exact lm_T_nonneg s hd (a + 1) NC c
  have hvs : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n + 1 := fun c hc =>
    (hsupp c (right_ne_zero_of_mul hc)).1
  have hvne : v ≠ 0 := fun h => by
    have := congrFun h c0
    simp only [v, Pi.zero_apply] at this
    exact mul_ne_zero (fun h' => by rw [h'] at hσ; norm_num at hσ) hc0 this
  have hpos := pair_pos A hψp hψs hv hvs hvne
  intro hz
  have h0 : lmT s hd a NC ⬝ᵥ (lmTotPlus d *ᵥ ψ) = 0 := by rw [hz, dotProduct_zero]
  rw [dotProduct_mulVec, ← mulVec_transpose, ← lm_totMinus_eq, hT'] at h0
  have : v ⬝ᵥ ψ = σ * (lmT s hd (a + 1) NC ⬝ᵥ ψ) := by
    simp only [v, dotProduct, Finset.mul_sum, mul_assoc]
  rw [this, h0, mul_zero] at hpos
  exact lt_irrefl _ hpos

/-- Form of `lm_spin_s_sector_order` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_sector_order (A : Finset V) {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHP : H * lmTotPlus d = lmTotPlus d * H) (hHZ : H * lmTotZ d = lmTotZ d * H) (hHM : LMMarshall A H) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    (∀ n : ℕ, n + 1 ≤ ns → lmGroundOf H (n + 1) < lmGroundOf H n) ∧
    (∀ n : ℕ, ns ≤ n → n + 1 ≤ ∑ x, (d x - 1) →
      lmGroundOf H n ≤ lmGroundOf H (n + 1)) := by
  intro ns
  have hd1 : ∀ x, 1 ≤ d x := fun x => by have := hd x; omega
  have htot := total_split (d := d) A
  constructor
  · intro n hn
    have hnA : n + 1 ≤ ∑ x ∈ A, (d x - 1) := le_trans hn (min_le_left _ _)
    have hnB : n + 1 ≤ ∑ x ∈ Aᶜ, (d x - 1) := le_trans hn (min_le_right _ _)
    obtain ⟨ψ, hψs, hψp, hψE, -⟩ := ground_data A hHS hHP hHZ hHM hd n (by omega)
    have hψne : ψ ≠ 0 := by
      obtain ⟨c0⟩ := lm_sector_nonempty (d := d) hd1 (n := n) (by omega)
      intro h
      have := hψp c0.1 c0.2
      rw [h, Pi.zero_apply, mul_zero] at this
      exact lt_irrefl _ this
    have hP0 : lmTotPlus d *ᵥ ψ = 0 :=
      lm_gen_highest_weight A hHS hHP hHZ hHM hd n (by omega) (by omega) hψs hψE
    -- `S⁺ S⁻ ψ = 2 (S - n) ψ`
    have hPM : lmTotPlus d *ᵥ (lmTotMinus d *ᵥ ψ) = (2 * (lmSpinMax d - n)) • ψ := by
      have h := lm_tot_plus_minus (d := d)
      have h' : lmTotPlus d * lmTotMinus d = lmTotMinus d * lmTotPlus d + (2 : ℝ) • lmTotZ d := by
        rw [sub_eq_iff_eq_add] at h
        rw [h, add_comm]
      rw [mulVec_mulVec, h', add_mulVec, ← mulVec_mulVec, hP0, mulVec_zero, zero_add,
        smul_mulVec, lm_totZ_of_supp hψs, smul_smul]
    have hgap : 0 < 2 * (lmSpinMax d - n) := by
      have h2 := lm_two_spinMax hd1
      have : ((2 * n + 2 : ℕ) : ℝ) ≤ ((∑ x, (d x - 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * n + 2 ≤ ∑ x, (d x - 1) by omega)
      push_cast at this h2
      linarith
    have hφne : lmTotMinus d *ᵥ ψ ≠ 0 := by
      intro h
      rw [h, mulVec_zero] at hPM
      exact hψne ((smul_eq_zero.mp hPM.symm).resolve_left hgap.ne')
    have hφs := lm_minus_supp hψs
    have hφE : H *ᵥ (lmTotMinus d *ᵥ ψ) =
        lmGroundOf H n • (lmTotMinus d *ᵥ ψ) := by
      rw [mulVec_mulVec, (lm_gen_commute_minus hHS hHP), ← mulVec_mulVec, hψE, mulVec_smul]
    have hle := lm_gen_ground_le hHS hφs hφne hφE
    refine lt_of_le_of_ne hle fun heq => ?_
    rw [← heq] at hφE
    have := lm_gen_highest_weight A hHS hHP hHZ hHM hd (n + 1) hnA hnB hφs hφE
    rw [this] at hPM
    exact hψne ((smul_eq_zero.mp hPM.symm).resolve_left hgap.ne')
  · intro n hn htop
    obtain ⟨ψ1, hψ1s, hψ1p, hψ1E, -⟩ := ground_data A hHS hHP hHZ hHM hd (n + 1) htop
    have hne : lmTotPlus d *ᵥ ψ1 ≠ 0 := by
      rcases le_total (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1)) with hle | hle
      · have hsc : ∑ x ∈ (Aᶜ)ᶜ, (d x - 1) ≤ n := by
          rw [compl_compl]; have : ns = ∑ x ∈ A, (d x - 1) := min_eq_left hle; omega
        exact raise_ne_zero A Aᶜ (Or.inr rfl) hd1 hsc htop hψ1p hψ1s
      · have hsc : ∑ x ∈ Aᶜ, (d x - 1) ≤ n := by
          have : ns = ∑ x ∈ Aᶜ, (d x - 1) := min_eq_right hle; omega
        exact raise_ne_zero A A (Or.inl rfl) hd1 hsc htop hψ1p hψ1s
    have hE : H *ᵥ (lmTotPlus d *ᵥ ψ1) =
        lmGroundOf H (n + 1) • (lmTotPlus d *ᵥ ψ1) := by
      rw [mulVec_mulVec, hHP, ← mulVec_mulVec, hψ1E, mulVec_smul]
    exact lm_gen_ground_le hHS (lm_plus_supp hψ1s) hne hE

/-- **Lieb–Mattis sector ordering for spin S.** -/
theorem lm_spin_s_sector_order (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    (∀ n : ℕ, n + 1 ≤ ns → lmGround (d := d) G A J (n + 1) < lmGround (d := d) G A J n) ∧
    (∀ n : ℕ, ns ≤ n → n + 1 ≤ ∑ x, (d x - 1) →
      lmGround (d := d) G A J n ≤ lmGround (d := d) G A J (n + 1)) := by
  exact lm_gen_sector_order A (lm_heisenberg_isSymm G A J) (lm_heisenberg_commute_plus G A J)
    (lm_heisenberg_commute_z G A J) (lm_heisenberg_marshall G hG A hAB J hJ hd) hd

/-- Form of `lm_spin_s_global_ground` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_global_ground (A : Finset V) {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHP : H * lmTotPlus d = lmTotPlus d * H) (hHZ : H * lmTotZ d = lmTotZ d * H) (hHM : LMMarshall A H) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    (∀ n : ℕ, n ≤ ∑ x, (d x - 1) → ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
      lmSecOf H n *ᵥ u = a • u → lmGroundOf H ns ≤ a) ∧
    (∀ n : ℕ, n < ns → ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
      lmSecOf H n *ᵥ u = a • u → lmGroundOf H ns < a) := by
  intro ns
  obtain ⟨hdown, hup⟩ := lm_gen_sector_order A hHS hHP hHZ hHM hd
  have htot : ns ≤ ∑ x, (d x - 1) := by
    rw [total_split (d := d) A]; exact le_trans (min_le_left _ _) (Nat.le_add_right _ _)
  -- below `n*`: strict decrease down to `n*`
  have hbelow : ∀ k n, n + k = ns → 0 < k →
      lmGroundOf H ns < lmGroundOf H n := by
    intro k
    induction k with
    | zero => intro n _ h; exact absurd h (lt_irrefl 0)
    | succ k ih =>
      intro n hnk _
      have hstep := hdown n (by omega)
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; rw [show n + 1 = ns by omega] at hstep; exact hstep
      · exact lt_trans (ih (n + 1) (by omega) hk) hstep
  -- above `n*`: no decrease
  have habove : ∀ k, ns + k ≤ ∑ x, (d x - 1) →
      lmGroundOf H ns ≤ lmGroundOf H (ns + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      exact le_trans (ih (by omega)) (hup (ns + k) (by omega) (by omega))
  have hEn : ∀ n, n ≤ ∑ x, (d x - 1) →
      lmGroundOf H ns ≤ lmGroundOf H n := by
    intro n hn
    rcases lt_or_ge n ns with h | h
    · exact (hbelow (ns - n) n (by omega) (by omega)).le
    · have := habove (n - ns) (by omega)
      rwa [show ns + (n - ns) = n by omega] at this
  have hev : ∀ n (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
      lmSecOf H n *ᵥ u = a • u → lmGroundOf H n ≤ a :=
    fun n u a hu hE => lm_gen_ground_le hHS (ext_supp u) (ext_ne_zero hu) (lm_gen_ext_eigen hHZ hE)
  refine ⟨fun n hn u a hu hE => le_trans (hEn n hn) (hev n u a hu hE),
    fun n hn u a hu hE => lt_of_lt_of_le (hbelow (ns - n) n (by omega) (by omega))
      (hev n u a hu hE)⟩

/-- **Lieb–Mattis global ground level for spin S.** Every eigenvalue of every magnetization
sector `n ≤ 2(S_A + S_B)` is at least the ground energy of the sector `n* = min(2S_A, 2S_B)`
(`S^z = |S_A - S_B|`), and strictly above it in every sector with `n < n*`
(`S^z > |S_A - S_B|`). -/
theorem lm_spin_s_global_ground (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    (∀ n : ℕ, n ≤ ∑ x, (d x - 1) → ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
      lmSectorHam (d := d) G A J n *ᵥ u = a • u → lmGround (d := d) G A J ns ≤ a) ∧
    (∀ n : ℕ, n < ns → ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
      lmSectorHam (d := d) G A J n *ᵥ u = a • u → lmGround (d := d) G A J ns < a) := by
  exact lm_gen_global_ground A (lm_heisenberg_isSymm G A J) (lm_heisenberg_commute_plus G A J)
    (lm_heisenberg_commute_z G A J) (lm_heisenberg_marshall G hG A hAB J hJ hd) hd

end

end Coelestis.CondensedMatter
