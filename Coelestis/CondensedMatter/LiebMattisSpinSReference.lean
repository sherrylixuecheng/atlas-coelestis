import Coelestis.CondensedMatter.LiebMattisSpinSMarshall

/-!
# CD-22 · Marshall-nonnegative highest-weight reference vectors for spin S

Theory: the reference states of the general-spin Lieb–Mattis argument (Lieb and Mattis, 1962).
For a bipartite lattice with sublattice spins `S_A = Σ_{x ∈ A} S_x` and `S_B = Σ_{x ∉ A} S_x`,
each magnetization sector with `n ≤ min(2 S_A, 2 S_B)` lowerings, that is
`S^z = S_A + S_B - n ≥ |S_A - S_B|`, contains a nonzero highest-weight vector (`S⁺ w = 0`)
whose components have the Marshall sign: `lmSign A c * w c ≥ 0`.

Setting: site dimensions `d x ≥ 1`; `Ω` is the configuration with every site at the top state.
The vector is `w = Σ_k (-1)^k β_k (S_A⁻)^k (S_B⁻)^(n-k) Ω` with
`β_{k+1} (k+1)(2S_A - k) = β_k (n-k)(2S_B - n + k + 1)`, `β_0 = 1`.

Proved:
* generic su(2) ladder identities on vectors (`lm_hw_z`, `lm_hw_p`, `lm_hw_ne_zero`): for
  `[P, M] = 2Z`, `[Z, M] = -M`, `PΩ = 0`, `ZΩ = λΩ`,
  `P M^(k+1) Ω = (k+1)(2λ - k) M^k Ω`, and `M^j Ω ≠ 0` for `j ≤ 2λ`;
* the sublattice operators `S_s^±`, `S_s^z` satisfy su(2) and operators on disjoint sets commute;
* `lm_reference_vector`: the reference vector above exists, with support in the sector.

Not covered: the use of these vectors for the sector ground states (next module).

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix Finset QM.ManyBody

namespace Coelestis.CondensedMatter

section generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Z M^k Ω = (λ - k) M^k Ω` when `[Z, M] = -M` and `ZΩ = λΩ`. -/
theorem lm_hw_z (Z M : Matrix ι ι ℝ) (hZM : Z * M - M * Z = -M) (Ω : ι → ℝ) (lam : ℝ)
    (hZ : Z *ᵥ Ω = lam • Ω) (k : ℕ) : Z *ᵥ (M ^ k *ᵥ Ω) = (lam - k) • (M ^ k *ᵥ Ω) := by
  have hZM' : Z * M = M * Z - M := by rw [sub_eq_add_neg, ← hZM]; abel
  induction k with
  | zero => simp [hZ]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, mulVec_mulVec _ Z M, hZM', sub_mulVec, ← mulVec_mulVec, ih,
      mulVec_smul, Nat.cast_succ]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- `P M^(k+1) Ω = (k+1)(2λ - k) M^k Ω` when `[P, M] = 2Z`, `[Z, M] = -M`, `PΩ = 0`,
`ZΩ = λΩ`. -/
theorem lm_hw_p (P M Z : Matrix ι ι ℝ) (hPM : P * M - M * P = (2 : ℝ) • Z)
    (hZM : Z * M - M * Z = -M) (Ω : ι → ℝ) (lam : ℝ) (hP : P *ᵥ Ω = 0)
    (hZ : Z *ᵥ Ω = lam • Ω) (k : ℕ) :
    P *ᵥ (M ^ (k + 1) *ᵥ Ω) = (((k : ℝ) + 1) * (2 * lam - k)) • (M ^ k *ᵥ Ω) := by
  have hPM' : P * M = M * P + (2 : ℝ) • Z := by rw [← hPM]; abel
  induction k with
  | zero =>
    rw [pow_one, mulVec_mulVec, hPM', add_mulVec, ← mulVec_mulVec, hP, mulVec_zero, zero_add,
      smul_mulVec, hZ, pow_zero, one_mulVec, smul_smul]
    norm_num
  | succ k ih =>
    rw [pow_succ' M (k + 1), ← mulVec_mulVec, mulVec_mulVec _ P M, hPM', add_mulVec,
      ← mulVec_mulVec, ih, mulVec_smul, mulVec_mulVec, ← pow_succ', smul_mulVec,
      lm_hw_z Z M hZM Ω lam hZ (k + 1), smul_smul, ← add_smul]
    congr 1
    push_cast
    ring

/-- `M^j Ω ≠ 0` for `j ≤ 2λ`. -/
theorem lm_hw_ne_zero (P M Z : Matrix ι ι ℝ) (hPM : P * M - M * P = (2 : ℝ) • Z)
    (hZM : Z * M - M * Z = -M) (Ω : ι → ℝ) (lam : ℝ) (hP : P *ᵥ Ω = 0)
    (hZ : Z *ᵥ Ω = lam • Ω) (hΩ : Ω ≠ 0) (j : ℕ) (hj : (j : ℝ) ≤ 2 * lam) :
    M ^ j *ᵥ Ω ≠ 0 := by
  induction j with
  | zero => rwa [pow_zero, one_mulVec]
  | succ j ih =>
    intro hz
    have h := lm_hw_p P M Z hPM hZM Ω lam hP hZ j
    rw [hz, mulVec_zero] at h
    push_cast at hj
    have hc : ((j : ℝ) + 1) * (2 * lam - j) ≠ 0 := by
      apply mul_ne_zero <;> · intro h'; linarith
    exact ih (by linarith) ((smul_eq_zero.mp h.symm).resolve_left hc)

end generic

section model
variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

variable (d) in
/-- Sublattice `S^z_s = Σ_{x ∈ s} S^z_x`. -/
noncomputable def lmSubZ (s : Finset V) : Matrix (LMCfg d) (LMCfg d) ℝ :=
  ∑ x ∈ s, lmSiteOp d x (spinZ (d x))

variable (d) in
/-- Sublattice `S⁺_s`. -/
noncomputable def lmSubPlus (s : Finset V) : Matrix (LMCfg d) (LMCfg d) ℝ :=
  ∑ x ∈ s, lmSiteOp d x (spinPlus (d x))

variable (d) in
/-- Sublattice `S⁻_s`. -/
noncomputable def lmSubMinus (s : Finset V) : Matrix (LMCfg d) (LMCfg d) ℝ :=
  ∑ x ∈ s, lmSiteOp d x (spinMinus (d x))

private lemma sum_commutator_on (s : Finset V) (F G : V → Matrix (LMCfg d) (LMCfg d) ℝ)
    (hFG : ∀ x y, x ≠ y → F x * G y = G y * F x) :
    (∑ x ∈ s, F x) * (∑ y ∈ s, G y) - (∑ y ∈ s, G y) * (∑ x ∈ s, F x) =
      ∑ x ∈ s, (F x * G x - G x * F x) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun y x => G y * F x),
    ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem x hx]
  intro y _ hyx
  rw [hFG x y (Ne.symm hyx), sub_self]

theorem lm_sub_plus_minus (s : Finset V) :
    lmSubPlus d s * lmSubMinus d s - lmSubMinus d s * lmSubPlus d s = (2 : ℝ) • lmSubZ d s := by
  unfold lmSubPlus lmSubMinus lmSubZ
  rw [sum_commutator_on _ _ _ (fun x y hxy => lm_siteOp_comm hxy _ _), Finset.smul_sum]
  apply sum_congr rfl
  intro x _
  rw [lm_siteOp_mul_same, lm_siteOp_mul_same, ← lm_siteOp_sub, spin_plus_minus_commutator,
    lm_siteOp_smul]

theorem lm_sub_z_minus (s : Finset V) :
    lmSubZ d s * lmSubMinus d s - lmSubMinus d s * lmSubZ d s = -lmSubMinus d s := by
  unfold lmSubMinus lmSubZ
  rw [sum_commutator_on _ _ _ (fun x y hxy => lm_siteOp_comm hxy _ _), ← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  rw [lm_siteOp_mul_same, lm_siteOp_mul_same, ← lm_siteOp_sub, spin_z_minus_commutator]
  ext c c'
  simp only [lmSiteOp, Matrix.neg_apply]
  split_ifs <;> simp

/-- Sums of site operators over disjoint sets commute. -/
theorem lm_sub_commute {s t : Finset V} (hst : Disjoint s t)
    (F : (x : V) → Matrix (Fin (d x)) (Fin (d x)) ℝ)
    (G : (x : V) → Matrix (Fin (d x)) (Fin (d x)) ℝ) :
    Commute (∑ x ∈ s, lmSiteOp d x (F x)) (∑ y ∈ t, lmSiteOp d y (G y)) :=
  Commute.sum_left _ _ _ fun x hx => Commute.sum_right _ _ _ fun y hy =>
    lm_siteOp_comm (fun h => Finset.disjoint_left.mp hst hx (by rw [h]; exact hy)) _ _

theorem lm_totPlus_split (A : Finset V) : lmTotPlus d = lmSubPlus d A + lmSubPlus d Aᶜ := by
  unfold lmTotPlus lmSubPlus
  rw [Finset.sum_add_sum_compl]

/-- The all-top configuration. -/
def lmTop (hd : ∀ x, 1 ≤ d x) : LMCfg d := fun x => ⟨0, hd x⟩

/-- Indicator vector of the all-top configuration. -/
noncomputable def lmOmega (hd : ∀ x, 1 ≤ d x) : LMCfg d → ℝ :=
  fun c => if c = lmTop hd then 1 else 0

private lemma siteOp_omega (hd : ∀ x, 1 ≤ d x) (x : V) (O : Matrix (Fin (d x)) (Fin (d x)) ℝ)
    (c : LMCfg d) : (lmSiteOp d x O *ᵥ lmOmega hd) c = lmSiteOp d x O c (lmTop hd) := by
  simp only [mulVec, dotProduct, lmOmega, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    mem_univ, if_true]

private lemma plus_omega (hd : ∀ x, 1 ≤ d x) (x : V) :
    lmSiteOp d x (spinPlus (d x)) *ᵥ lmOmega hd = 0 := by
  funext c
  rw [siteOp_omega]
  simp only [lmSiteOp, spinPlus, lmTop, Pi.zero_apply]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; simp at h2)

private lemma z_omega (hd : ∀ x, 1 ≤ d x) (x : V) :
    lmSiteOp d x (spinZ (d x)) *ᵥ lmOmega hd = ((((d x : ℝ) - 1) / 2)) • lmOmega hd := by
  funext c
  rw [siteOp_omega]
  simp only [lmSiteOp, Pi.smul_apply, smul_eq_mul, lmOmega]
  by_cases hc : c = lmTop hd
  · subst hc
    rw [if_pos (fun _ _ => rfl), if_pos rfl]
    simp [spinZ, lmTop]
  · rw [if_neg hc, mul_zero]
    split_ifs with hag
    · have hx : c x ≠ lmTop hd x := fun h => hc (funext fun z => by
        by_cases hz : z = x
        · subst hz; exact h
        · exact hag z hz)
      simp only [spinZ]
      exact diagonal_apply_ne _ hx
    · rfl

theorem lm_subPlus_omega (hd : ∀ x, 1 ≤ d x) (s : Finset V) :
    lmSubPlus d s *ᵥ lmOmega hd = 0 := by
  unfold lmSubPlus
  rw [sum_mulVec]
  exact sum_eq_zero fun x _ => plus_omega hd x

theorem lm_subZ_omega (hd : ∀ x, 1 ≤ d x) (s : Finset V) :
    lmSubZ d s *ᵥ lmOmega hd = (∑ x ∈ s, (((d x : ℝ) - 1) / 2)) • lmOmega hd := by
  unfold lmSubZ
  rw [sum_mulVec, Finset.sum_smul]
  exact sum_congr rfl fun x _ => z_omega hd x

theorem lm_omega_ne_zero (hd : ∀ x, 1 ≤ d x) : lmOmega hd ≠ 0 := by
  intro h
  have := congrFun h (lmTop hd)
  simp [lmOmega] at this

/-- Support and sublattice count of a vector: nonzero only on configurations with `a`
lowerings on `A` and `n` in total. -/
def LMSupp (A : Finset V) (a n : ℕ) (v : LMCfg d → ℝ) : Prop :=
  ∀ c, v c ≠ 0 → ∑ x ∈ A, (c x : ℕ) = a ∧ ∑ x, (c x : ℕ) = n

private lemma omega_supp (hd : ∀ x, 1 ≤ d x) (A : Finset V) : LMSupp A 0 0 (lmOmega hd) := by
  intro c hc
  have : c = lmTop hd := by by_contra h; simp [lmOmega, h] at hc
  subst this
  simp [lmTop]

private lemma minus_site_supp (A : Finset V) {a n : ℕ} {v : LMCfg d → ℝ} (hv : LMSupp A a n v)
    (x : V) :
    LMSupp A (a + if x ∈ A then 1 else 0) (n + 1) (lmSiteOp d x (spinMinus (d x)) *ᵥ v) := by
  intro c hc
  obtain ⟨c', -, hc'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hent : lmSiteOp d x (spinMinus (d x)) c c' ≠ 0 := left_ne_zero_of_mul hc'
  have hvc : v c' ≠ 0 := right_ne_zero_of_mul hc'
  obtain ⟨ha, hn⟩ := hv c' hvc
  unfold lmSiteOp at hent
  split_ifs at hent with hag
  swap
  · exact absurd rfl hent
  have hstep : (c' x : ℕ) + 1 = c x := by
    by_contra h
    exact hent (by simp only [spinMinus, transpose_apply, spinPlus]; rw [if_neg h])
  have hpt : ∀ z, (c z : ℕ) = c' z + if z = x then 1 else 0 := by
    intro z
    by_cases hz : z = x
    · subst hz; rw [if_pos rfl, hstep]
    · rw [if_neg hz, hag z hz, add_zero]
  constructor
  · rw [sum_congr rfl (fun z _ => hpt z), sum_add_distrib, sum_ite_eq', ha]
  · rw [sum_congr rfl (fun z _ => hpt z), sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), hn]

private lemma sum_supp {A : Finset V} {a n : ℕ} (s : Finset V) (f : V → LMCfg d → ℝ)
    (hf : ∀ x ∈ s, LMSupp A a n (f x)) : LMSupp A a n (∑ x ∈ s, f x) := by
  intro c hc
  rw [Finset.sum_apply] at hc
  obtain ⟨x, hx, hfx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  exact hf x hx c hfx

private lemma minusA_supp {A : Finset V} {a n : ℕ} {v : LMCfg d → ℝ} (hv : LMSupp A a n v) :
    LMSupp A (a + 1) (n + 1) (lmSubMinus d A *ᵥ v) := by
  unfold lmSubMinus
  rw [sum_mulVec]
  refine sum_supp _ _ fun x hx => ?_
  have := minus_site_supp A hv x
  rwa [if_pos hx] at this

private lemma minusB_supp {A : Finset V} {a n : ℕ} {v : LMCfg d → ℝ} (hv : LMSupp A a n v) :
    LMSupp A a (n + 1) (lmSubMinus d Aᶜ *ᵥ v) := by
  unfold lmSubMinus
  rw [sum_mulVec]
  refine sum_supp _ _ fun x hx => ?_
  have := minus_site_supp A hv x
  rwa [if_neg (Finset.mem_compl.mp hx), add_zero] at this

private lemma minus_nonneg (s : Finset V) {v : LMCfg d → ℝ} (hv : ∀ c, 0 ≤ v c) (c : LMCfg d) :
    0 ≤ (lmSubMinus d s *ᵥ v) c := by
  unfold lmSubMinus
  rw [sum_mulVec, Finset.sum_apply]
  refine sum_nonneg fun x _ => sum_nonneg fun c' _ => mul_nonneg ?_ (hv c')
  simp only [lmSiteOp]
  split_ifs
  · simp only [spinMinus, transpose_apply, spinPlus]
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_refl _
  · exact le_refl _

private lemma pow_supp_nonneg (s : Finset V) (k : ℕ) {v : LMCfg d → ℝ} (hv : ∀ c, 0 ≤ v c)
    (c : LMCfg d) : 0 ≤ (lmSubMinus d s ^ k *ᵥ v) c := by
  induction k generalizing c with
  | zero => rw [pow_zero, one_mulVec]; exact hv c
  | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact minus_nonneg s ih c

/-- The vectors `T k j = (S_A⁻)^k (S_B⁻)^j Ω`. -/
noncomputable def lmT (A : Finset V) (hd : ∀ x, 1 ≤ d x) (k j : ℕ) : LMCfg d → ℝ :=
  lmSubMinus d A ^ k *ᵥ (lmSubMinus d Aᶜ ^ j *ᵥ lmOmega hd)

theorem lm_T_supp (A : Finset V) (hd : ∀ x, 1 ≤ d x) (k j : ℕ) :
    LMSupp A k (k + j) (lmT A hd k j) := by
  unfold lmT
  have hB : ∀ j, LMSupp A 0 j (lmSubMinus d Aᶜ ^ j *ᵥ lmOmega hd) := by
    intro j
    induction j with
    | zero => rw [pow_zero, one_mulVec]; exact omega_supp hd A
    | succ j ih => rw [pow_succ', ← mulVec_mulVec]; exact minusB_supp ih
  induction k with
  | zero => rw [pow_zero, one_mulVec, zero_add]; exact hB j
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, show k + 1 + j = k + j + 1 by omega]
    exact minusA_supp ih

theorem lm_T_nonneg (A : Finset V) (hd : ∀ x, 1 ≤ d x) (k j : ℕ) (c : LMCfg d) :
    0 ≤ lmT A hd k j c := by
  unfold lmT
  refine pow_supp_nonneg A k (fun c => pow_supp_nonneg Aᶜ j (fun c => ?_) c) c
  unfold lmOmega; split_ifs <;> norm_num

/-- Sublattice `2 S_s` as a real number. -/
private lemma two_lam (hd : ∀ x, 1 ≤ d x) (s : Finset V) :
    2 * ∑ x ∈ s, (((d x : ℝ) - 1) / 2) = ((∑ x ∈ s, (d x - 1) : ℕ) : ℝ) := by
  rw [Finset.mul_sum, Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Nat.cast_sub (hd x)]
  push_cast
  ring

private lemma plusA_T (A : Finset V) (hd : ∀ x, 1 ≤ d x) (k j : ℕ) :
    lmSubPlus d A *ᵥ lmT A hd (k + 1) j =
      (((k : ℝ) + 1) * (((∑ x ∈ A, (d x - 1) : ℕ) : ℝ) - k)) • lmT A hd k j := by
  unfold lmT
  have hcP : Commute (lmSubPlus d A) (lmSubMinus d Aᶜ ^ j) :=
    (lm_sub_commute disjoint_compl_right _ _).pow_right j
  have hcZ : Commute (lmSubZ d A) (lmSubMinus d Aᶜ ^ j) :=
    (lm_sub_commute disjoint_compl_right _ _).pow_right j
  have hP : lmSubPlus d A *ᵥ (lmSubMinus d Aᶜ ^ j *ᵥ lmOmega hd) = 0 := by
    rw [mulVec_mulVec, hcP.eq, ← mulVec_mulVec, lm_subPlus_omega, mulVec_zero]
  have hZ : lmSubZ d A *ᵥ (lmSubMinus d Aᶜ ^ j *ᵥ lmOmega hd) =
      (∑ x ∈ A, (((d x : ℝ) - 1) / 2)) • (lmSubMinus d Aᶜ ^ j *ᵥ lmOmega hd) := by
    rw [mulVec_mulVec, hcZ.eq, ← mulVec_mulVec, lm_subZ_omega, mulVec_smul]
  rw [lm_hw_p _ _ _ (lm_sub_plus_minus A) (lm_sub_z_minus A) _ _ hP hZ k, two_lam hd]

private lemma plusA_T_zero (A : Finset V) (hd : ∀ x, 1 ≤ d x) (j : ℕ) :
    lmSubPlus d A *ᵥ lmT A hd 0 j = 0 := by
  unfold lmT
  have hcP : Commute (lmSubPlus d A) (lmSubMinus d Aᶜ ^ j) :=
    (lm_sub_commute disjoint_compl_right _ _).pow_right j
  rw [pow_zero, one_mulVec, mulVec_mulVec, hcP.eq, ← mulVec_mulVec, lm_subPlus_omega,
    mulVec_zero]

private lemma plusB_T (A : Finset V) (hd : ∀ x, 1 ≤ d x) (k j : ℕ) :
    lmSubPlus d Aᶜ *ᵥ lmT A hd k (j + 1) =
      (((j : ℝ) + 1) * (((∑ x ∈ Aᶜ, (d x - 1) : ℕ) : ℝ) - j)) • lmT A hd k j := by
  unfold lmT
  have hcP : Commute (lmSubPlus d Aᶜ) (lmSubMinus d A ^ k) :=
    (lm_sub_commute disjoint_compl_left _ _).pow_right k
  rw [mulVec_mulVec, hcP.eq, ← mulVec_mulVec,
    lm_hw_p _ _ _ (lm_sub_plus_minus Aᶜ) (lm_sub_z_minus Aᶜ) _ _ (lm_subPlus_omega hd Aᶜ)
      (lm_subZ_omega hd Aᶜ) j, mulVec_smul, two_lam hd]

private lemma plusB_T_zero (A : Finset V) (hd : ∀ x, 1 ≤ d x) (k : ℕ) :
    lmSubPlus d Aᶜ *ᵥ lmT A hd k 0 = 0 := by
  unfold lmT
  have hcP : Commute (lmSubPlus d Aᶜ) (lmSubMinus d A ^ k) :=
    (lm_sub_commute disjoint_compl_left _ _).pow_right k
  rw [pow_zero, one_mulVec, mulVec_mulVec, hcP.eq, ← mulVec_mulVec, lm_subPlus_omega,
    mulVec_zero]

private lemma hw_general (A : Finset V) (hd : ∀ x, 1 ≤ d x) (n : ℕ) (f : ℕ → ℝ)
    (hcoef : ∀ k, k + 1 ≤ n →
      f (k + 1) * (((k : ℝ) + 1) * (((∑ x ∈ A, (d x - 1) : ℕ) : ℝ) - k)) +
        f k * ((((n - 1 - k : ℕ) : ℝ) + 1) *
          (((∑ x ∈ Aᶜ, (d x - 1) : ℕ) : ℝ) - ((n - 1 - k : ℕ) : ℝ))) = 0) :
    lmTotPlus d *ᵥ (∑ k ∈ range (n + 1), f k • lmT A hd k (n - k)) = 0 := by
  rw [lm_totPlus_split A, add_mulVec, mulVec_sum, mulVec_sum]
  simp only [mulVec_smul]
  cases n with
  | zero => simp [plusA_T_zero, plusB_T_zero]
  | succ m =>
    rw [sum_range_succ' _ (m + 1), sum_range_succ _ (m + 1)]
    beta_reduce
    rw [Nat.sub_zero, Nat.sub_self, plusA_T_zero, plusB_T_zero, smul_zero, smul_zero, add_zero,
      add_zero, ← sum_add_distrib]
    refine sum_eq_zero fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [show m + 1 - (k + 1) = m - k by omega, show m + 1 - k = m - k + 1 by omega,
      plusA_T, plusB_T, smul_smul, smul_smul, ← add_smul]
    have h := hcoef k (by omega)
    rw [show m + 1 - 1 - k = m - k by omega] at h
    rw [h, zero_smul]

/-- **Marshall-nonnegative highest-weight reference vectors.** For
`n ≤ min(2 S_A, 2 S_B)` there is a nonzero vector supported on the sector with `n` lowerings,
annihilated by the total `S⁺`, whose components have the Marshall sign. -/
theorem lm_reference_vector (A : Finset V) (hd : ∀ x, 1 ≤ d x) (n : ℕ)
    (hnA : n ≤ ∑ x ∈ A, (d x - 1)) (hnB : n ≤ ∑ x ∈ Aᶜ, (d x - 1)) :
    ∃ w : LMCfg d → ℝ, lmTotPlus d *ᵥ w = 0 ∧ (∀ c, w c ≠ 0 → ∑ x, (c x : ℕ) = n) ∧
      (∀ c, 0 ≤ lmSign A c * w c) ∧ w ≠ 0 := by
  set NA : ℝ := ((∑ x ∈ A, (d x - 1) : ℕ) : ℝ) with hNA
  set NB : ℝ := ((∑ x ∈ Aᶜ, (d x - 1) : ℕ) : ℝ) with hNB
  have hnA' : (n : ℝ) ≤ NA := by rw [hNA]; exact_mod_cast hnA
  have hnB' : (n : ℝ) ≤ NB := by rw [hNB]; exact_mod_cast hnB
  let ρ : ℕ → ℝ := fun i => ((n : ℝ) - i) * (NB - n + i + 1) / (((i : ℝ) + 1) * (NA - i))
  let β : ℕ → ℝ := fun k => ∏ i ∈ range k, ρ i
  have hβ0 : β 0 = 1 := by simp [β]
  have hβs : ∀ k, β (k + 1) = β k * ρ k := fun k => prod_range_succ _ _
  have hβnn : ∀ k, k ≤ n → 0 ≤ β k := by
    intro k hk
    refine prod_nonneg fun i hi => ?_
    have hi' : i < n := lt_of_lt_of_le (mem_range.mp hi) hk
    have hi'' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi'
    apply div_nonneg
    · apply mul_nonneg <;> linarith
    · apply mul_nonneg <;> linarith
  let f : ℕ → ℝ := fun k => (-1) ^ k * β k
  let w : LMCfg d → ℝ := ∑ k ∈ range (n + 1), f k • lmT A hd k (n - k)
  have hTs : ∀ k ∈ range (n + 1), LMSupp A k n (lmT A hd k (n - k)) := by
    intro k hk
    have := lm_T_supp A hd k (n - k)
    rwa [show k + (n - k) = n by have := mem_range.mp hk; omega] at this
  -- Marshall sign of each term
  have hsignT : ∀ k ∈ range (n + 1), ∀ c,
      lmSign A c * lmT A hd k (n - k) c = (-1) ^ k * lmT A hd k (n - k) c := by
    intro k hk c
    by_cases hc : lmT A hd k (n - k) c = 0
    · rw [hc, mul_zero, mul_zero]
    · rw [lmSign, ((hTs k hk) c hc).1]
  have hεw : ∀ c, lmSign A c * w c = ∑ k ∈ range (n + 1), β k * lmT A hd k (n - k) c := by
    intro c
    simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have h := hsignT k hk c
    calc lmSign A c * (f k * lmT A hd k (n - k) c)
        = f k * (lmSign A c * lmT A hd k (n - k) c) := by ring
      _ = β k * lmT A hd k (n - k) c := by
        have hsq : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [h]; simp only [f]
        linear_combination (β k * lmT A hd k (n - k) c) * hsq
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · -- highest weight
    refine hw_general A hd n f fun k hk => ?_
    have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hden1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hden2 : NA - k ≠ 0 := by intro h; linarith
    have hsub : ((n - 1 - k : ℕ) : ℝ) = n - 1 - k := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub, ← hNA, ← hNB]
    simp only [f, hβs, ρ]
    field_simp
    ring
  · intro c hc
    simp only [w, Finset.sum_apply] at hc
    obtain ⟨k, hk, hkc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    rw [Pi.smul_apply, smul_eq_mul] at hkc
    exact ((hTs k hk) c (right_ne_zero_of_mul hkc)).2
  · intro c
    rw [hεw c]
    exact sum_nonneg fun k hk => mul_nonneg (hβnn k (by have := mem_range.mp hk; omega))
      (lm_T_nonneg A hd k (n - k) c)
  · intro hw
    have hT0 : lmT A hd 0 n ≠ 0 := by
      unfold lmT
      rw [pow_zero, one_mulVec]
      refine lm_hw_ne_zero _ _ _ (lm_sub_plus_minus Aᶜ) (lm_sub_z_minus Aᶜ) _ _
        (lm_subPlus_omega hd Aᶜ) (lm_subZ_omega hd Aᶜ) (lm_omega_ne_zero hd) n ?_
      rw [two_lam hd]
      exact hnB'
    apply hT0
    funext c
    have h0 : lmSign A c * w c = 0 := by rw [hw, Pi.zero_apply, mul_zero]
    rw [hεw c] at h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k hk => mul_nonneg
      (hβnn k (by have := mem_range.mp hk; omega)) (lm_T_nonneg A hd k (n - k) c))).mp h0 0
      (mem_range.mpr (by omega))
    rw [hβ0, one_mul, Nat.sub_zero] at hall
    exact hall

theorem lm_totMinus_split (s : Finset V) : lmTotMinus d = lmSubMinus d s + lmSubMinus d sᶜ := by
  unfold lmTotMinus lmSubMinus
  rw [Finset.sum_add_sum_compl]

/-- Lowering on the first set raises the first index of `T`. -/
theorem lm_subMinus_T (A : Finset V) (hd : ∀ x, 1 ≤ d x) (a b : ℕ) :
    lmSubMinus d A *ᵥ lmT A hd a b = lmT A hd (a + 1) b := by
  unfold lmT
  rw [mulVec_mulVec, ← pow_succ']

/-- `T a (2 S_B)` has every site of the complement at the bottom, so lowering there kills it. -/
theorem lm_T_full (A : Finset V) (hd : ∀ x, 1 ≤ d x) (a : ℕ) :
    lmSubMinus d Aᶜ *ᵥ lmT A hd a (∑ x ∈ Aᶜ, (d x - 1)) = 0 := by
  have hcomm : Commute (lmSubMinus d Aᶜ) (lmSubMinus d A ^ a) :=
    (lm_sub_commute disjoint_compl_left _ _).pow_right a
  have hT : lmSubMinus d Aᶜ *ᵥ lmT A hd a (∑ x ∈ Aᶜ, (d x - 1)) =
      lmT A hd a (∑ x ∈ Aᶜ, (d x - 1) + 1) := by
    unfold lmT
    rw [mulVec_mulVec, hcomm.eq, ← mulVec_mulVec, mulVec_mulVec _ (lmSubMinus d Aᶜ), ← pow_succ']
  rw [hT]
  funext c
  by_contra hc
  obtain ⟨h1, h2⟩ := lm_T_supp A hd a (∑ x ∈ Aᶜ, (d x - 1) + 1) c hc
  have hsplit := Finset.sum_add_sum_compl A (fun x => (c x : ℕ))
  have hle : ∑ x ∈ Aᶜ, (c x : ℕ) ≤ ∑ x ∈ Aᶜ, (d x - 1) :=
    sum_le_sum fun x _ => by have := (c x).2; omega
  omega

private lemma omegaB_facts (A : Finset V) (hd : ∀ x, 1 ≤ d x) (j : ℕ) :
    lmSubPlus d A *ᵥ (lmSubMinus d Aᶜ ^ j *ᵥ lmOmega hd) = 0 ∧
      lmSubZ d A *ᵥ (lmSubMinus d Aᶜ ^ j *ᵥ lmOmega hd) =
        (∑ x ∈ A, (((d x : ℝ) - 1) / 2)) • (lmSubMinus d Aᶜ ^ j *ᵥ lmOmega hd) := by
  have hcP : Commute (lmSubPlus d A) (lmSubMinus d Aᶜ ^ j) :=
    (lm_sub_commute disjoint_compl_right _ _).pow_right j
  have hcZ : Commute (lmSubZ d A) (lmSubMinus d Aᶜ ^ j) :=
    (lm_sub_commute disjoint_compl_right _ _).pow_right j
  constructor
  · rw [mulVec_mulVec, hcP.eq, ← mulVec_mulVec, lm_subPlus_omega, mulVec_zero]
  · rw [mulVec_mulVec, hcZ.eq, ← mulVec_mulVec, lm_subZ_omega, mulVec_smul]

/-- `T a b ≠ 0` for `a ≤ 2 S_A`, `b ≤ 2 S_B`. -/
theorem lm_T_ne_zero (A : Finset V) (hd : ∀ x, 1 ≤ d x) (a b : ℕ)
    (ha : a ≤ ∑ x ∈ A, (d x - 1)) (hb : b ≤ ∑ x ∈ Aᶜ, (d x - 1)) : lmT A hd a b ≠ 0 := by
  have hB : lmSubMinus d Aᶜ ^ b *ᵥ lmOmega hd ≠ 0 :=
    lm_hw_ne_zero _ _ _ (lm_sub_plus_minus Aᶜ) (lm_sub_z_minus Aᶜ) _ _ (lm_subPlus_omega hd Aᶜ)
      (lm_subZ_omega hd Aᶜ) (lm_omega_ne_zero hd) b (by rw [two_lam hd]; exact_mod_cast hb)
  obtain ⟨hP, hZ⟩ := omegaB_facts A hd b
  exact lm_hw_ne_zero _ _ _ (lm_sub_plus_minus A) (lm_sub_z_minus A) _ _ hP hZ hB a
    (by rw [two_lam hd]; exact_mod_cast ha)

end model

end Coelestis.CondensedMatter
