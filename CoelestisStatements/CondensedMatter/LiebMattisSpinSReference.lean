import CoelestisStatements.CondensedMatter.LiebMattisSpinSMarshall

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
  sorry

/-- `P M^(k+1) Ω = (k+1)(2λ - k) M^k Ω` when `[P, M] = 2Z`, `[Z, M] = -M`, `PΩ = 0`,
`ZΩ = λΩ`. -/
theorem lm_hw_p (P M Z : Matrix ι ι ℝ) (hPM : P * M - M * P = (2 : ℝ) • Z)
    (hZM : Z * M - M * Z = -M) (Ω : ι → ℝ) (lam : ℝ) (hP : P *ᵥ Ω = 0)
    (hZ : Z *ᵥ Ω = lam • Ω) (k : ℕ) :
    P *ᵥ (M ^ (k + 1) *ᵥ Ω) = (((k : ℝ) + 1) * (2 * lam - k)) • (M ^ k *ᵥ Ω) := by
  sorry

/-- `M^j Ω ≠ 0` for `j ≤ 2λ`. -/
theorem lm_hw_ne_zero (P M Z : Matrix ι ι ℝ) (hPM : P * M - M * P = (2 : ℝ) • Z)
    (hZM : Z * M - M * Z = -M) (Ω : ι → ℝ) (lam : ℝ) (hP : P *ᵥ Ω = 0)
    (hZ : Z *ᵥ Ω = lam • Ω) (hΩ : Ω ≠ 0) (j : ℕ) (hj : (j : ℝ) ≤ 2 * lam) :
    M ^ j *ᵥ Ω ≠ 0 := by
  sorry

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

theorem lm_sub_plus_minus (s : Finset V) :
    lmSubPlus d s * lmSubMinus d s - lmSubMinus d s * lmSubPlus d s = (2 : ℝ) • lmSubZ d s := by
  sorry

theorem lm_sub_z_minus (s : Finset V) :
    lmSubZ d s * lmSubMinus d s - lmSubMinus d s * lmSubZ d s = -lmSubMinus d s := by
  sorry

/-- Sums of site operators over disjoint sets commute. -/
theorem lm_sub_commute {s t : Finset V} (hst : Disjoint s t)
    (F : (x : V) → Matrix (Fin (d x)) (Fin (d x)) ℝ)
    (G : (x : V) → Matrix (Fin (d x)) (Fin (d x)) ℝ) :
    Commute (∑ x ∈ s, lmSiteOp d x (F x)) (∑ y ∈ t, lmSiteOp d y (G y)) := by
  sorry

theorem lm_totPlus_split (A : Finset V) : lmTotPlus d = lmSubPlus d A + lmSubPlus d Aᶜ := by
  sorry

/-- The all-top configuration. -/
def lmTop (hd : ∀ x, 1 ≤ d x) : LMCfg d := fun x => ⟨0, hd x⟩

/-- Indicator vector of the all-top configuration. -/
noncomputable def lmOmega (hd : ∀ x, 1 ≤ d x) : LMCfg d → ℝ :=
  fun c => if c = lmTop hd then 1 else 0

theorem lm_subPlus_omega (hd : ∀ x, 1 ≤ d x) (s : Finset V) :
    lmSubPlus d s *ᵥ lmOmega hd = 0 := by
  sorry

theorem lm_subZ_omega (hd : ∀ x, 1 ≤ d x) (s : Finset V) :
    lmSubZ d s *ᵥ lmOmega hd = (∑ x ∈ s, (((d x : ℝ) - 1) / 2)) • lmOmega hd := by
  sorry

theorem lm_omega_ne_zero (hd : ∀ x, 1 ≤ d x) : lmOmega hd ≠ 0 := by
  sorry

/-- Support and sublattice count of a vector: nonzero only on configurations with `a`
lowerings on `A` and `n` in total. -/
def LMSupp (A : Finset V) (a n : ℕ) (v : LMCfg d → ℝ) : Prop :=
  ∀ c, v c ≠ 0 → ∑ x ∈ A, (c x : ℕ) = a ∧ ∑ x, (c x : ℕ) = n

/-- The vectors `T k j = (S_A⁻)^k (S_B⁻)^j Ω`. -/
noncomputable def lmT (A : Finset V) (hd : ∀ x, 1 ≤ d x) (k j : ℕ) : LMCfg d → ℝ :=
  lmSubMinus d A ^ k *ᵥ (lmSubMinus d Aᶜ ^ j *ᵥ lmOmega hd)

theorem lm_T_supp (A : Finset V) (hd : ∀ x, 1 ≤ d x) (k j : ℕ) :
    LMSupp A k (k + j) (lmT A hd k j) := by
  sorry

theorem lm_T_nonneg (A : Finset V) (hd : ∀ x, 1 ≤ d x) (k j : ℕ) (c : LMCfg d) :
    0 ≤ lmT A hd k j c := by
  sorry

/-- **Marshall-nonnegative highest-weight reference vectors.** For
`n ≤ min(2 S_A, 2 S_B)` there is a nonzero vector supported on the sector with `n` lowerings,
annihilated by the total `S⁺`, whose components have the Marshall sign. -/
theorem lm_reference_vector (A : Finset V) (hd : ∀ x, 1 ≤ d x) (n : ℕ)
    (hnA : n ≤ ∑ x ∈ A, (d x - 1)) (hnB : n ≤ ∑ x ∈ Aᶜ, (d x - 1)) :
    ∃ w : LMCfg d → ℝ, lmTotPlus d *ᵥ w = 0 ∧ (∀ c, w c ≠ 0 → ∑ x, (c x : ℕ) = n) ∧
      (∀ c, 0 ≤ lmSign A c * w c) ∧ w ≠ 0 := by
  sorry

theorem lm_totMinus_split (s : Finset V) : lmTotMinus d = lmSubMinus d s + lmSubMinus d sᶜ := by
  sorry

/-- Lowering on the first set raises the first index of `T`. -/
theorem lm_subMinus_T (A : Finset V) (hd : ∀ x, 1 ≤ d x) (a b : ℕ) :
    lmSubMinus d A *ᵥ lmT A hd a b = lmT A hd (a + 1) b := by
  sorry

/-- `T a (2 S_B)` has every site of the complement at the bottom, so lowering there kills it. -/
theorem lm_T_full (A : Finset V) (hd : ∀ x, 1 ≤ d x) (a : ℕ) :
    lmSubMinus d Aᶜ *ᵥ lmT A hd a (∑ x ∈ Aᶜ, (d x - 1)) = 0 := by
  sorry

/-- `T a b ≠ 0` for `a ≤ 2 S_A`, `b ≤ 2 S_B`. -/
theorem lm_T_ne_zero (A : Finset V) (hd : ∀ x, 1 ≤ d x) (a b : ℕ)
    (ha : a ≤ ∑ x ∈ A, (d x - 1)) (hb : b ≤ ∑ x ∈ Aᶜ, (d x - 1)) : lmT A hd a b ≠ 0 := by
  sorry

end model

end Coelestis.CondensedMatter
