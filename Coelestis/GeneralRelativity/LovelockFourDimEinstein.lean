import Coelestis.GeneralRelativity.LovelockNormalSliceReconstruction
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# GR-15 · Lovelock's theorem on the normal slice in four dimensions

**Theory.** Lovelock's theorem (Navarro–Navarro, *Lovelock's theorem revisited*,
arXiv:1005.2386, Theorem 2.6): the Lovelock tensors `L_0, …, L_p`, `p = ⌊(n−1)/2⌋`,
are a basis of the second-order natural, symmetric, divergence-free `(0,2)`-tensors;
in four dimensions `p = 1`, `L_0` is the (dual) metric and `L_1` the Einstein tensor,
so such a tensor is `α G + Λ g`. The invariant-theory input there is their Lemma 2.2
(the main theorem of invariant theory for the orthogonal group); here it is replaced,
for the linear part in four dimensions, by a direct argument. Round 6
(`LovelockNormalSliceReconstruction`, GR-15.20) proved that on the slice of jets
`(δ, 0, Q)` such a tensor is affine in the curvature:
`A_ij(δ,0,Q) = A_ij(flat) + DA_ij(flat)·(0, 0, N(R(Q)))`.

**Added hypothesis.** Naturality is covariance under every coordinate change. Rounds
4–6 used only the cubic changes `x = y + ⅙ c(y,y,y)`. This module adds the linear
changes `x = L y` with `Lᵀ L = 1` (those fixing the flat jet), as the explicit
hypothesis `hNatLin`: the `(0,2)` transformation law
`A_ij(L^* J) = ∑ L_ki L_lj A_kl(J)`, where `lovelockLinearJet L J` is the jet of the
pulled-back metric (each derivative index transforms with `L`; a linear map has no
higher derivatives). It is part of naturality, not a new physical assumption.

**Results.**
* GR-15.21 `lovelock_invariant_two_tensor`: an `O(n)`-invariant `(0,2)`-array is `Λ δ`
  (any finite index type; reflections and transpositions suffice).
* GR-15.22 `lovelock_riemannJet_normalJet`: the curvature of the normal jet `N(R)` of an
  algebraic curvature tensor is `R`.
* GR-15.23 `lovelock_curvature_classification`: in four dimensions a linear,
  `O(4)`-equivariant map on algebraic curvature tensors with values in `(0,2)`-arrays
  is `α Ric + β Scal δ`. Proof: averaging over coordinate reflections and a
  transposition projects a curvature tensor, for the components `01` and `00`, onto
  explicit tensors (finite component check); permutations reach every component;
  one rotation with rational entries `(3/5, 4/5)` ties the off-diagonal coefficient
  to the diagonal ones.
* `lovelock_linearJet_polyJet`: orthogonal linear changes map the normal
  slice to itself, `(δ, 0, Q) ↦ (δ, 0, L^*Q)`.
* GR-15.24 `lovelock_flat_eq_cosmological`: `A(flat) = Λ δ`.
* GR-15.25 `lovelock_four_dim_ricci_scalar`: on the normal slice in four dimensions
  `A = Λ δ + α Ric(R(Q)) + β Scal(R(Q)) δ`.
* GR-15.26 `lovelock_four_dim_einstein`: the divergence condition along the cubic
  metric `g_00 = 1 + x_1³/6` gives `β = −α/2`, so `A = Λ δ + α G(R(Q))`.

**Assumptions and what is not covered.** Everything is on the slice `g = δ`, `∂g = 0`,
`Q` symmetric in `ab` and `ef`. Reaching a general jet needs naturality under
quadratic changes (`∂g`) and under general linear changes (`g`), not formalized; so
`A = α G + Λ g` is proved on the normal slice only. The curvature sign convention is
that of `lovelockRiemannJet`: `R_abcd = ½(g_ad,bc + g_bc,ad − g_ac,bd − g_bd,ac)`,
`Ric_bd = ∑_a R_abad` (for the probe metric `g_00 = 1 + ½ x_1²` this gives
`Scal = −1`). The invariant theory is proved for `n = 4` only (GR-15.21 for every `n`).
Catalogue: GR-15.
-/

set_option autoImplicit false

open scoped Matrix ContDiff

namespace Coelestis.GeneralRelativity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### contract defs -/

/-- Pull-back of a `(0,2)`-array by the linear change `x = L y`: `∑ L_ki L_lj S_kl`. -/
noncomputable def lovelockPull2 (L : Matrix ι ι ℝ) (S : ι → ι → ℝ) (i j : ι) : ℝ :=
  ∑ k, ∑ l, L k i * L l j * S k l

/-- Pull-back of a 4-index array by `x = L y`: `∑ L_pa L_qb L_rc L_sd X_pqrs`. -/
noncomputable def lovelockPull4 (L : Matrix ι ι ℝ) (X : ι → ι → ι → ι → ℝ) (a b c d : ι) : ℝ :=
  ∑ p, ∑ q, ∑ r, ∑ s, L p a * L q b * L r c * L s d * X p q r s

/-- Algebraic curvature tensor: antisymmetric in each pair, pair-symmetric, first Bianchi identity. -/
def LovelockCurvatureTensor (R : ι → ι → ι → ι → ℝ) : Prop :=
  (∀ a b c d, R b a c d = -R a b c d) ∧ (∀ a b c d, R a b d c = -R a b c d) ∧
    (∀ a b c d, R c d a b = R a b c d) ∧ (∀ a b c d, R a b c d + R a c d b + R a d b c = 0)

/-- Ricci contraction `Ric_bd = ∑_a R_abad`. -/
noncomputable def lovelockRicci (R : ι → ι → ι → ι → ℝ) (b d : ι) : ℝ := ∑ a, R a b a d

/-- Scalar curvature `∑_b Ric_bb`. -/
noncomputable def lovelockScalar (R : ι → ι → ι → ι → ℝ) : ℝ := ∑ b, lovelockRicci R b b

/-- Einstein tensor `Ric_ij − ½ Scal δ_ij` (at a point where `g = δ`). -/
noncomputable def lovelockEinstein (R : ι → ι → ι → ι → ℝ) (i j : ι) : ℝ :=
  lovelockRicci R i j - 1 / 2 * lovelockScalar R * (if i = j then 1 else 0)

/-- Pull-back of a 3-index array by `x = L y`. -/
noncomputable def lovelockPull3 (L : Matrix ι ι ℝ) (S : ι → ι → ι → ℝ) (a b e : ι) : ℝ :=
  ∑ c, ∑ d, ∑ k, L c a * L d b * L k e * S c d k

/-- The second-order jet at the origin of the metric pulled back by `x = L y`: every
index of `g_ab`, `g_{ab,e}`, `g_{ab,ef}` transforms with `L`. -/
noncomputable def lovelockLinearJet (L : Matrix ι ι ℝ) (J : LovelockJet ι) : LovelockJet ι :=
  (lovelockPull2 L J.1, lovelockPull3 L J.2.1, lovelockPull4 L J.2.2)

/-! ### proof-only -/

/-- Diagonal sign matrix / permutation matrix. -/
noncomputable def lovelockPermMat (σ : Equiv.Perm ι) : Matrix ι ι ℝ :=
  fun p a => if p = σ a then 1 else 0

theorem lovelockPermMat_orth (σ : Equiv.Perm ι) :
    (lovelockPermMat σ)ᵀ * lovelockPermMat σ = 1 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [lovelockPermMat, Matrix.mul_apply]
  · simp [lovelockPermMat, Matrix.mul_apply, h, Ne.symm h]

theorem lovelock_diag_orth (w : ι → ℝ) (hw : ∀ a, w a * w a = 1) :
    (Matrix.diagonal w)ᵀ * Matrix.diagonal w = 1 := by
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext a b
  simp [Matrix.diagonal_apply, Matrix.one_apply, hw]

theorem lovelockPull2_perm (σ : Equiv.Perm ι) (S : ι → ι → ℝ) (i j : ι) :
    lovelockPull2 (lovelockPermMat σ) S i j = S (σ i) (σ j) := by
  simp [lovelockPull2, lovelockPermMat, ite_mul, Finset.sum_ite_eq']

theorem lovelockPull2_diag (w : ι → ℝ) (S : ι → ι → ℝ) (i j : ι) :
    lovelockPull2 (Matrix.diagonal w) S i j = w i * w j * S i j := by
  simp [lovelockPull2, Matrix.diagonal_apply, ite_mul, Finset.sum_ite_eq']

theorem lovelockPull4_perm (σ : Equiv.Perm ι) (X : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    lovelockPull4 (lovelockPermMat σ) X a b c d = X (σ a) (σ b) (σ c) (σ d) := by
  simp [lovelockPull4, lovelockPermMat, ite_mul, Finset.sum_ite_eq']

theorem lovelockPull4_diag (w : ι → ℝ) (X : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    lovelockPull4 (Matrix.diagonal w) X a b c d = w a * w b * w c * w d * X a b c d := by
  simp [lovelockPull4, Matrix.diagonal_apply, ite_mul, Finset.sum_ite_eq']

/-- Constant term: a `(0,2)`-array invariant under every orthogonal change of
coordinates, `S_ij = ∑ L_ki L_lj S_kl` whenever `Lᵀ L = 1`, is a multiple of `δ`. -/
theorem lovelock_invariant_two_tensor (S : ι → ι → ℝ)
    (hInv : ∀ L : Matrix ι ι ℝ, Lᵀ * L = 1 → ∀ i j, lovelockPull2 L S i j = S i j) :
    ∃ Λ : ℝ, ∀ i j, S i j = Λ * (if i = j then 1 else 0) := by
  have hdiag : ∀ i j, S i i = S j j := by
    intro i j
    have h := hInv _ (lovelockPermMat_orth (Equiv.swap i j)) j j
    rw [lovelockPull2_perm] at h
    simpa using h
  have hoff : ∀ i j, i ≠ j → S i j = 0 := by
    intro i j hij
    have h := hInv _ (lovelock_diag_orth (fun a => if a = i then -1 else 1)
      (fun a => by split_ifs <;> norm_num)) i j
    rw [lovelockPull2_diag] at h
    simp [Ne.symm hij] at h
    linarith
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  · refine ⟨S i₀ i₀, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij; simp [hdiag i i₀]
    · simp [hij, hoff i j hij]

omit [Fintype ι] [DecidableEq ι] in
/-- The normal-coordinate jet `g_{ab,ef} = −⅓(R_{aebf} + R_{afbe})` of an algebraic
curvature tensor `R` has curvature `R`. -/
theorem lovelock_riemannJet_normalJet (R : ι → ι → ι → ι → ℝ) (hR : LovelockCurvatureTensor R) :
    lovelockRiemannJet (lovelockNormalJetOfRiemann R) = R := by
  obtain ⟨h12, h34, hp, hb⟩ := hR
  funext a b c d
  simp only [lovelockRiemannJet, lovelockNormalJetOfRiemann]
  have e1 := h34 a b c d
  have e2 := h12 a b c d
  have e3 := h12 a b d c
  have e4 := hp b d c a
  have e5 := h12 a c b d
  have e6 := h34 a c b d
  have e7 := hp b c d a
  have e8 := h12 a d b c
  have e9 := h34 a d b c
  have e10 := hb a b c d
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem lovelockCurv_lin {R S : ι → ι → ι → ι → ℝ} (hR : LovelockCurvatureTensor R)
    (hS : LovelockCurvatureTensor S) (x y : ℝ) :
    LovelockCurvatureTensor (fun a b c d => x * R a b c d + y * S a b c d) := by
  obtain ⟨r1, r2, r3, r4⟩ := hR
  obtain ⟨s1, s2, s3, s4⟩ := hS
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩
  · simp only [r1 a b c d, s1 a b c d]; ring
  · simp only [r2 a b c d, s2 a b c d]; ring
  · simp only [r3 a b c d, s3 a b c d]
  · linear_combination x * r4 a b c d + y * s4 a b c d

omit [Fintype ι] [DecidableEq ι] in
theorem lovelockCurv_weight {R : ι → ι → ι → ι → ℝ} (hR : LovelockCurvatureTensor R) (w : ι → ℝ) :
    LovelockCurvatureTensor (fun a b c d => w a * w b * w c * w d * R a b c d) := by
  obtain ⟨r1, r2, r3, r4⟩ := hR
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩
  · simp only [r1 a b c d]; ring
  · simp only [r2 a b c d]; ring
  · simp only [r3 a b c d]; ring
  · linear_combination (w a * w b * w c * w d) * r4 a b c d

omit [Fintype ι] [DecidableEq ι] in
theorem lovelockCurv_perm {R : ι → ι → ι → ι → ℝ} (hR : LovelockCurvatureTensor R)
    (σ : Equiv.Perm ι) :
    LovelockCurvatureTensor (fun a b c d => R (σ a) (σ b) (σ c) (σ d)) := by
  obtain ⟨r1, r2, r3, r4⟩ := hR
  exact ⟨fun a b c d => r1 _ _ _ _, fun a b c d => r2 _ _ _ _, fun a b c d => r3 _ _ _ _,
    fun a b c d => r4 _ _ _ _⟩

/-- The wedge `u ∧ v` of two covectors. -/
noncomputable def lovelockWedge (u v : ι → ℝ) (p q : ι) : ℝ := u p * v q - u q * v p

/-- The curvature tensor `(u ∧ v) ⊗ (u ∧ v)` of the plane spanned by `u`, `v`. -/
noncomputable def lovelockPlane (u v : ι → ℝ) (p q r s : ι) : ℝ :=
  lovelockWedge u v p q * lovelockWedge u v r s

omit [Fintype ι] [DecidableEq ι] in
theorem lovelockCurv_plane (u v : ι → ℝ) : LovelockCurvatureTensor (lovelockPlane u v) := by
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩ <;>
    simp only [lovelockPlane, lovelockWedge] <;> ring

omit [Fintype ι] [DecidableEq ι] in
theorem lovelockPlane_comm (u v : ι → ℝ) : lovelockPlane v u = lovelockPlane u v := by
  funext p q r s
  simp only [lovelockPlane, lovelockWedge]
  ring

/-- Pull-back of a covector. -/
noncomputable def lovelockVecPull (L : Matrix ι ι ℝ) (u : ι → ℝ) (a : ι) : ℝ := ∑ k, L k a * u k

omit [DecidableEq ι] in
theorem lovelockPull2_wedge (L : Matrix ι ι ℝ) (u v : ι → ℝ) (i j : ι) :
    lovelockPull2 L (lovelockWedge u v) i j =
      lovelockWedge (lovelockVecPull L u) (lovelockVecPull L v) i j := by
  simp only [lovelockPull2, lovelockWedge, lovelockVecPull]
  rw [mul_comm (∑ k, L k j * u k), Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

omit [DecidableEq ι] in
theorem lovelockPull4_prod (L : Matrix ι ι ℝ) (X : ι → ι → ℝ) (a b c d : ι) :
    lovelockPull4 L (fun p q r s => X p q * X r s) a b c d =
      lovelockPull2 L X a b * lovelockPull2 L X c d := by
  simp only [lovelockPull4, lovelockPull2]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
  ring

omit [DecidableEq ι] in
theorem lovelockPull4_plane (L : Matrix ι ι ℝ) (u v : ι → ℝ) :
    lovelockPull4 L (lovelockPlane u v) =
      lovelockPlane (lovelockVecPull L u) (lovelockVecPull L v) := by
  funext a b c d
  rw [show lovelockPlane u v = fun p q r s => lovelockWedge u v p q * lovelockWedge u v r s from rfl,
    lovelockPull4_prod, lovelockPull2_wedge, lovelockPull2_wedge]
  rfl

omit [DecidableEq ι] in
theorem lovelockRicci_perm (R : ι → ι → ι → ι → ℝ) (σ : Equiv.Perm ι) (b d : ι) :
    lovelockRicci (fun p q r s => R (σ p) (σ q) (σ r) (σ s)) b d = lovelockRicci R (σ b) (σ d) := by
  unfold lovelockRicci
  exact Equiv.sum_comp σ (fun a => R a (σ b) a (σ d))

omit [DecidableEq ι] in
theorem lovelockScalar_perm (R : ι → ι → ι → ι → ℝ) (σ : Equiv.Perm ι) :
    lovelockScalar (fun p q r s => R (σ p) (σ q) (σ r) (σ s)) = lovelockScalar R := by
  unfold lovelockScalar
  simp only [lovelockRicci_perm]
  exact Equiv.sum_comp σ (fun b => lovelockRicci R b b)

/-- The curvature projection (antisymmetry in each pair, pair symmetry). -/
noncomputable def lovelockCurvProj (X : ι → ι → ι → ι → ℝ) (a b c d : ι) : ℝ :=
  (X a b c d - X b a c d - X a b d c + X b a d c + X c d a b - X d c a b - X c d b a + X d c b a) / 8

omit [Fintype ι] [DecidableEq ι] in
theorem lovelockCurvProj_eq {R : ι → ι → ι → ι → ℝ} (hR : LovelockCurvatureTensor R) :
    lovelockCurvProj R = R := by
  obtain ⟨r1, r2, r3, -⟩ := hR
  funext a b c d
  simp only [lovelockCurvProj]
  have e1 := r1 a b c d
  have e2 := r2 a b c d
  have e3 := r1 a b d c
  have e4 := r3 a b c d
  have e5 := r1 c d a b
  have e6 := r2 c d a b
  have e7 := r1 c d b a
  linarith

/-! ### Four dimensions -/

/-- Sign weight of the reflection of coordinate `k`. -/
noncomputable def lovelockSgn (k a : Fin 4) : ℝ := if a = k then -1 else 1

/-- Average of `R` and `ε` times its reflection in coordinate `k`. -/
noncomputable def lovelockAvgRefl (k : Fin 4) (ε : ℝ) (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b c d : Fin 4) : ℝ :=
  (1 / 2 + ε / 2 * (lovelockSgn k a * lovelockSgn k b * lovelockSgn k c * lovelockSgn k d)) *
    R a b c d

/-- Average of `R` and its image under the transposition of coordinates `2`, `3`. -/
noncomputable def lovelockAvgSwap23 (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b c d : Fin 4) : ℝ :=
  1 / 2 * R a b c d + 1 / 2 * R (Equiv.swap 2 3 a) (Equiv.swap 2 3 b) (Equiv.swap 2 3 c) (Equiv.swap 2 3 d)

/-- Projection used for the off-diagonal component `01`. -/
noncomputable def lovelockOffMask (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  lovelockAvgRefl 3 1 (lovelockAvgRefl 2 1 (lovelockAvgRefl 0 (-1) (lovelockAvgSwap23 R)))

/-- Projection used for the diagonal component `00`. -/
noncomputable def lovelockDiagMask (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  lovelockAvgRefl 3 1 (lovelockAvgRefl 2 1 (lovelockAvgRefl 1 1 R))

/-- The curvature tensor with `M_{2021} = M_{3031} = 1` and its symmetric partners. -/
noncomputable def lovelockM23 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun a b c d => 8 * lovelockCurvProj (fun p q r s =>
    if (p = 2 ∧ q = 0 ∧ r = 2 ∧ s = 1) ∨ (p = 3 ∧ q = 0 ∧ r = 3 ∧ s = 1) then 1 else 0) a b c d

/-- Unit covector. -/
noncomputable def lovelockUnit (a p : Fin 4) : ℝ := if p = a then 1 else 0

set_option maxHeartbeats 4000000 in
theorem lovelockOffMask_proj (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    lovelockOffMask (lovelockCurvProj X) = fun a b c d =>
      (lovelockCurvProj X 2 0 2 1 + lovelockCurvProj X 3 0 3 1) / 2 * lovelockM23 a b c d := by
  funext a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [lovelockOffMask, lovelockAvgRefl, lovelockAvgSwap23, lovelockSgn, lovelockM23,
      lovelockCurvProj, Equiv.swap_apply_def, -mul_eq_zero] <;> ring

set_option maxHeartbeats 4000000 in
theorem lovelockDiagMask_proj (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    lovelockDiagMask (lovelockCurvProj X) =
      lovelockCurvProj X 0 1 0 1 • lovelockPlane (lovelockUnit 0) (lovelockUnit 1) +
      lovelockCurvProj X 0 2 0 2 • lovelockPlane (lovelockUnit 0) (lovelockUnit 2) +
      lovelockCurvProj X 0 3 0 3 • lovelockPlane (lovelockUnit 0) (lovelockUnit 3) +
      lovelockCurvProj X 1 2 1 2 • lovelockPlane (lovelockUnit 1) (lovelockUnit 2) +
      lovelockCurvProj X 1 3 1 3 • lovelockPlane (lovelockUnit 1) (lovelockUnit 3) +
      lovelockCurvProj X 2 3 2 3 • lovelockPlane (lovelockUnit 2) (lovelockUnit 3) := by
  funext a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [lovelockDiagMask, lovelockAvgRefl, lovelockSgn, lovelockPlane, lovelockWedge,
      lovelockUnit, lovelockCurvProj, -mul_eq_zero] <;> ring

/-- A rotation by the angle with cosine `3/5` in the plane of coordinates `0`, `1`. -/
noncomputable def lovelockRot : Matrix (Fin 4) (Fin 4) ℝ :=
  !![3 / 5, -4 / 5, 0, 0; 4 / 5, 3 / 5, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem lovelockRot_orth : lovelockRotᵀ * lovelockRot = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [lovelockRot, Matrix.mul_apply, Fin.sum_univ_four]

/-- Invariant theory in four dimensions: a family of linear maps from 4-index
arrays to `(0,2)`-arrays that is equivariant under every orthogonal change on the
algebraic curvature tensors equals `α Ric(R) + β Scal(R) δ` on them. -/
theorem lovelock_curvature_classification
    (ℓ : Fin 4 → Fin 4 → (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hEquiv : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * L = 1 → ∀ R, LovelockCurvatureTensor R →
      ∀ i j, ℓ i j (lovelockPull4 L R) = lovelockPull2 L (fun k l => ℓ k l R) i j) :
    ∃ α β : ℝ, ∀ R, LovelockCurvatureTensor R → ∀ i j,
      ℓ i j R = α * lovelockRicci R i j + β * lovelockScalar R * (if i = j then 1 else 0) := by
  have hRefl : ∀ (k : Fin 4) (ε : ℝ) R, LovelockCurvatureTensor R → ∀ i j,
      ℓ i j (lovelockAvgRefl k ε R) =
        (1 / 2 + ε / 2 * (lovelockSgn k i * lovelockSgn k j)) * ℓ i j R := by
    intro k ε R hR i j
    have hw : ∀ a, lovelockSgn k a * lovelockSgn k a = 1 := fun a => by
      unfold lovelockSgn; split_ifs <;> norm_num
    have h := hEquiv _ (lovelock_diag_orth _ hw) R hR i j
    rw [lovelockPull2_diag] at h
    have hsplit : lovelockAvgRefl k ε R =
        (1 / 2 : ℝ) • R + (ε / 2) • lovelockPull4 (Matrix.diagonal (lovelockSgn k)) R := by
      funext a b c d
      simp only [lovelockAvgRefl, lovelockPull4_diag, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsplit, map_add, map_smul, map_smul, h, smul_eq_mul, smul_eq_mul]
    ring
  have hAvgCurv : ∀ (k : Fin 4) (ε : ℝ) R, LovelockCurvatureTensor R →
      LovelockCurvatureTensor (lovelockAvgRefl k ε R) := by
    intro k ε R hR
    have heq : lovelockAvgRefl k ε R = fun a b c d => 1 / 2 * R a b c d + ε / 2 *
        (lovelockSgn k a * lovelockSgn k b * lovelockSgn k c * lovelockSgn k d * R a b c d) := by
      funext a b c d
      simp only [lovelockAvgRefl]
      ring
    rw [heq]
    exact lovelockCurv_lin hR (lovelockCurv_weight hR (lovelockSgn k)) _ _
  have hPerm : ∀ (σ : Equiv.Perm (Fin 4)) R, LovelockCurvatureTensor R → ∀ i j,
      ℓ i j (fun a b c d => R (σ a) (σ b) (σ c) (σ d)) = ℓ (σ i) (σ j) R := by
    intro σ R hR i j
    have h := hEquiv _ (lovelockPermMat_orth σ) R hR i j
    rw [lovelockPull2_perm] at h
    rw [← h]
    congr 1
    funext a b c d
    rw [lovelockPull4_perm]
  obtain ⟨z, hz⟩ : ∃ z, z = ℓ 0 1 lovelockM23 / 2 := ⟨_, rfl⟩
  -- the off-diagonal component `01`
  have hOff : ∀ R, LovelockCurvatureTensor R → ℓ 0 1 R = z * lovelockRicci R 0 1 := by
    intro R hR
    have hR0 : LovelockCurvatureTensor (lovelockAvgSwap23 R) :=
      lovelockCurv_lin hR (lovelockCurv_perm hR (Equiv.swap 2 3)) (1 / 2) (1 / 2)
    have e0 : ℓ 0 1 (lovelockAvgSwap23 R) = ℓ 0 1 R := by
      have hs : lovelockAvgSwap23 R = (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • (fun a b c d =>
          R (Equiv.swap 2 3 a) (Equiv.swap 2 3 b) (Equiv.swap 2 3 c) (Equiv.swap 2 3 d)) := by
        funext a b c d
        simp only [lovelockAvgSwap23, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hs, map_add, map_smul, map_smul, hPerm _ R hR, smul_eq_mul, smul_eq_mul]
      have h0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
      have h1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
      rw [h0, h1]
      ring
    have hR1 := hAvgCurv 0 (-1) _ hR0
    have hR2 := hAvgCurv 2 1 _ hR1
    have e1 := hRefl 0 (-1) _ hR0 0 1
    have e2 := hRefl 2 1 _ hR1 0 1
    have e3 := hRefl 3 1 _ hR2 0 1
    simp only [lovelockSgn] at e1 e2 e3
    norm_num at e1 e2 e3
    have key : ℓ 0 1 (lovelockOffMask R) = ℓ 0 1 R := by
      unfold lovelockOffMask
      rw [e3, e2, e1, e0]
    have hm := lovelockOffMask_proj R
    rw [lovelockCurvProj_eq hR] at hm
    rw [hm] at key
    have hcm : (fun a b c d => (R 2 0 2 1 + R 3 0 3 1) / 2 * lovelockM23 a b c d) =
        ((R 2 0 2 1 + R 3 0 3 1) / 2) • lovelockM23 := by
      funext a b c d
      rfl
    rw [hcm, map_smul, smul_eq_mul] at key
    have hric : lovelockRicci R 0 1 = R 2 0 2 1 + R 3 0 3 1 := by
      obtain ⟨r1, r2, -, -⟩ := hR
      simp only [lovelockRicci, Fin.sum_univ_four]
      have := r1 0 0 0 1
      have := r2 1 0 1 1
      linarith
    rw [hric, hz, ← key]
    ring
  -- every off-diagonal component
  have hOffGen : ∀ R, LovelockCurvatureTensor R → ∀ i j, i ≠ j →
      ℓ i j R = z * lovelockRicci R i j := by
    intro R hR i j hij
    obtain ⟨σ, hσ0, hσ1⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
      refine ⟨Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i j), ?_, ?_⟩
      · have hk : Equiv.swap (0 : Fin 4) i j ≠ 0 := by
          intro h
          rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
          exact hij h.symm
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hk.symm,
          Equiv.swap_apply_left]
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
    have h := hPerm σ R hR 0 1
    rw [hσ0, hσ1] at h
    rw [← h, hOff _ (lovelockCurv_perm hR σ), lovelockRicci_perm, hσ0, hσ1]
  -- the diagonal component `00`
  obtain ⟨x, hx⟩ : ∃ x, x = ℓ 0 0 (lovelockPlane (lovelockUnit 0) (lovelockUnit 1)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ℓ 0 0 (lovelockPlane (lovelockUnit 1) (lovelockUnit 2)) := ⟨_, rfl⟩
  have hPlanePerm : ∀ (σ : Equiv.Perm (Fin 4)) (a b : Fin 4),
      (fun p q r s => lovelockPlane (lovelockUnit a) (lovelockUnit b) (σ p) (σ q) (σ r) (σ s)) =
        lovelockPlane (lovelockUnit (σ.symm a)) (lovelockUnit (σ.symm b)) := by
    intro σ a b
    funext p q r s
    simp only [lovelockPlane, lovelockWedge, lovelockUnit, Equiv.eq_symm_apply]
  have hPl : ∀ (σ : Equiv.Perm (Fin 4)) (a b : Fin 4), σ 0 = 0 →
      ℓ 0 0 (lovelockPlane (lovelockUnit (σ.symm a)) (lovelockUnit (σ.symm b))) =
        ℓ 0 0 (lovelockPlane (lovelockUnit a) (lovelockUnit b)) := by
    intro σ a b h0
    rw [← hPlanePerm, hPerm σ _ (lovelockCurv_plane _ _), h0]
  have v02 : ℓ 0 0 (lovelockPlane (lovelockUnit 0) (lovelockUnit 2)) = x := by
    have h := hPl (Equiv.swap 1 2) 0 1 (by decide)
    rw [show (Equiv.swap (1 : Fin 4) 2).symm 0 = 0 by decide,
      show (Equiv.swap (1 : Fin 4) 2).symm 1 = 2 by decide] at h
    rw [h, hx]
  have v03 : ℓ 0 0 (lovelockPlane (lovelockUnit 0) (lovelockUnit 3)) = x := by
    have h := hPl (Equiv.swap 1 3) 0 1 (by decide)
    rw [show (Equiv.swap (1 : Fin 4) 3).symm 0 = 0 by decide,
      show (Equiv.swap (1 : Fin 4) 3).symm 1 = 3 by decide] at h
    rw [h, hx]
  have v13 : ℓ 0 0 (lovelockPlane (lovelockUnit 1) (lovelockUnit 3)) = y := by
    have h := hPl (Equiv.swap 2 3) 1 2 (by decide)
    rw [show (Equiv.swap (2 : Fin 4) 3).symm 1 = 1 by decide,
      show (Equiv.swap (2 : Fin 4) 3).symm 2 = 3 by decide] at h
    rw [h, hy]
  have v23 : ℓ 0 0 (lovelockPlane (lovelockUnit 2) (lovelockUnit 3)) = y := by
    have h := hPl (Equiv.swap 1 3) 1 2 (by decide)
    rw [show (Equiv.swap (1 : Fin 4) 3).symm 1 = 3 by decide,
      show (Equiv.swap (1 : Fin 4) 3).symm 2 = 2 by decide, lovelockPlane_comm] at h
    rw [h, hy]
  have hDiag00 : ∀ R, LovelockCurvatureTensor R →
      ℓ 0 0 R = (x - y) * lovelockRicci R 0 0 + y / 2 * lovelockScalar R := by
    intro R hR
    have hR1 := hAvgCurv 1 1 R hR
    have hR2 := hAvgCurv 2 1 _ hR1
    have e1 := hRefl 1 1 R hR 0 0
    have e2 := hRefl 2 1 _ hR1 0 0
    have e3 := hRefl 3 1 _ hR2 0 0
    simp only [lovelockSgn] at e1 e2 e3
    norm_num at e1 e2 e3
    have key : ℓ 0 0 (lovelockDiagMask R) = ℓ 0 0 R := by
      unfold lovelockDiagMask
      rw [e3, e2, e1]
    have hm := lovelockDiagMask_proj R
    rw [lovelockCurvProj_eq hR] at hm
    rw [hm] at key
    simp only [map_add, map_smul, smul_eq_mul, ← hx, v02, v03, ← hy, v13, v23] at key
    obtain ⟨r1, r2, -, -⟩ := hR
    have hsw : ∀ a b, R b a b a = R a b a b := fun a b => by
      rw [r1 a b b a, r2 a b a b]
      ring
    have hz0 : ∀ a c d, R a a c d = 0 := fun a c d => by
      have := r1 a a c d
      linarith
    have hric : lovelockRicci R 0 0 = R 0 1 0 1 + R 0 2 0 2 + R 0 3 0 3 := by
      simp only [lovelockRicci, Fin.sum_univ_four, hz0, hsw 0 1, hsw 0 2, hsw 0 3]
      ring
    have hsc : lovelockScalar R =
        2 * (R 0 1 0 1 + R 0 2 0 2 + R 0 3 0 3 + R 1 2 1 2 + R 1 3 1 3 + R 2 3 2 3) := by
      simp only [lovelockScalar, lovelockRicci, Fin.sum_univ_four, hz0, hsw 0 1, hsw 0 2,
        hsw 0 3, hsw 1 2, hsw 1 3, hsw 2 3]
      ring
    rw [hric, hsc, ← key]
    ring
  have hDiag : ∀ R, LovelockCurvatureTensor R → ∀ i,
      ℓ i i R = (x - y) * lovelockRicci R i i + y / 2 * lovelockScalar R := by
    intro R hR i
    have h := hPerm (Equiv.swap 0 i) R hR 0 0
    rw [Equiv.swap_apply_left] at h
    rw [← h, hDiag00 _ (lovelockCurv_perm hR _), lovelockRicci_perm, lovelockScalar_perm,
      Equiv.swap_apply_left]
  -- one rotation ties the two coefficients
  have hzxy : z = x - y := by
    have P02 := lovelockCurv_plane (lovelockUnit 0) (lovelockUnit 2)
    have h := hEquiv lovelockRot lovelockRot_orth _ P02 0 1
    rw [lovelockPull4_plane, hOff _ (lovelockCurv_plane _ _)] at h
    have cL : lovelockRicci (lovelockPlane (lovelockVecPull lovelockRot (lovelockUnit 0))
        (lovelockVecPull lovelockRot (lovelockUnit 2))) 0 1 = -12 / 25 := by
      norm_num [lovelockRicci, lovelockPlane, lovelockWedge, lovelockVecPull, lovelockUnit,
        Fin.sum_univ_four, lovelockRot]
    have c11 : ℓ 1 1 (lovelockPlane (lovelockUnit 0) (lovelockUnit 2)) = y := by
      rw [hDiag _ P02]
      norm_num [lovelockRicci, lovelockScalar, lovelockPlane, lovelockWedge, lovelockUnit,
        Fin.sum_univ_four]
    have c01 : ℓ 0 1 (lovelockPlane (lovelockUnit 0) (lovelockUnit 2)) = 0 := by
      rw [hOff _ P02]
      norm_num [lovelockRicci, lovelockPlane, lovelockWedge, lovelockUnit, Fin.sum_univ_four]
    have c10 : ℓ 1 0 (lovelockPlane (lovelockUnit 0) (lovelockUnit 2)) = 0 := by
      rw [hOffGen _ P02 1 0 (by decide)]
      norm_num [lovelockRicci, lovelockPlane, lovelockWedge, lovelockUnit, Fin.sum_univ_four]
    rw [cL] at h
    simp only [lovelockPull2, Fin.sum_univ_four] at h
    norm_num [lovelockRot, v02, c11, c01, c10] at h
    linarith
  refine ⟨x - y, y / 2, fun R hR i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [hDiag R hR]
    simp
  · rw [hOffGen R hR i j hij, hzxy]
    simp [hij]


/-! ### Slot permutations commute with the pull-back -/

omit [DecidableEq ι] in
theorem lovelockPull4_eq_tuple (L : Matrix ι ι ℝ) (X : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    lovelockPull4 L X a b c d = ∑ x : ι × ι × ι × ι,
      L x.1 a * L x.2.1 b * L x.2.2.1 c * L x.2.2.2 d * X x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [lovelockPull4, Fintype.sum_prod_type]

omit [DecidableEq ι] in
theorem lovelockPull4_bacd (L : Matrix ι ι ℝ) (X : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    lovelockPull4 L (fun p q r s => X q p r s) a b c d = lovelockPull4 L X b a c d := by
  simp only [lovelockPull4_eq_tuple]
  exact Fintype.sum_equiv ⟨fun x => (x.2.1, x.1, x.2.2.1, x.2.2.2), fun x => (x.2.1, x.1, x.2.2.1, x.2.2.2), fun _ => rfl, fun _ => rfl⟩ _ _
    fun x => by simp only [Equiv.coe_fn_mk]; ring

omit [DecidableEq ι] in
theorem lovelockPull4_abdc (L : Matrix ι ι ℝ) (X : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    lovelockPull4 L (fun p q r s => X p q s r) a b c d = lovelockPull4 L X a b d c := by
  simp only [lovelockPull4_eq_tuple]
  exact Fintype.sum_equiv ⟨fun x => (x.1, x.2.1, x.2.2.2, x.2.2.1), fun x => (x.1, x.2.1, x.2.2.2, x.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
    fun x => by simp only [Equiv.coe_fn_mk]; ring

omit [DecidableEq ι] in
theorem lovelockPull4_cdab (L : Matrix ι ι ℝ) (X : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    lovelockPull4 L (fun p q r s => X r s p q) a b c d = lovelockPull4 L X c d a b := by
  simp only [lovelockPull4_eq_tuple]
  exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1), fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
    fun x => by simp only [Equiv.coe_fn_mk]; ring

omit [DecidableEq ι] in
theorem lovelockPull4_acdb (L : Matrix ι ι ℝ) (X : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    lovelockPull4 L (fun p q r s => X p r s q) a b c d = lovelockPull4 L X a c d b := by
  simp only [lovelockPull4_eq_tuple]
  exact Fintype.sum_equiv ⟨fun x => (x.1, x.2.2.1, x.2.2.2, x.2.1), fun x => (x.1, x.2.2.2, x.2.1, x.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
    fun x => by simp only [Equiv.coe_fn_mk]; ring

omit [DecidableEq ι] in
theorem lovelockPull4_adbc (L : Matrix ι ι ℝ) (X : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    lovelockPull4 L (fun p q r s => X p s q r) a b c d = lovelockPull4 L X a d b c := by
  simp only [lovelockPull4_eq_tuple]
  exact Fintype.sum_equiv ⟨fun x => (x.1, x.2.2.2, x.2.1, x.2.2.1), fun x => (x.1, x.2.2.1, x.2.2.2, x.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
    fun x => by simp only [Equiv.coe_fn_mk]; ring

omit [DecidableEq ι] in
theorem lovelockPull4_acbd (L : Matrix ι ι ℝ) (X : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    lovelockPull4 L (fun p q r s => X p r q s) a b c d = lovelockPull4 L X a c b d := by
  simp only [lovelockPull4_eq_tuple]
  exact Fintype.sum_equiv ⟨fun x => (x.1, x.2.2.1, x.2.1, x.2.2.2), fun x => (x.1, x.2.2.1, x.2.1, x.2.2.2), fun _ => rfl, fun _ => rfl⟩ _ _
    fun x => by simp only [Equiv.coe_fn_mk]; ring

omit [DecidableEq ι] in
theorem lovelockPull4_bcad (L : Matrix ι ι ℝ) (X : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    lovelockPull4 L (fun p q r s => X q r p s) a b c d = lovelockPull4 L X b c a d := by
  simp only [lovelockPull4_eq_tuple]
  exact Fintype.sum_equiv ⟨fun x => (x.2.1, x.2.2.1, x.1, x.2.2.2), fun x => (x.2.2.1, x.1, x.2.1, x.2.2.2), fun _ => rfl, fun _ => rfl⟩ _ _
    fun x => by simp only [Equiv.coe_fn_mk]; ring

omit [DecidableEq ι] in
theorem lovelockPull4_bdac (L : Matrix ι ι ℝ) (X : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    lovelockPull4 L (fun p q r s => X q s p r) a b c d = lovelockPull4 L X b d a c := by
  simp only [lovelockPull4_eq_tuple]
  exact Fintype.sum_equiv ⟨fun x => (x.2.1, x.2.2.2, x.1, x.2.2.1), fun x => (x.2.2.1, x.1, x.2.2.2, x.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
    fun x => by simp only [Equiv.coe_fn_mk]; ring

omit [DecidableEq ι] in
theorem lovelockPull4_lin (L : Matrix ι ι ℝ) (x y : ℝ) (X Y : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    lovelockPull4 L (fun p q r s => x * X p q r s + y * Y p q r s) a b c d =
      x * lovelockPull4 L X a b c d + y * lovelockPull4 L Y a b c d := by
  simp only [lovelockPull4_eq_tuple, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq ι] in
/-- The pull-back of an algebraic curvature tensor is one. -/
theorem lovelockCurv_pull4 (L : Matrix ι ι ℝ) {R : ι → ι → ι → ι → ℝ}
    (hR : LovelockCurvatureTensor R) : LovelockCurvatureTensor (lovelockPull4 L R) := by
  obtain ⟨r1, r2, r3, r4⟩ := hR
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩
  · rw [← lovelockPull4_bacd L R a b c d]
    have h : (fun p q r s => R q p r s) = fun p q r s => (-1) * R p q r s + 0 * R p q r s := by
      funext p q r s
      rw [r1]
      ring
    rw [h, lovelockPull4_lin]
    ring
  · rw [← lovelockPull4_abdc L R a b c d]
    have h : (fun p q r s => R p q s r) = fun p q r s => (-1) * R p q r s + 0 * R p q r s := by
      funext p q r s
      rw [r2]
      ring
    rw [h, lovelockPull4_lin]
    ring
  · rw [← lovelockPull4_cdab L R a b c d]
    have h : (fun p q r s => R r s p q) = R := by
      funext p q r s
      exact r3 p q r s
    rw [h]
  · rw [← lovelockPull4_acdb L R a b c d, ← lovelockPull4_adbc L R a b c d]
    simp only [lovelockPull4_eq_tuple, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun x _ => by
      linear_combination (L x.1 a * L x.2.1 b * L x.2.2.1 c * L x.2.2.2 d) *
        r4 x.1 x.2.1 x.2.2.1 x.2.2.2

omit [DecidableEq ι] in
/-- The normal-coordinate jet of a curvature tensor is natural under linear changes. -/
theorem lovelockNormalJetOfRiemann_pull4 (L : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) :
    lovelockNormalJetOfRiemann (lovelockPull4 L R) = lovelockPull4 L (lovelockNormalJetOfRiemann R) := by
  funext a b e f
  simp only [lovelockNormalJetOfRiemann]
  rw [← lovelockPull4_acbd L R a b e f, ← lovelockPull4_adbc L R a b e f]
  simp only [lovelockPull4_eq_tuple, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [lovelockNormalJetOfRiemann]; ring

omit [DecidableEq ι] in
/-- The curvature of a second jet is natural under linear changes. -/
theorem lovelockRiemannJet_pull4 (L : Matrix ι ι ℝ) (Q : ι → ι → ι → ι → ℝ) :
    lovelockRiemannJet (lovelockPull4 L Q) = lovelockPull4 L (lovelockRiemannJet Q) := by
  funext a b c d
  simp only [lovelockRiemannJet]
  rw [← lovelockPull4_adbc L Q a b c d, ← lovelockPull4_bcad L Q a b c d,
    ← lovelockPull4_acbd L Q a b c d, ← lovelockPull4_bdac L Q a b c d]
  simp only [lovelockPull4_eq_tuple, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [lovelockRiemannJet]; ring

theorem lovelockPull2_one (L : Matrix ι ι ℝ) (hL : Lᵀ * L = 1) (i j : ι) :
    lovelockPull2 L (fun k l => if k = l then 1 else 0) i j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun hL i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
  simp only [lovelockPull2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact h

omit [Fintype ι] [DecidableEq ι] in
theorem lovelockNormalJetOfRiemann_pair {R : ι → ι → ι → ι → ℝ} (hR : LovelockCurvatureTensor R)
    (a b e f : ι) :
    lovelockNormalJetOfRiemann R a b e f = lovelockNormalJetOfRiemann R b a e f := by
  obtain ⟨-, -, r3, -⟩ := hR
  simp only [lovelockNormalJetOfRiemann]
  rw [r3 a e b f, r3 a f b e]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem lovelockCurv_riemannJet (Q : ι → ι → ι → ι → ℝ)
    (hab : ∀ a b e f, Q a b e f = Q b a e f) (hef : ∀ a b e f, Q a b e f = Q a b f e) :
    LovelockCurvatureTensor (lovelockRiemannJet Q) := by
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩ <;>
    · simp only [lovelockRiemannJet]
      rw [lovelock_eq_symmetrise Q hab hef]
      ring

/-- A linear change of coordinates `x = L y` preserving `δ` maps the
normal slice to itself, `(δ, 0, Q) ↦ (δ, 0, L^*Q)`. -/
theorem lovelock_linearJet_polyJet (L : Matrix ι ι ℝ) (hL : Lᵀ * L = 1)
    (Q : ι → ι → ι → ι → ℝ) (hef : ∀ a b e f, Q a b e f = Q a b f e) :
    lovelockLinearJet L (lovelockPolyJet Q 0 0) = lovelockPolyJet (lovelockPull4 L Q) 0 0 := by
  have hm : ∀ q : ι → ι → ι → ι → ℝ,
      lovelockPolyMetric q 0 0 = fun k l => if k = l then 1 else 0 := by
    intro q
    funext k l
    simp [lovelockPolyMetric]
  have hs : ∀ q : ι → ι → ι → ι → ℝ, (∀ a b e f, q a b e f = q a b f e) →
      lovelockPolySecond q 0 0 = q := by
    intro q hq
    funext a b e f
    simp only [lovelockPolySecond, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero]
    rw [← hq a b e f]
    ring
  have hef' : ∀ a b e f, lovelockPull4 L Q a b e f = lovelockPull4 L Q a b f e := by
    intro a b e f
    rw [← lovelockPull4_abdc L Q a b e f]
    congr 1
    funext p q r s
    exact hef p q r s
  simp only [lovelockLinearJet, lovelockPolyJet, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hm, hm]
    funext a b
    exact lovelockPull2_one L hL a b
  · funext a b e
    simp [lovelockPull3, lovelockPolyFirst]
  · rw [hs Q hef, hs _ hef']

/-- GR-15.24: naturality under the orthogonal linear changes makes the value of the
tensor at the flat jet a multiple of `δ`. -/
theorem lovelock_flat_eq_cosmological (A : ι → ι → LovelockJet ι → ℝ)
    (hNatLin : ∀ L : Matrix ι ι ℝ, Lᵀ * L = 1 → ∀ (J : LovelockJet ι) (i j : ι),
      A i j (lovelockLinearJet L J) = ∑ k, ∑ l, L k i * L l j * A k l J) :
    ∃ Λ : ℝ, ∀ i j, A i j (lovelockPolyJet 0 0 0) = Λ * (if i = j then 1 else 0) := by
  apply lovelock_invariant_two_tensor
  intro L hL i j
  have h := hNatLin L hL (lovelockPolyJet 0 0 0) i j
  rw [lovelock_linearJet_polyJet L hL 0 (fun _ _ _ _ => rfl)] at h
  have h0 : lovelockPull4 L (0 : ι → ι → ι → ι → ℝ) = 0 := by
    funext a b c d
    simp [lovelockPull4]
  rw [h0] at h
  exact h.symm

/-- The four-dimensional reduction: constant term, linear part and value on the
normal slice. -/
theorem lovelock_four_dim_linear_part
    (A : Fin 4 → Fin 4 → LovelockJet (Fin 4) → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hSym : ∀ i j, A i j = A j i)
    (hNatural : ∀ (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockPolyMetric q 0)))
    (hDivCov : ∀ (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockCovDiv (lovelockPolyMetric q t) (fun y a b => A a b (lovelockPolyJet q t y)) 0 i = 0)
    (hNatLin : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * L = 1 → ∀ (J : LovelockJet (Fin 4)) (i j : Fin 4),
      A i j (lovelockLinearJet L J) = ∑ k, ∑ l, L k i * L l j * A k l J) :
    ∃ Λ α β : ℝ, (∀ i j, A i j (lovelockPolyJet 0 0 0) = Λ * (if i = j then 1 else 0)) ∧
      (∀ T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b e f, T a b e f = T b a e f) →
        (∀ a b e f, T a b e f = T a b f e) → ∀ i j,
        fderiv ℝ (A i j) (lovelockPolyJet 0 0 0) ((0, 0, T) : LovelockJet (Fin 4)) =
          α * lovelockRicci (lovelockRiemannJet T) i j +
            β * lovelockScalar (lovelockRiemannJet T) * (if i = j then 1 else 0)) ∧
      ∀ Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b e f, Q a b e f = Q b a e f) →
        (∀ a b e f, Q a b e f = Q a b f e) → ∀ i j,
        A i j (lovelockPolyJet Q 0 0) = Λ * (if i = j then 1 else 0) +
          α * lovelockRicci (lovelockRiemannJet Q) i j +
            β * lovelockScalar (lovelockRiemannJet Q) * (if i = j then 1 else 0) := by
  obtain ⟨Λ, hΛ⟩ := lovelock_flat_eq_cosmological A hNatLin
  have hAff := lovelock_four_dim_affine_in_riemann A hA hSym hNatural hDivCov
  let Nmap : (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :=
    { toFun := lovelockNormalJetOfRiemann
      map_add' := fun R S => by
        funext a b e f
        simp only [lovelockNormalJetOfRiemann, Pi.add_apply]
        ring
      map_smul' := fun c R => by
        funext a b e f
        simp only [lovelockNormalJetOfRiemann, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let ℓ : Fin 4 → Fin 4 → (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun i j =>
    (fderiv ℝ (A i j) (lovelockPolyJet 0 0 0)).toLinearMap ∘ₗ
      (LinearMap.inr ℝ (Fin 4 → Fin 4 → ℝ) _ ∘ₗ LinearMap.inr ℝ (Fin 4 → Fin 4 → Fin 4 → ℝ) _) ∘ₗ Nmap
  have hℓ : ∀ i j R, ℓ i j R = fderiv ℝ (A i j) (lovelockPolyJet 0 0 0)
      ((0, 0, lovelockNormalJetOfRiemann R) : LovelockJet (Fin 4)) := fun _ _ _ => rfl
  have hval : ∀ R, LovelockCurvatureTensor R → ∀ i j,
      A i j (lovelockPolyJet (lovelockNormalJetOfRiemann R) 0 0) =
        Λ * (if i = j then 1 else 0) + ℓ i j R := by
    intro R hR i j
    rw [hAff _ (lovelockNormalJetOfRiemann_pair hR) (lovelockNormalJetOfRiemann_symm23 R),
      lovelock_riemannJet_normalJet R hR, hΛ, hℓ]
  have hEq : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * L = 1 → ∀ R, LovelockCurvatureTensor R →
      ∀ i j, ℓ i j (lovelockPull4 L R) = lovelockPull2 L (fun k l => ℓ k l R) i j := by
    intro L hL R hR i j
    have h1 := hval _ (lovelockCurv_pull4 L hR) i j
    rw [lovelockNormalJetOfRiemann_pull4,
      ← lovelock_linearJet_polyJet L hL _ (lovelockNormalJetOfRiemann_symm23 R), hNatLin L hL] at h1
    simp only [hval R hR] at h1
    have hsplit : ∑ k, ∑ l, L k i * L l j * (Λ * (if k = l then 1 else 0) + ℓ k l R) =
        Λ * lovelockPull2 L (fun k l => if k = l then (1 : ℝ) else 0) i j +
          lovelockPull2 L (fun k l => ℓ k l R) i j := by
      simp only [lovelockPull2, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hsplit, lovelockPull2_one L hL] at h1
    linarith
  obtain ⟨α, β, hαβ⟩ := lovelock_curvature_classification ℓ hEq
  have hLin : ∀ T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b e f, T a b e f = T b a e f) →
      (∀ a b e f, T a b e f = T a b f e) → ∀ i j,
      fderiv ℝ (A i j) (lovelockPolyJet 0 0 0) ((0, 0, T) : LovelockJet (Fin 4)) =
        α * lovelockRicci (lovelockRiemannJet T) i j +
          β * lovelockScalar (lovelockRiemannJet T) * (if i = j then 1 else 0) := by
    intro T hab hef i j
    have hdec : ((0, 0, T) : LovelockJet (Fin 4)) =
        ((0, 0, lovelockNormalJetOfRiemann (lovelockRiemannJet T)) : LovelockJet (Fin 4)) +
          lovelockCoordChangeJet (lovelockNormalGauge T) := by
      simp only [lovelockCoordChangeJet, Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
      funext a b e f
      exact lovelock_normalGauge_decomp T hab hef a b e f
    have hDA : HasFDerivAt (A i j) (fderiv ℝ (A i j) (lovelockPolyJet 0 0 0)) (lovelockPolyJet 0 0 0) :=
      ((hA i j).differentiable (by simp)).differentiableAt.hasFDerivAt
    have hzero := lovelock_fderiv_coordChange_eq_zero (A i j) _ _ hDA
      (fun c h23 h34 => lovelock_coordChange_invariant_of_natural A hNatural 0 c h23 h34 i j)
      (lovelockNormalGauge T) (lovelockNormalGauge_symm23 T hab hef)
      (lovelockNormalGauge_symm34 T hab hef)
    rw [hdec, map_add, hzero, add_zero, ← hℓ]
    exact hαβ _ (lovelockCurv_riemannJet T hab hef) i j
  refine ⟨Λ, α, β, hΛ, hLin, fun Q hab hef i j => ?_⟩
  have hRQ := lovelockCurv_riemannJet Q hab hef
  rw [hAff Q hab hef i j, hΛ,
    hLin _ (lovelockNormalJetOfRiemann_pair hRQ) (lovelockNormalJetOfRiemann_symm23 _),
    lovelock_riemannJet_normalJet _ hRQ]
  ring

/-- Four dimensions, linear part: a smooth symmetric tensor of the second jet,
natural under cubic and orthogonal linear coordinate changes and covariantly
divergence-free along cubic metrics, satisfies on the normal slice
`A_ij(δ, 0, Q) = Λ δ_ij + α Ric_ij(R(Q)) + β Scal(R(Q)) δ_ij`. -/
theorem lovelock_four_dim_ricci_scalar
    (A : Fin 4 → Fin 4 → LovelockJet (Fin 4) → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hSym : ∀ i j, A i j = A j i)
    (hNatural : ∀ (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockPolyMetric q 0)))
    (hDivCov : ∀ (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockCovDiv (lovelockPolyMetric q t) (fun y a b => A a b (lovelockPolyJet q t y)) 0 i = 0)
    (hNatLin : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * L = 1 → ∀ (J : LovelockJet (Fin 4)) (i j : Fin 4),
      A i j (lovelockLinearJet L J) = ∑ k, ∑ l, L k i * L l j * A k l J) :
    ∃ Λ α β : ℝ, ∀ Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b e f, Q a b e f = Q b a e f) →
      (∀ a b e f, Q a b e f = Q a b f e) → ∀ i j,
      A i j (lovelockPolyJet Q 0 0) = Λ * (if i = j then 1 else 0) +
        α * lovelockRicci (lovelockRiemannJet Q) i j +
          β * lovelockScalar (lovelockRiemannJet Q) * (if i = j then 1 else 0) := by
  obtain ⟨Λ, α, β, -, -, h⟩ := lovelock_four_dim_linear_part A hA hSym hNatural hDivCov hNatLin
  exact ⟨Λ, α, β, h⟩

/-- Lovelock's theorem on the normal slice in four dimensions: under the same
hypotheses `A_ij(δ, 0, Q) = Λ δ_ij + α G_ij(R(Q))`, with `G = Ric − ½ Scal δ` the
Einstein tensor of the curvature `R(Q)` of the second jet `Q`. -/
theorem lovelock_four_dim_einstein
    (A : Fin 4 → Fin 4 → LovelockJet (Fin 4) → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hSym : ∀ i j, A i j = A j i)
    (hNatural : ∀ (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockPolyMetric q 0)))
    (hDivCov : ∀ (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockCovDiv (lovelockPolyMetric q t) (fun y a b => A a b (lovelockPolyJet q t y)) 0 i = 0)
    (hNatLin : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * L = 1 → ∀ (J : LovelockJet (Fin 4)) (i j : Fin 4),
      A i j (lovelockLinearJet L J) = ∑ k, ∑ l, L k i * L l j * A k l J) :
    ∃ Λ α : ℝ, ∀ Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b e f, Q a b e f = Q b a e f) →
      (∀ a b e f, Q a b e f = Q a b f e) → ∀ i j,
      A i j (lovelockPolyJet Q 0 0) = Λ * (if i = j then 1 else 0) +
        α * lovelockEinstein (lovelockRiemannJet Q) i j := by
  obtain ⟨Λ, α, β, -, hLin, hQ⟩ := lovelock_four_dim_linear_part A hA hSym hNatural hDivCov hNatLin
  -- the divergence along the cubic metric `g_00 = 1 + x_1³/6` fixes `β = -α/2`
  have hDA : ∀ i j, HasFDerivAt (A i j) (fderiv ℝ (A i j) (lovelockPolyJet 0 0 0))
      (lovelockPolyJet 0 0 0) := fun i j =>
    ((hA i j).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hDiv : ∀ t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∀ a b c d j, t a b c d j = t b a c d j) → ∀ i, lovelockPolyDivergence A 0 t i = 0 :=
    fun t ht i => (lovelockPolyDivergence_eq_covDiv A 0 t i).trans (hDivCov 0 t ht i)
  let W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b e f =>
    (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0) * (if e = 1 then 1 else 0) *
      (if f = 1 then 1 else 0)
  have hdiv := lovelock_thirdJet_of_polyDivergence A (fun i j => fderiv ℝ (A i j) (lovelockPolyJet 0 0 0))
    0 hDA (hDiv) (fun a b c d j => W a b c d * (if j = 1 then 1 else 0))
    (fun a b c d j => by simp only [W]; ring) 1
  have hT : ∀ j : Fin 4, (fun a b e f => lovelockPolyThird
      (fun a b c d j => W a b c d * (if j = 1 then 1 else 0)) a b e f j) =
      fun a b e f => (if j = 1 then 1 else 0) * W a b e f := by
    intro j
    funext a b e f
    simp only [lovelockPolyThird, W]
    ring
  have hterm : ∀ j : Fin 4, fderiv ℝ (A 1 j) (lovelockPolyJet 0 0 0) ((0, 0, fun a b e f =>
      lovelockPolyThird (fun a b c d j => W a b c d * (if j = 1 then 1 else 0)) a b e f j) :
        LovelockJet (Fin 4)) =
      (if j = 1 then 1 else 0) * (α * lovelockRicci (lovelockRiemannJet W) 1 j +
        β * lovelockScalar (lovelockRiemannJet W) * (if (1 : Fin 4) = j then 1 else 0)) := by
    intro j
    rw [hT j]
    by_cases hj : j = 1
    · subst hj
      simp only [ite_true, one_mul]
      exact hLin W (fun a b e f => by simp only [W]; ring) (fun a b e f => by simp only [W]; ring) 1 1
    · have h0 : ((0, 0, fun a b e f => (if j = 1 then (1 : ℝ) else 0) * W a b e f) :
          LovelockJet (Fin 4)) = 0 := by
        simp only [hj, ite_false, zero_mul]
        rfl
      rw [h0, map_zero]
      simp [hj]
  rw [Finset.sum_congr rfl fun j _ => hterm j] at hdiv
  have hR11 : lovelockRicci (lovelockRiemannJet W) 1 1 = -1 / 2 := by
    norm_num [lovelockRicci, lovelockRiemannJet, W, Fin.sum_univ_four]
  have hS : lovelockScalar (lovelockRiemannJet W) = -1 := by
    norm_num [lovelockScalar, lovelockRicci, lovelockRiemannJet, W, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four] at hdiv
  norm_num [hR11, hS] at hdiv
  have hβ : β = -α / 2 := by linarith
  refine ⟨Λ, α, fun Q hab hef i j => ?_⟩
  rw [hQ Q hab hef i j, hβ]
  simp only [lovelockEinstein]
  ring

end Coelestis.GeneralRelativity
