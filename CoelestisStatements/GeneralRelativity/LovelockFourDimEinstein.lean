import CoelestisStatements.GeneralRelativity.LovelockNormalSliceReconstruction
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

/-! ### Contract definitions -/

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


/-- Diagonal sign matrix / permutation matrix. -/
noncomputable def lovelockPermMat (σ : Equiv.Perm ι) : Matrix ι ι ℝ :=
  fun p a => if p = σ a then 1 else 0

/-- Constant term: a `(0,2)`-array invariant under every orthogonal change of
coordinates, `S_ij = ∑ L_ki L_lj S_kl` whenever `Lᵀ L = 1`, is a multiple of `δ`. -/
theorem lovelock_invariant_two_tensor (S : ι → ι → ℝ)
    (hInv : ∀ L : Matrix ι ι ℝ, Lᵀ * L = 1 → ∀ i j, lovelockPull2 L S i j = S i j) :
    ∃ Λ : ℝ, ∀ i j, S i j = Λ * (if i = j then 1 else 0) := by
  sorry

omit [Fintype ι] [DecidableEq ι] in
/-- The normal-coordinate jet `g_{ab,ef} = −⅓(R_{aebf} + R_{afbe})` of an algebraic
curvature tensor `R` has curvature `R`. -/
theorem lovelock_riemannJet_normalJet (R : ι → ι → ι → ι → ℝ) (hR : LovelockCurvatureTensor R) :
    lovelockRiemannJet (lovelockNormalJetOfRiemann R) = R := by
  sorry

/-- The wedge `u ∧ v` of two covectors. -/
noncomputable def lovelockWedge (u v : ι → ℝ) (p q : ι) : ℝ := u p * v q - u q * v p

/-- The curvature tensor `(u ∧ v) ⊗ (u ∧ v)` of the plane spanned by `u`, `v`. -/
noncomputable def lovelockPlane (u v : ι → ℝ) (p q r s : ι) : ℝ :=
  lovelockWedge u v p q * lovelockWedge u v r s

/-- Pull-back of a covector. -/
noncomputable def lovelockVecPull (L : Matrix ι ι ℝ) (u : ι → ℝ) (a : ι) : ℝ := ∑ k, L k a * u k

/-- The curvature projection (antisymmetry in each pair, pair symmetry). -/
noncomputable def lovelockCurvProj (X : ι → ι → ι → ι → ℝ) (a b c d : ι) : ℝ :=
  (X a b c d - X b a c d - X a b d c + X b a d c + X c d a b - X d c a b - X c d b a + X d c b a) / 8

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

/-- A rotation by the angle with cosine `3/5` in the plane of coordinates `0`, `1`. -/
noncomputable def lovelockRot : Matrix (Fin 4) (Fin 4) ℝ :=
  !![3 / 5, -4 / 5, 0, 0; 4 / 5, 3 / 5, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- Invariant theory in four dimensions: a family of linear maps from 4-index
arrays to `(0,2)`-arrays that is equivariant under every orthogonal change on the
algebraic curvature tensors equals `α Ric(R) + β Scal(R) δ` on them. -/
theorem lovelock_curvature_classification
    (ℓ : Fin 4 → Fin 4 → (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hEquiv : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * L = 1 → ∀ R, LovelockCurvatureTensor R →
      ∀ i j, ℓ i j (lovelockPull4 L R) = lovelockPull2 L (fun k l => ℓ k l R) i j) :
    ∃ α β : ℝ, ∀ R, LovelockCurvatureTensor R → ∀ i j,
      ℓ i j R = α * lovelockRicci R i j + β * lovelockScalar R * (if i = j then 1 else 0) := by
  sorry

/-- A linear change of coordinates `x = L y` preserving `δ` maps the
normal slice to itself, `(δ, 0, Q) ↦ (δ, 0, L^*Q)`. -/
theorem lovelock_linearJet_polyJet (L : Matrix ι ι ℝ) (hL : Lᵀ * L = 1)
    (Q : ι → ι → ι → ι → ℝ) (hef : ∀ a b e f, Q a b e f = Q a b f e) :
    lovelockLinearJet L (lovelockPolyJet Q 0 0) = lovelockPolyJet (lovelockPull4 L Q) 0 0 := by
  sorry

/-- GR-15.24: naturality under the orthogonal linear changes makes the value of the
tensor at the flat jet a multiple of `δ`. -/
theorem lovelock_flat_eq_cosmological (A : ι → ι → LovelockJet ι → ℝ)
    (hNatLin : ∀ L : Matrix ι ι ℝ, Lᵀ * L = 1 → ∀ (J : LovelockJet ι) (i j : ι),
      A i j (lovelockLinearJet L J) = ∑ k, ∑ l, L k i * L l j * A k l J) :
    ∃ Λ : ℝ, ∀ i j, A i j (lovelockPolyJet 0 0 0) = Λ * (if i = j then 1 else 0) := by
  sorry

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
  sorry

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
  sorry

end Coelestis.GeneralRelativity
