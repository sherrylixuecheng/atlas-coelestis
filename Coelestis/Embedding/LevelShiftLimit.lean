import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Order.Field
import Coelestis.Embedding.ProjectionEmbedding

/-!
# Level-shift limit `μ → ∞` for a projector that need not commute with `F` (proof)

Proofs of the statements in `CoelestisStatements/Embedding/LevelShiftLimit.lean`, under the same
names.

**Theory.** In projection-based embedding the Fock matrix `F` is replaced by the level-shifted
operator `F_μ = F + μ P` (`projectionLevelShift`, EM-09), where `P` projects onto the occupied
environment orbitals. EM-09 treats the case `F P = P F`, where the shift is exact for every `μ`.
Here `P` is **not** assumed to commute with `F`. Then the shift is exact only in the limit: the
lowest level of `F_μ` increases with `μ` and converges, as `μ → ∞`, to the lowest level of the
compression `(1 − P) F (1 − P)` restricted to the active space `K = ker P`.
The limit is this compression. It is not the Huzinaga operator `F − ½ (F P + P F)`, which is a
different object and is not treated here.

**Setting and assumptions.**
* `F : Matrix n n 𝕜` over `𝕜 = ℝ` or `ℂ`, `n` finite. In the physical setting `F` is Hermitian.
  The Rayleigh form below uses only the real part of `v† F v`, so no hypothesis on `F` is needed.
  For Hermitian `F` the infima below are the lowest eigenvalues (Rayleigh–Ritz). That
  identification is standard but is not proved in this file.
* `P` is an orthogonal projector: `hP : P.IsHermitian` and `hPP : P * P = P`. It need not commute
  with `F`.
* `hK : ∃ v, v ≠ 0 ∧ P *ᵥ v = 0`: the active space `K = ker P` is nonzero.
* `F_μ = F + μ P`, with `μ : ℝ`.

**Definitions (lowest level as an infimum of Rayleigh quotients).**
* `rayleighForm A v = Re (v† A v)` and `rayleighNormSq v = Re (v† v) = ‖v‖²`.
* `rayleighMin A = ⨅_{v ≠ 0} rayleighForm A v / rayleighNormSq v`, the lowest Rayleigh value.
* `compressedRayleighMin F P = ⨅_{v ≠ 0, P v = 0} rayleighForm ((1 − P) F (1 − P)) v / ‖v‖²`,
  the lowest Rayleigh value `λ_K` of the compression on `K`.
* `fockOpNorm F = ‖F‖`, the operator norm of `F` on Euclidean space `EuclideanSpace 𝕜 n`
  (the spectral norm).

**Results.**
1. `levelShift_rayleighMin_monotone`: `μ ↦ rayleighMin F_μ` is monotone (nondecreasing).
2. `levelShift_rayleighMin_le_compressed`: `rayleighMin F_μ ≤ λ_K` for every `μ`.
3. `levelShift_rayleighMin_lower_bound` (explicit rate): with `c = ‖F‖`, for every `μ > 2c`,
   `λ_K − c² / (μ − 2c) ≤ rayleighMin F_μ`. So `C = ‖F‖²` and `μ₀ = 2‖F‖`.
4. `levelShift_rayleighMin_tendsto`: `rayleighMin F_μ → λ_K` as `μ → ∞`.

**Proof sketch.** Write `v = k + p` with `p = P v` and `k = v − p ∈ K`. Since `P` is Hermitian and
idempotent, `k ⟂ p`, `‖v‖² = ‖k‖² + ‖p‖²` and `Re v† P v = ‖p‖²`. So
`Re v† F_μ v = Re k† F k + Re p† F p + 2-cross terms + μ ‖p‖²`. On `K` the compression and `F` give
the same form, so `Re k† F k ≥ λ_K ‖k‖²`. Cauchy–Schwarz gives `Re p† F p ≥ −c ‖p‖²` and each cross
term `≥ −c ‖k‖ ‖p‖`; also `λ_K ≤ c`. With `a = ‖k‖`, `b = ‖p‖`, `d = μ − 2c > 0`,
`ε = c² / d`, the remaining inequality reduces to
`ε a² − 2 c a b + d b² ≥ 0`, which holds because `d (ε a² − 2 c a b + d b²) = (c a − d b)²`.
Monotonicity and the upper bound are pointwise inequalities of Rayleigh quotients; the limit
follows by squeezing between `λ_K − c² / (μ − 2c)` and `λ_K`.

**Not covered.** Convergence of the higher eigenvalues and of the eigenvectors (that needs
Courant–Fischer or Weyl's inequalities); the identification of the infima with Mathlib's
`IsHermitian.eigenvalues`; the sharp rate (the constant `c² / (μ − 2c)` is explicit but not
optimal); the Huzinaga operator `F − ½ (F P + P F)`; infinite-dimensional (continuum) versions.

Source: Manby, Stella, Goodpaster, Miller 2012 (doi 10.1021/ct300544e, the EM-09 source) for the
level-shift operator; the statement and the explicit rate here were derived for this file, and a
literature source for the limit theorem is still to be checked.

Catalogue id: EM-15 (extension of EM-09). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.Embedding

open Matrix Filter Topology

/-- Real part of the Rayleigh numerator `v† A v = star v ⬝ᵥ (A *ᵥ v)`. -/
noncomputable def rayleighForm {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    (A : Matrix n n 𝕜) (v : n → 𝕜) : ℝ :=
  RCLike.re (star v ⬝ᵥ (A *ᵥ v))

/-- Squared Euclidean norm `‖v‖² = Re (v† v)`, the Rayleigh denominator. -/
noncomputable def rayleighNormSq {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    (v : n → 𝕜) : ℝ :=
  RCLike.re (star v ⬝ᵥ v)

/-- Lowest Rayleigh value of `A`: the infimum of `Re (v† A v) / ‖v‖²` over nonzero `v`. -/
noncomputable def rayleighMin {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    (A : Matrix n n 𝕜) : ℝ :=
  ⨅ v : {v : n → 𝕜 // v ≠ 0}, rayleighForm A v.1 / rayleighNormSq v.1

/-- Lowest Rayleigh value `λ_K` of the compression `(1 − P) F (1 − P)` restricted to the active
space `K = ker P`: the infimum of its Rayleigh quotient over nonzero `v` with `P v = 0`. -/
noncomputable def compressedRayleighMin {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (F P : Matrix n n 𝕜) : ℝ :=
  ⨅ v : {v : n → 𝕜 // v ≠ 0 ∧ P *ᵥ v = 0},
    rayleighForm ((1 - P) * F * (1 - P)) v.1 / rayleighNormSq v.1

/-- Operator (spectral) norm of `A` acting on Euclidean space `EuclideanSpace 𝕜 n`. -/
noncomputable def fockOpNorm {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A‖

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

private lemma normSq_eq (v : n → 𝕜) :
    rayleighNormSq v = ‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 n)‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), EuclideanSpace.inner_toLp_toLp, dotProduct_comm,
    rayleighNormSq]

private lemma rayleighNormSq_nonneg (v : n → 𝕜) : 0 ≤ rayleighNormSq v := by
  rw [normSq_eq]
  exact sq_nonneg _

private lemma rayleighNormSq_pos {v : n → 𝕜} (hv : v ≠ 0) : 0 < rayleighNormSq v := by
  rw [normSq_eq]
  have hne : (WithLp.toLp 2 v : EuclideanSpace 𝕜 n) ≠ 0 := fun h =>
    hv (WithLp.toLp_injective 2 (by rw [h]; rfl))
  exact pow_pos (norm_pos_iff.mpr hne) 2

/-- For Hermitian `H`, `v† (H w) = (H v)† w`. -/
private lemma herm_dot (H : Matrix n n 𝕜) (hH : H.IsHermitian) (x y : n → 𝕜) :
    star x ⬝ᵥ (H *ᵥ y) = star (H *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, star_mulVec, hH.eq]

private lemma rayleighForm_shift (F P : Matrix n n 𝕜) (μ : ℝ) (v : n → 𝕜) :
    rayleighForm (projectionLevelShift F P μ) v = rayleighForm F v + μ * rayleighForm P v := by
  simp only [rayleighForm, projectionLevelShift, add_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, map_add, RCLike.re_ofReal_mul]

/-- For an orthogonal projector, `Re (v† P v) = ‖P v‖²`. -/
private lemma rayleighForm_proj (P : Matrix n n 𝕜) (hP : P.IsHermitian) (hPP : P * P = P)
    (v : n → 𝕜) : rayleighForm P v = rayleighNormSq (P *ᵥ v) := by
  rw [rayleighForm, rayleighNormSq, ← herm_dot P hP, mulVec_mulVec, hPP]

variable [DecidableEq n]

/-- Cauchy–Schwarz with the operator norm: `‖x† A y‖ ≤ ‖A‖ ‖x‖ ‖y‖`. -/
private lemma norm_cross_le (A : Matrix n n 𝕜) (x y : n → 𝕜) :
    ‖star x ⬝ᵥ (A *ᵥ y)‖ ≤ fockOpNorm A * ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 n)‖ *
      ‖(WithLp.toLp 2 y : EuclideanSpace 𝕜 n)‖ := by
  have h : star x ⬝ᵥ (A *ᵥ y) = inner 𝕜 (WithLp.toLp 2 x : EuclideanSpace 𝕜 n)
      (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A (WithLp.toLp 2 y)) := by
    rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp]
    exact dotProduct_comm _ _
  rw [h]
  have hT := (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A).le_opNorm (WithLp.toLp 2 y)
  have hx := norm_nonneg (WithLp.toLp 2 x : EuclideanSpace 𝕜 n)
  calc _ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 n)‖ *
        ‖Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A (WithLp.toLp 2 y)‖ := norm_inner_le_norm _ _
    _ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 n)‖ *
        (‖Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A‖ *
          ‖(WithLp.toLp 2 y : EuclideanSpace 𝕜 n)‖) := mul_le_mul_of_nonneg_left hT hx
    _ = _ := by rw [fockOpNorm]; ring

private lemma abs_rayleighForm_le (A : Matrix n n 𝕜) (v : n → 𝕜) :
    |rayleighForm A v| ≤ fockOpNorm A * rayleighNormSq v := by
  rw [rayleighForm, normSq_eq]
  exact (RCLike.abs_re_le_norm _).trans ((norm_cross_le A v v).trans (le_of_eq (by ring)))

private lemma bddBelow_rayleigh (A : Matrix n n 𝕜) (p : (n → 𝕜) → Prop)
    (hp : ∀ v, p v → v ≠ 0) :
    BddBelow (Set.range fun v : {v : n → 𝕜 // p v} => rayleighForm A v.1 / rayleighNormSq v.1) := by
  refine ⟨-fockOpNorm A, ?_⟩
  rintro _ ⟨v, rfl⟩
  show -fockOpNorm A ≤ rayleighForm A v.1 / rayleighNormSq v.1
  rw [le_div_iff₀ (rayleighNormSq_pos (hp v.1 v.2)), neg_mul]
  exact (abs_le.mp (abs_rayleighForm_le A v.1)).1

/-- On `K = ker P` the compression `(1 − P) F (1 − P)` and `F` have the same Rayleigh form. -/
private lemma rayleighForm_compress (F P : Matrix n n 𝕜) (hP : P.IsHermitian) {v : n → 𝕜}
    (hPv : P *ᵥ v = 0) : rayleighForm ((1 - P) * F * (1 - P)) v = rayleighForm F v := by
  have hQ : (1 - P).IsHermitian := isHermitian_one.sub hP
  have hQv : (1 - P) *ᵥ v = v := by rw [sub_mulVec, one_mulVec, hPv, sub_zero]
  rw [rayleighForm, rayleighForm, ← mulVec_mulVec, ← mulVec_mulVec, hQv, herm_dot _ hQ, hQv]

end Helpers

/-- **Monotonicity.** For an orthogonal projector `P` (Hermitian, idempotent, not assumed to commute
with `F`), the lowest Rayleigh value of `F_μ = F + μ P` is nondecreasing in `μ`. -/
theorem levelShift_rayleighMin_monotone {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (F P : Matrix n n 𝕜) (hP : P.IsHermitian) (hPP : P * P = P) :
    Monotone fun μ : ℝ => rayleighMin (projectionLevelShift F P μ) := by
  intro μ μ' hμμ'
  show rayleighMin (projectionLevelShift F P μ) ≤ rayleighMin (projectionLevelShift F P μ')
  unfold rayleighMin
  refine ciInf_mono
    (bddBelow_rayleigh (projectionLevelShift F P μ) (fun v => v ≠ 0) fun _ h => h) fun v => ?_
  show rayleighForm (projectionLevelShift F P μ) v.1 / rayleighNormSq v.1 ≤
    rayleighForm (projectionLevelShift F P μ') v.1 / rayleighNormSq v.1
  rw [div_le_div_iff_of_pos_right (rayleighNormSq_pos v.2), rayleighForm_shift,
    rayleighForm_shift, rayleighForm_proj P hP hPP]
  have hN := rayleighNormSq_nonneg (P *ᵥ v.1)
  nlinarith

/-- **Upper bound by the compression.** If `P` is Hermitian and `K = ker P ≠ 0`, then for every
shift `μ` the lowest Rayleigh value of `F_μ = F + μ P` is at most `λ_K`, the lowest Rayleigh value of
`(1 − P) F (1 − P)` on `K`. -/
theorem levelShift_rayleighMin_le_compressed {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (F P : Matrix n n 𝕜) (hP : P.IsHermitian)
    (hK : ∃ v : n → 𝕜, v ≠ 0 ∧ P *ᵥ v = 0) (μ : ℝ) :
    rayleighMin (projectionLevelShift F P μ) ≤ compressedRayleighMin F P := by
  obtain ⟨k₀, hk₀, hPk₀⟩ := hK
  have : Nonempty {v : n → 𝕜 // v ≠ 0 ∧ P *ᵥ v = 0} := ⟨⟨k₀, hk₀, hPk₀⟩⟩
  unfold compressedRayleighMin
  refine le_ciInf fun v => ?_
  show rayleighMin (projectionLevelShift F P μ) ≤
    rayleighForm ((1 - P) * F * (1 - P)) v.1 / rayleighNormSq v.1
  have hle : rayleighMin (projectionLevelShift F P μ) ≤
      rayleighForm (projectionLevelShift F P μ) v.1 / rayleighNormSq v.1 :=
    ciInf_le (bddBelow_rayleigh (projectionLevelShift F P μ) (fun v => v ≠ 0) fun _ h => h)
      ⟨v.1, v.2.1⟩
  have hP0 : rayleighForm P v.1 = 0 := by rw [rayleighForm, v.2.2, dotProduct_zero, map_zero]
  rw [rayleighForm_shift, hP0, mul_zero, add_zero] at hle
  rw [rayleighForm_compress F P hP v.2.2]
  exact hle

/-- **Explicit rate.** Let `P` be an orthogonal projector (not assumed to commute with `F`) with
`K = ker P ≠ 0`, and let `c = ‖F‖` be the operator norm of `F`. For every `μ > 2c`,
`λ_K − c² / (μ − 2c) ≤ rayleighMin (F + μ P)`, where `λ_K = compressedRayleighMin F P`. -/
theorem levelShift_rayleighMin_lower_bound {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (F P : Matrix n n 𝕜) (hP : P.IsHermitian) (hPP : P * P = P)
    (hK : ∃ v : n → 𝕜, v ≠ 0 ∧ P *ᵥ v = 0) (μ : ℝ) (hμ : 2 * fockOpNorm F < μ) :
    compressedRayleighMin F P - fockOpNorm F ^ 2 / (μ - 2 * fockOpNorm F) ≤
      rayleighMin (projectionLevelShift F P μ) := by
  obtain ⟨k₀, hk₀, hPk₀⟩ := hK
  have : Nonempty {v : n → 𝕜 // v ≠ 0} := ⟨⟨k₀, hk₀⟩⟩
  have hd : 0 < μ - 2 * fockOpNorm F := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = fockOpNorm F ^ 2 / (μ - 2 * fockOpNorm F) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; exact div_nonneg (sq_nonneg _) hd.le
  have hεd : ε * (μ - 2 * fockOpNorm F) = fockOpNorm F ^ 2 := by
    rw [hε]; exact div_mul_cancel₀ _ hd.ne'
  rw [← hε]
  have hbddK := bddBelow_rayleigh ((1 - P) * F * (1 - P)) (fun v => v ≠ 0 ∧ P *ᵥ v = 0)
    fun _ h => h.1
  -- `λ_K ≤ ‖F‖`
  have hlamc : compressedRayleighMin F P ≤ fockOpNorm F := by
    have h1 : compressedRayleighMin F P ≤
        rayleighForm ((1 - P) * F * (1 - P)) k₀ / rayleighNormSq k₀ :=
      ciInf_le hbddK ⟨k₀, hk₀, hPk₀⟩
    rw [rayleighForm_compress F P hP hPk₀] at h1
    have h2 := (abs_le.mp (abs_rayleighForm_le F k₀)).2
    have h3 : rayleighForm F k₀ / rayleighNormSq k₀ ≤ fockOpNorm F :=
      (div_le_iff₀ (rayleighNormSq_pos hk₀)).mpr h2
    linarith
  -- `λ_K ‖k‖² ≤ Re (k† F k)` on `K`
  have hKbound : ∀ k : n → 𝕜, P *ᵥ k = 0 →
      compressedRayleighMin F P * rayleighNormSq k ≤ rayleighForm F k := by
    intro k hPk
    by_cases hk : k = 0
    · subst hk
      simp [rayleighForm, rayleighNormSq]
    · have h1 : compressedRayleighMin F P ≤
          rayleighForm ((1 - P) * F * (1 - P)) k / rayleighNormSq k :=
        ciInf_le hbddK ⟨k, hk, hPk⟩
      rw [rayleighForm_compress F P hP hPk] at h1
      exact (le_div_iff₀ (rayleighNormSq_pos hk)).mp h1
  unfold rayleighMin
  refine le_ciInf fun w => ?_
  obtain ⟨v, hv⟩ := w
  show compressedRayleighMin F P - ε ≤
    rayleighForm (projectionLevelShift F P μ) v / rayleighNormSq v
  rw [le_div_iff₀ (rayleighNormSq_pos hv)]
  -- split `v = k + p` with `p = P v ∈ range P` and `k ∈ ker P`
  obtain ⟨p, hp⟩ : ∃ p : n → 𝕜, p = P *ᵥ v := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : n → 𝕜, k = v - p := ⟨_, rfl⟩
  have hPk : P *ᵥ k = 0 := by
    rw [hk, mulVec_sub, hp, mulVec_mulVec, hPP, sub_self]
  have hPp : P *ᵥ p = p := by rw [hp, mulVec_mulVec, hPP]
  have hvkp : v = k + p := by rw [hk, sub_add_cancel]
  have hkp : star k ⬝ᵥ p = 0 := by
    rw [← hPp, herm_dot P hP, hPk, star_zero, zero_dotProduct]
  have hpk : star p ⬝ᵥ k = 0 := by
    rw [← hPp, ← herm_dot P hP, hPk, dotProduct_zero]
  have hdot : star (k + p) ⬝ᵥ (k + p) = star k ⬝ᵥ k + star p ⬝ᵥ p := by
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, hkp, hpk, add_zero, zero_add]
  have hnorm : rayleighNormSq v = rayleighNormSq k + rayleighNormSq p := by
    rw [rayleighNormSq, rayleighNormSq, rayleighNormSq, hvkp, hdot, map_add]
  have hexp : star (k + p) ⬝ᵥ (F *ᵥ (k + p)) = star k ⬝ᵥ (F *ᵥ k) + star k ⬝ᵥ (F *ᵥ p) +
      (star p ⬝ᵥ (F *ᵥ k) + star p ⬝ᵥ (F *ᵥ p)) := by
    rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add]
  have hform : rayleighForm (projectionLevelShift F P μ) v =
      rayleighForm F k + rayleighForm F p + RCLike.re (star k ⬝ᵥ (F *ᵥ p)) +
        RCLike.re (star p ⬝ᵥ (F *ᵥ k)) + μ * rayleighNormSq p := by
    rw [rayleighForm_shift, rayleighForm_proj P hP hPP, ← hp, rayleighForm, hvkp, hexp]
    simp only [map_add, rayleighForm]
    ring
  -- the four estimates
  have hNk := normSq_eq k
  have hNp := normSq_eq p
  have h1 := hKbound k hPk
  have h2 := (abs_le.mp (abs_rayleighForm_le F p)).1
  have h3 := (abs_le.mp ((RCLike.abs_re_le_norm (star k ⬝ᵥ (F *ᵥ p))).trans
    (norm_cross_le F k p))).1
  have h4 := (abs_le.mp ((RCLike.abs_re_le_norm (star p ⬝ᵥ (F *ᵥ k))).trans
    (norm_cross_le F p k))).1
  rw [hNk] at h1
  rw [hNp] at h2
  rw [hform, hnorm, hNk, hNp]
  -- the quadratic form `ε a² − 2 c a b + d b²` is nonnegative
  have hsq : (μ - 2 * fockOpNorm F) *
      (ε * ‖(WithLp.toLp 2 k : EuclideanSpace 𝕜 n)‖ ^ 2 -
        2 * fockOpNorm F * ‖(WithLp.toLp 2 k : EuclideanSpace 𝕜 n)‖ *
          ‖(WithLp.toLp 2 p : EuclideanSpace 𝕜 n)‖ +
        (μ - 2 * fockOpNorm F) * ‖(WithLp.toLp 2 p : EuclideanSpace 𝕜 n)‖ ^ 2) =
      (fockOpNorm F * ‖(WithLp.toLp 2 k : EuclideanSpace 𝕜 n)‖ -
        (μ - 2 * fockOpNorm F) * ‖(WithLp.toLp 2 p : EuclideanSpace 𝕜 n)‖) ^ 2 := by
    linear_combination ‖(WithLp.toLp 2 k : EuclideanSpace 𝕜 n)‖ ^ 2 * hεd
  have hkey : 0 ≤ ε * ‖(WithLp.toLp 2 k : EuclideanSpace 𝕜 n)‖ ^ 2 -
      2 * fockOpNorm F * ‖(WithLp.toLp 2 k : EuclideanSpace 𝕜 n)‖ *
        ‖(WithLp.toLp 2 p : EuclideanSpace 𝕜 n)‖ +
      (μ - 2 * fockOpNorm F) * ‖(WithLp.toLp 2 p : EuclideanSpace 𝕜 n)‖ ^ 2 := by
    nlinarith [hsq, sq_nonneg (fockOpNorm F * ‖(WithLp.toLp 2 k : EuclideanSpace 𝕜 n)‖ -
      (μ - 2 * fockOpNorm F) * ‖(WithLp.toLp 2 p : EuclideanSpace 𝕜 n)‖), hd]
  have hx1 := mul_nonneg (sub_nonneg.mpr hlamc)
    (sq_nonneg ‖(WithLp.toLp 2 p : EuclideanSpace 𝕜 n)‖)
  have hx2 := mul_nonneg hε0 (sq_nonneg ‖(WithLp.toLp 2 p : EuclideanSpace 𝕜 n)‖)
  nlinarith [h1, h2, h3, h4, hkey, hx1, hx2]

/-- **The level-shift limit.** Let `P` be an orthogonal projector (Hermitian, idempotent, not assumed
to commute with `F`) with `K = ker P ≠ 0`. Then the lowest Rayleigh value of `F_μ = F + μ P`
converges, as `μ → ∞`, to `λ_K`, the lowest Rayleigh value of the compression `(1 − P) F (1 − P)`
on `K`. -/
theorem levelShift_rayleighMin_tendsto {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (F P : Matrix n n 𝕜) (hP : P.IsHermitian) (hPP : P * P = P)
    (hK : ∃ v : n → 𝕜, v ≠ 0 ∧ P *ᵥ v = 0) :
    Tendsto (fun μ : ℝ => rayleighMin (projectionLevelShift F P μ)) atTop
      (𝓝 (compressedRayleighMin F P)) := by
  have hden : Tendsto (fun μ : ℝ => μ - 2 * fockOpNorm F) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b + 2 * fockOpNorm F, fun a ha => by
      show b ≤ a - 2 * fockOpNorm F
      linarith⟩
  have hgap : Tendsto (fun μ : ℝ => fockOpNorm F ^ 2 / (μ - 2 * fockOpNorm F)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hconst : Tendsto (fun _ : ℝ => compressedRayleighMin F P) atTop
      (𝓝 (compressedRayleighMin F P)) := tendsto_const_nhds
  have hlow := hconst.sub hgap
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hconst ?_ ?_
  · filter_upwards [eventually_gt_atTop (2 * fockOpNorm F)] with μ hμ
    exact levelShift_rayleighMin_lower_bound F P hP hPP hK μ hμ
  · exact Eventually.of_forall fun μ => levelShift_rayleighMin_le_compressed F P hP hK μ

end Coelestis.Embedding
