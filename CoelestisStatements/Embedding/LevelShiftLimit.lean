import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Order.Field
import CoelestisStatements.Embedding.ProjectionEmbedding

/-!
# Level-shift limit `μ → ∞` for a projector that need not commute with `F` (statement)

Statements only, proved by `sorry`; the proofs are in `Coelestis/Embedding/LevelShiftLimit.lean`
under the same names.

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

/-- **Monotonicity.** For an orthogonal projector `P` (Hermitian, idempotent, not assumed to commute
with `F`), the lowest Rayleigh value of `F_μ = F + μ P` is nondecreasing in `μ`. -/
theorem levelShift_rayleighMin_monotone {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (F P : Matrix n n 𝕜) (hP : P.IsHermitian) (hPP : P * P = P) :
    Monotone fun μ : ℝ => rayleighMin (projectionLevelShift F P μ) := by
  sorry

/-- **Upper bound by the compression.** If `P` is Hermitian and `K = ker P ≠ 0`, then for every
shift `μ` the lowest Rayleigh value of `F_μ = F + μ P` is at most `λ_K`, the lowest Rayleigh value of
`(1 − P) F (1 − P)` on `K`. -/
theorem levelShift_rayleighMin_le_compressed {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (F P : Matrix n n 𝕜) (hP : P.IsHermitian)
    (hK : ∃ v : n → 𝕜, v ≠ 0 ∧ P *ᵥ v = 0) (μ : ℝ) :
    rayleighMin (projectionLevelShift F P μ) ≤ compressedRayleighMin F P := by
  sorry

/-- **Explicit rate.** Let `P` be an orthogonal projector (not assumed to commute with `F`) with
`K = ker P ≠ 0`, and let `c = ‖F‖` be the operator norm of `F`. For every `μ > 2c`,
`λ_K − c² / (μ − 2c) ≤ rayleighMin (F + μ P)`, where `λ_K = compressedRayleighMin F P`. -/
theorem levelShift_rayleighMin_lower_bound {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (F P : Matrix n n 𝕜) (hP : P.IsHermitian) (hPP : P * P = P)
    (hK : ∃ v : n → 𝕜, v ≠ 0 ∧ P *ᵥ v = 0) (μ : ℝ) (hμ : 2 * fockOpNorm F < μ) :
    compressedRayleighMin F P - fockOpNorm F ^ 2 / (μ - 2 * fockOpNorm F) ≤
      rayleighMin (projectionLevelShift F P μ) := by
  sorry

/-- **The level-shift limit.** Let `P` be an orthogonal projector (Hermitian, idempotent, not assumed
to commute with `F`) with `K = ker P ≠ 0`. Then the lowest Rayleigh value of `F_μ = F + μ P`
converges, as `μ → ∞`, to `λ_K`, the lowest Rayleigh value of the compression `(1 − P) F (1 − P)`
on `K`. -/
theorem levelShift_rayleighMin_tendsto {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (F P : Matrix n n 𝕜) (hP : P.IsHermitian) (hPP : P * P = P)
    (hK : ∃ v : n → 𝕜, v ≠ 0 ∧ P *ᵥ v = 0) :
    Tendsto (fun μ : ℝ => rayleighMin (projectionLevelShift F P μ)) atTop
      (𝓝 (compressedRayleighMin F P)) := by
  sorry

end Coelestis.Embedding
