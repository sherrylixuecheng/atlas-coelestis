import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Mean degree ≤ λ_max ≤ maximum degree for Hückel graphs (CG-14 extension)

For a finite simple graph `G` on a nonempty vertex type `V` (vertices = atoms, edges = bonds of
the hydrogen-suppressed skeleton, `n = |V| ≥ 1`) with real adjacency matrix `A = G.adjMatrix ℝ`,
the largest adjacency eigenvalue (the top Hückel level in units of `β`, with `α = 0`) satisfies

  `2 |E| / n ≤ λ_max(A) ≤ Δ(G)`,

where `2 |E| / n` is the mean degree and `Δ(G) = G.maxDegree` the maximum degree. Equality on the
left holds exactly when `G` is regular.

Definition of `λ_max` used here: for a real Hermitian (symmetric) matrix `A` indexed by a
nonempty finite type, `hermitianLambdaMax hA` is the largest of Mathlib's eigenvalues
`hA.eigenvalues : V → ℝ` (`Matrix.IsHermitian.eigenvalues`), taken as `Finset.univ.sup'`.
`adjLambdaMax G` is this number for `A = G.adjMatrix ℝ`. No Rayleigh-quotient supremum is used as
a definition; the Rayleigh bound `vᵀ A v ≤ λ_max · vᵀ v` is proved as a theorem.

Results:
* `eigenvalue_le_hermitianLambdaMax`: every eigenvalue is at most `λ_max`.
* `dotProduct_mulVec_le_hermitianLambdaMax_mul`: Rayleigh bound `vᵀ A v ≤ λ_max · vᵀ v` for every
  real vector `v`.
* `mulVec_eq_smul_of_dotProduct_mulVec_eq`: equality in the Rayleigh bound forces
  `A v = λ_max v`.
* `abs_le_maxDegree_of_mulVec_eq_smul`: every real eigenvalue `μ` of `A` (with a nonzero real
  eigenvector) has `|μ| ≤ Δ(G)`; `abs_eigenvalue_le_maxDegree` specializes this to Mathlib's
  eigenvalues.
* `adjLambdaMax_le_maxDegree`: `λ_max ≤ Δ(G)`.
* `averageDegree_le_adjLambdaMax`: `2 |E| / n ≤ λ_max`.
* `adjLambdaMax_eq_of_isRegularOfDegree`: a `d`-regular graph has `λ_max = d`.
* `averageDegree_eq_adjLambdaMax_iff`: `2 |E| / n = λ_max` iff `G` is regular.

Setting and assumptions: a finite vertex type with decidable equality; a simple graph (no loops,
no multiple bonds, all Coulomb integrals equal, all resonance integrals equal); `Nonempty V`
(`n ≥ 1`) as an explicit instance hypothesis, needed for `λ_max` to exist.

Proof sketch: expand a vector in Mathlib's orthonormal eigenvector basis `b`; then
`vᵀ A v = Σ_i λ_i ⟨b_i, v⟩² ≤ λ_max Σ_i ⟨b_i, v⟩² = λ_max vᵀ v`, with equality only if every
coefficient on an eigenvalue below `λ_max` vanishes, so `A v = λ_max v`. With `v = 1`,
`1ᵀ A 1 = Σ deg = 2|E|` and `1ᵀ 1 = n`. For the upper bound take an entry `w_j` of an
eigenvector of maximal modulus: `|μ| |w_j| = |Σ_{u ~ j} w_u| ≤ deg(j) |w_j| ≤ Δ |w_j|`.
If `2|E|/n = λ_max`, the all-ones vector is an eigenvector, so every degree equals `λ_max`.

Version: the classical bounds for the unweighted adjacency matrix (attributed in the triage
specification to Collatz and Sinogowitz; source to be checked).

Not covered: connectedness and Perron–Frobenius statements (positivity or simplicity of the
top eigenvector), the equality case `λ_max = Δ` (regular components), the lower bound
`λ_min ≥ -Δ` with bipartite equality beyond the absolute-value bound, the sharper bound
`λ_max ≥ √(Σ deg² / n)`, weighted (heteroatom) Hückel matrices.

Catalogue id: CG-102 (extension of CG-14). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open SimpleGraph Finset Matrix
open scoped RealInnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The largest eigenvalue `λ_max` of a real Hermitian matrix on a nonempty index type: the
maximum of Mathlib's `Matrix.IsHermitian.eigenvalues`. -/
noncomputable def hermitianLambdaMax [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

/-- Every eigenvalue is at most `λ_max`. -/
theorem eigenvalue_le_hermitianLambdaMax [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (i : V) : hA.eigenvalues i ≤ hermitianLambdaMax hA :=
  Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)

/-- The real inner product on `EuclideanSpace ℝ V` is the dot product of the coordinates. -/
private lemma real_inner_eq_dotProduct (x y : EuclideanSpace ℝ V) :
    ⟪x, y⟫ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Mathlib's eigenvectors are eigenvectors of the Euclidean linear map of the matrix. -/
private lemma toEuclideanLin_eigenvectorBasis {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) :
    Matrix.toEuclideanLin A (hA.eigenvectorBasis i) = hA.eigenvalues i • hA.eigenvectorBasis i := by
  show WithLp.toLp 2 (A *ᵥ WithLp.ofLp (hA.eigenvectorBasis i)) = _
  exact congrArg (WithLp.toLp 2) (hA.mulVec_eigenvectorBasis i)

/-- Spectral expansion of the quadratic form: `⟨x, A x⟩ = Σ_i λ_i ⟨b_i, x⟩²`. -/
private lemma inner_toEuclideanLin_eq_sum {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ V) :
    ⟪x, Matrix.toEuclideanLin A x⟫ =
      ∑ i, hA.eigenvalues i * ⟪hA.eigenvectorBasis i, x⟫ ^ 2 := by
  have hT : (Matrix.toEuclideanLin A).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rw [← hA.eigenvectorBasis.sum_inner_mul_inner x (Matrix.toEuclideanLin A x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hT (hA.eigenvectorBasis i) x, toEuclideanLin_eigenvectorBasis hA i, real_inner_smul_left,
    real_inner_comm (hA.eigenvectorBasis i) x]
  ring

/-- Parseval: `⟨x, x⟩ = Σ_i ⟨b_i, x⟩²`. -/
private lemma inner_self_eq_sum {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : EuclideanSpace ℝ V) :
    ⟪x, x⟫ = ∑ i, ⟪hA.eigenvectorBasis i, x⟫ ^ 2 := by
  rw [← hA.eigenvectorBasis.sum_inner_mul_inner x x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (hA.eigenvectorBasis i) x]
  ring

/-- Rayleigh bound: `vᵀ A v ≤ λ_max · vᵀ v` for every real vector `v`. -/
theorem dotProduct_mulVec_le_hermitianLambdaMax_mul [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (v : V → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ hermitianLambdaMax hA * (v ⬝ᵥ v) := by
  obtain ⟨x, rfl⟩ : ∃ x : EuclideanSpace ℝ V, WithLp.ofLp x = v := ⟨WithLp.toLp 2 v, rfl⟩
  have hLHS : WithLp.ofLp x ⬝ᵥ (A *ᵥ WithLp.ofLp x) = ⟪x, Matrix.toEuclideanLin A x⟫ :=
    (real_inner_eq_dotProduct x (Matrix.toEuclideanLin A x)).symm
  rw [hLHS, ← real_inner_eq_dotProduct, inner_toEuclideanLin_eq_sum hA, inner_self_eq_sum hA,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (eigenvalue_le_hermitianLambdaMax hA i) (sq_nonneg _)

/-- Equality case of the Rayleigh bound: if `vᵀ A v = λ_max · vᵀ v` then `A v = λ_max v`. -/
theorem mulVec_eq_smul_of_dotProduct_mulVec_eq [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (v : V → ℝ)
    (hEq : v ⬝ᵥ (A *ᵥ v) = hermitianLambdaMax hA * (v ⬝ᵥ v)) :
    A *ᵥ v = hermitianLambdaMax hA • v := by
  obtain ⟨x, rfl⟩ : ∃ x : EuclideanSpace ℝ V, WithLp.ofLp x = v := ⟨WithLp.toLp 2 v, rfl⟩
  have hQuad : ⟪x, Matrix.toEuclideanLin A x⟫ = hermitianLambdaMax hA * ⟪x, x⟫ := by
    rw [real_inner_eq_dotProduct, real_inner_eq_dotProduct]
    exact hEq
  rw [inner_toEuclideanLin_eq_sum hA, inner_self_eq_sum hA, Finset.mul_sum] at hQuad
  have hSumZero : ∑ i, (hermitianLambdaMax hA - hA.eigenvalues i) *
      ⟪hA.eigenvectorBasis i, x⟫ ^ 2 = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hTermZero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (eigenvalue_le_hermitianLambdaMax hA i)) (sq_nonneg _)).mp hSumZero
  have hCoeff : ∀ i, ⟪hA.eigenvectorBasis i, x⟫ * hA.eigenvalues i =
      hermitianLambdaMax hA * ⟪hA.eigenvectorBasis i, x⟫ := by
    intro i
    rcases mul_eq_zero.mp (hTermZero i (Finset.mem_univ i)) with hGap | hSq
    · have hTop : hA.eigenvalues i = hermitianLambdaMax hA := by linarith
      rw [hTop]
      ring
    · have hZero : ⟪hA.eigenvectorBasis i, x⟫ = 0 := (pow_eq_zero_iff two_ne_zero).mp hSq
      rw [hZero]
      ring
  have hRepr := hA.eigenvectorBasis.sum_repr' x
  have hEig : Matrix.toEuclideanLin A x = hermitianLambdaMax hA • x := by
    calc Matrix.toEuclideanLin A x
        = Matrix.toEuclideanLin A
            (∑ i, ⟪hA.eigenvectorBasis i, x⟫ • hA.eigenvectorBasis i) := by rw [hRepr]
      _ = ∑ i, ⟪hA.eigenvectorBasis i, x⟫ • Matrix.toEuclideanLin A (hA.eigenvectorBasis i) := by
          simp only [map_sum, map_smul]
      _ = ∑ i, hermitianLambdaMax hA • (⟪hA.eigenvectorBasis i, x⟫ • hA.eigenvectorBasis i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [toEuclideanLin_eigenvectorBasis hA i, smul_smul, smul_smul, hCoeff i]
      _ = hermitianLambdaMax hA • x := by rw [← Finset.smul_sum, hRepr]
  exact congrArg WithLp.ofLp hEig

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `λ_max` of the real adjacency matrix of `G`: the largest Hückel eigenvalue (`α = 0`,
`β = 1`). -/
noncomputable def adjLambdaMax [Nonempty V] : ℝ :=
  hermitianLambdaMax (G.isHermitian_adjMatrix ℝ)

/-- Every real eigenvalue `μ` of the adjacency matrix with a nonzero real eigenvector satisfies
`|μ| ≤ Δ(G)`. -/
theorem abs_le_maxDegree_of_mulVec_eq_smul {μ : ℝ} {w : V → ℝ} (hNonzero : w ≠ 0)
    (hEigen : G.adjMatrix ℝ *ᵥ w = μ • w) : |μ| ≤ G.maxDegree := by
  obtain ⟨i⟩ : Nonempty V := by
    by_contra hEmpty
    exact hNonzero (funext fun k => (hEmpty ⟨k⟩).elim)
  obtain ⟨j, -, hMax⟩ := Finset.exists_max_image Finset.univ (fun k => |w k|)
    ⟨i, Finset.mem_univ i⟩
  have hPos : 0 < |w j| := by
    rcases (abs_nonneg (w j)).lt_or_eq with hLt | hZero
    · exact hLt
    · exfalso
      apply hNonzero
      funext k
      exact abs_nonpos_iff.mp ((hMax k (Finset.mem_univ k)).trans hZero.ge)
  have hRow := congrFun hEigen j
  rw [G.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hRow
  have hBound : |μ| * |w j| ≤ G.maxDegree * |w j| := by
    calc |μ| * |w j| = |∑ u ∈ G.neighborFinset j, w u| := by rw [hRow, abs_mul]
      _ ≤ ∑ u ∈ G.neighborFinset j, |w u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ G.neighborFinset j, |w j| :=
          Finset.sum_le_sum fun u _ => hMax u (Finset.mem_univ u)
      _ = G.degree j * |w j| := by
          rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
      _ ≤ G.maxDegree * |w j| :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree_le_maxDegree j) (abs_nonneg _)
  exact le_of_mul_le_mul_right hBound hPos

/-- Every adjacency eigenvalue (Mathlib's `eigenvalues`) satisfies `|λ_i| ≤ Δ(G)`. -/
theorem abs_eigenvalue_le_maxDegree (i : V) :
    |(G.isHermitian_adjMatrix ℝ).eigenvalues i| ≤ G.maxDegree := by
  have hA := G.isHermitian_adjMatrix ℝ
  have hNonzero : WithLp.ofLp (hA.eigenvectorBasis i) ≠ 0 := by
    intro hZero
    apply hA.eigenvectorBasis.orthonormal.ne_zero i
    apply WithLp.ofLp_injective (p := 2)
    rw [hZero, WithLp.ofLp_zero]
  exact abs_le_maxDegree_of_mulVec_eq_smul G hNonzero (hA.mulVec_eigenvectorBasis i)

/-- Upper bound: `λ_max(A) ≤ Δ(G)`. -/
theorem adjLambdaMax_le_maxDegree [Nonempty V] : adjLambdaMax G ≤ G.maxDegree := by
  unfold adjLambdaMax hermitianLambdaMax
  exact Finset.sup'_le _ _ fun i _ => (le_abs_self _).trans (abs_eigenvalue_le_maxDegree G i)

/-- `1ᵀ A 1 = 2 |E|`. -/
private lemma ones_dotProduct_adjMatrix_mulVec_ones :
    (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ 1) = 2 * #G.edgeFinset := by
  rw [dotProduct_comm, ← G.natCast_card_dart_eq_dotProduct (α := ℝ),
    G.dart_card_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

/-- `1ᵀ 1 = n`. -/
private lemma ones_dotProduct_ones : (1 : V → ℝ) ⬝ᵥ 1 = Fintype.card V := by
  simp [dotProduct]

/-- Lower bound: the mean degree `2 |E| / n` is at most `λ_max(A)`. -/
theorem averageDegree_le_adjLambdaMax [Nonempty V] :
    2 * (#G.edgeFinset : ℝ) / Fintype.card V ≤ adjLambdaMax G := by
  have hCard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hCard]
  have hRayleigh :=
    dotProduct_mulVec_le_hermitianLambdaMax_mul (G.isHermitian_adjMatrix ℝ) (1 : V → ℝ)
  rw [ones_dotProduct_adjMatrix_mulVec_ones, ones_dotProduct_ones] at hRayleigh
  exact hRayleigh

/-- For a `d`-regular graph the mean degree is `d`. -/
private lemma averageDegree_eq_of_isRegularOfDegree [Nonempty V] {d : ℕ}
    (hReg : G.IsRegularOfDegree d) : 2 * (#G.edgeFinset : ℝ) / Fintype.card V = d := by
  have hCard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hSum := G.sum_degrees_eq_twice_card_edges
  simp only [hReg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hSum
  have hEdges : 2 * (#G.edgeFinset : ℝ) = Fintype.card V * d := by exact_mod_cast hSum.symm
  rw [hEdges, mul_div_cancel_left₀ _ hCard.ne']

/-- A `d`-regular graph has `λ_max(A) = d`. -/
theorem adjLambdaMax_eq_of_isRegularOfDegree [Nonempty V] {d : ℕ}
    (hReg : G.IsRegularOfDegree d) : adjLambdaMax G = d := by
  apply le_antisymm
  · calc adjLambdaMax G ≤ G.maxDegree := adjLambdaMax_le_maxDegree G
      _ = d := by rw [hReg.maxDegree_eq]
  · calc (d : ℝ) = 2 * (#G.edgeFinset : ℝ) / Fintype.card V :=
          (averageDegree_eq_of_isRegularOfDegree G hReg).symm
      _ ≤ adjLambdaMax G := averageDegree_le_adjLambdaMax G

/-- Equality case of the lower bound: `2 |E| / n = λ_max(A)` iff `G` is regular. -/
theorem averageDegree_eq_adjLambdaMax_iff [Nonempty V] :
    2 * (#G.edgeFinset : ℝ) / Fintype.card V = adjLambdaMax G ↔
      ∃ d : ℕ, G.IsRegularOfDegree d := by
  constructor
  · intro hEq
    have hCard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have hEq' : 2 * (#G.edgeFinset : ℝ) / Fintype.card V =
        hermitianLambdaMax (G.isHermitian_adjMatrix ℝ) := hEq
    have hVec : G.adjMatrix ℝ *ᵥ 1 = hermitianLambdaMax (G.isHermitian_adjMatrix ℝ) • 1 := by
      apply mulVec_eq_smul_of_dotProduct_mulVec_eq (G.isHermitian_adjMatrix ℝ)
      rw [ones_dotProduct_adjMatrix_mulVec_ones, ones_dotProduct_ones, ← hEq',
        div_mul_cancel₀ _ hCard.ne']
    have hDegree : ∀ v : V, (G.degree v : ℝ) = hermitianLambdaMax (G.isHermitian_adjMatrix ℝ) := by
      intro v
      have hRow := congrFun hVec v
      simp only [adjMatrix_mulVec_apply, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_neighborFinset_eq_degree, Pi.smul_apply, smul_eq_mul] at hRow
      exact hRow
    refine ⟨G.degree (Classical.arbitrary V), ?_⟩
    intro v
    exact_mod_cast (hDegree v).trans (hDegree (Classical.arbitrary V)).symm
  · rintro ⟨d, hReg⟩
    rw [averageDegree_eq_of_isRegularOfDegree G hReg,
      adjLambdaMax_eq_of_isRegularOfDegree G hReg]

end Coelestis.ChemicalGraph
