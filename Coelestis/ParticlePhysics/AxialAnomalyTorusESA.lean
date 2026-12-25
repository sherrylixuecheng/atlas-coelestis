import Coelestis.ParticlePhysics.AxialAnomalyTorusL2
import Coelestis.AdvancedQuantum.LandauPlanarBasis
import Physlib.QuantumMechanics.Operators.EssentiallySelfAdjoint
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Essential self-adjointness and `L²` zero modes from an eigenbasis (PP-10)

Theory: a symmetric operator `D` on a pre-Hilbert space `E` may have a Hilbert basis of
eigenvectors in some completion `H ⊇ E`. If so, then:
* `D`, as an unbounded operator on `H` with domain `E`, is essentially self-adjoint;
* the kernel of its closure, the self-adjoint Dirac operator, is exactly `ker D ⊆ E`, provided
  that `ker D` is finite-dimensional.
Applied to the smooth magnetic-torus Dirac operator, the zero modes of the self-adjoint `L²`
operator are the `N` smooth zero modes, all of chirality `+`.

Setting.
* `E` is a complex inner-product space, not necessarily complete. `D : E → E` is linear and
  symmetric.
* `j : E → H` is a linear isometry into a Hilbert space.
* `b` is a Hilbert basis of `H` with `b i = j (u i)`, `D u_i = λᵢ u_i` and `λᵢ ∈ ℝ`.
* The unbounded operator `transportOp D j` acts as `j ∘ D ∘ j⁻¹` on the range of `j`.
Assumptions, all explicit hypotheses: the eigenbasis (`hu`, `heig`) and finite-dimensionality of
`ker D`.

Proof sketch.
* `diagonalOperator b λ`, the operator `b i ↦ λᵢ b i` on the span of `b`, is essentially
  self-adjoint by PhyslibAlpha's eigenbasis criterion (reused from QA-19).
* It lies below `transportOp D j`, which is symmetric. The closure `S̄` of a symmetric extension
  satisfies `T̄ ≤ S̄ ≤ S̄† ≤ T̄† = T̄`, so `S̄ = T̄` is self-adjoint.
* If `T̄x = 0`, then `λᵢ⟪bᵢ, x⟫ = ⟪T̄bᵢ, x⟫ = ⟪bᵢ, T̄x⟫ = 0`, so `x` lies in the closed span of
  the `λ = 0` eigenvectors. These lie in `j(ker D)`, which is finite-dimensional and hence closed.
* Conversely, for `ψ ∈ ker D`, `⟪bᵢ, jψ⟫ = 0` whenever `λᵢ ≠ 0`, by symmetry of `D`. Parseval
  then shows `jψ ∈ dom T̄† = dom T̄` with `T̄(jψ) = 0`.

Not covered: the existence of the eigenbasis for the magnetic-torus Dirac operator, i.e.
completeness of the torus Landau levels in `L²`. That is the hypothesis `hu`/`heig` of
`torus_l2_zero_modes`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Coelestis.AdvancedQuantum (diagonalOperator diagonalOperator_isEssentiallySelfAdjoint
  diagonalOperator_apply_basis)
open LinearPMap ComplexConjugate

noncomputable section

/-! ## The closure of a diagonal operator -/

section Diagonal

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Basis vectors lie in the domain of the closure, with eigenvalue `λᵢ`. -/
theorem diagonalClosure_basis (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (i : ι) :
    ∃ h : b i ∈ (diagonalOperator b lam).closure.domain,
      (diagonalOperator b lam).closure ⟨b i, h⟩ = (lam i : ℂ) • b i := by
  have hle := (diagonalOperator b lam).le_closure
  have hmem : b i ∈ (diagonalOperator b lam).domain := Submodule.subset_span ⟨i, rfl⟩
  refine ⟨hle.1 hmem, ?_⟩
  rw [← hle.2 (x := ⟨b i, hmem⟩) rfl]
  exact diagonalOperator_apply_basis b lam i

/-- Coefficients of `T̄x`: `⟪bᵢ, T̄x⟫ = λᵢ⟪bᵢ, x⟫`. -/
theorem diagonalClosure_inner_basis (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (x : (diagonalOperator b lam).closure.domain) (i : ι) :
    inner ℂ (b i) ((diagonalOperator b lam).closure x) = (lam i : ℂ) * inner ℂ (b i) (x : H) := by
  obtain ⟨h, he⟩ := diagonalClosure_basis b lam i
  have hS : (diagonalOperator b lam).closure.IsSymmetric :=
    LinearPMap.IsSelfAdjoint.isSymmetric
      (isEssentiallySelfAdjoint_def.mp (diagonalOperator_isEssentiallySelfAdjoint b lam))
  have key := hS ⟨b i, h⟩ x
  rw [he, inner_smul_left, Complex.conj_ofReal] at key
  exact key.symm

/-- A vector with no component along eigenvectors of nonzero eigenvalue is orthogonal to the
range of `T̄`. -/
theorem diagonalClosure_inner_eq_zero (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) {y : H}
    (hy : ∀ i, lam i ≠ 0 → inner ℂ (b i) y = 0)
    (x : (diagonalOperator b lam).closure.domain) :
    inner ℂ y ((diagonalOperator b lam).closure x) = 0 := by
  rw [← b.tsum_inner_mul_inner]
  have h0 : (fun i => inner ℂ y (b i) *
      inner ℂ (b i) ((diagonalOperator b lam).closure x)) = fun _ => 0 := by
    funext i
    by_cases hi : lam i = 0
    · rw [diagonalClosure_inner_basis, hi, Complex.ofReal_zero, zero_mul, mul_zero]
    · rw [inner_eq_zero_symm.mp (hy i hi), zero_mul]
  rw [h0, tsum_zero]

/-- Zero modes of `T̄` have no component along eigenvectors of nonzero eigenvalue. -/
theorem diagonalClosure_ker_inner (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (x : (diagonalOperator b lam).closure.domain)
    (hx : (diagonalOperator b lam).closure x = 0) (i : ι) (hi : lam i ≠ 0) :
    inner ℂ (b i) (x : H) = 0 := by
  have h := diagonalClosure_inner_basis b lam x i
  rw [hx, inner_zero_right] at h
  rcases mul_eq_zero.mp h.symm with h' | h'
  · exact absurd (Complex.ofReal_eq_zero.mp h') hi
  · exact h'

end Diagonal

/-! ## Transport of an operator on a pre-Hilbert space -/

section Transport

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `j ∘ D ∘ j⁻¹` as an unbounded operator on `H` with domain `range j`. -/
def transportOp (D : E →ₗ[ℂ] E) (j : E →ₗᵢ[ℂ] H) : H →ₗ.[ℂ] H where
  domain := LinearMap.range j.toLinearMap
  toFun := j.toLinearMap ∘ₗ D ∘ₗ
    (LinearEquiv.ofInjective j.toLinearMap j.injective).symm.toLinearMap

theorem transportOp_apply (D : E →ₗ[ℂ] E) (j : E →ₗᵢ[ℂ] H) (a : E) :
    transportOp D j ⟨j a, a, rfl⟩ = j (D a) := by
  have h : (LinearEquiv.ofInjective j.toLinearMap j.injective).symm ⟨j a, a, rfl⟩ = a := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (LinearEquiv.ofInjective_apply j.toLinearMap (h := j.injective) a).symm
  show j (D ((LinearEquiv.ofInjective j.toLinearMap j.injective).symm ⟨j a, a, rfl⟩)) = j (D a)
  rw [h]

theorem transportOp_apply' (D : E →ₗ[ℂ] E) (j : E →ₗᵢ[ℂ] H)
    (x : (transportOp D j).domain) :
    ∃ a : E, (x : H) = j a ∧ transportOp D j x = j (D a) := by
  obtain ⟨y, a, ha⟩ := x
  subst ha
  exact ⟨a, rfl, transportOp_apply D j a⟩

/-- A symmetric `D` transports to a symmetric unbounded operator. -/
theorem transportOp_isSymmetric {D : E →ₗ[ℂ] E} (hD : D.IsSymmetric) (j : E →ₗᵢ[ℂ] H) :
    (transportOp D j).IsSymmetric := by
  intro x y
  obtain ⟨a, hxa, hx⟩ := transportOp_apply' D j x
  obtain ⟨c, hyc, hy⟩ := transportOp_apply' D j y
  rw [hx, hy, hxa, hyc, LinearIsometry.inner_map_map, LinearIsometry.inner_map_map]
  exact hD a c

end Transport

/-! ## Essential self-adjointness and zero modes -/

section Main

variable {ι E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The diagonal operator lies below the transported operator. -/
theorem diagonalOperator_le_transportOp (D : E →ₗ[ℂ] E) (j : E →ₗᵢ[ℂ] H)
    (b : HilbertBasis ι ℂ H) (u : ι → E) (hu : ∀ i, j (u i) = b i) (lam : ι → ℝ)
    (heig : ∀ i, D (u i) = (lam i : ℂ) • u i) :
    diagonalOperator b lam ≤ transportOp D j := by
  have hdom : (diagonalOperator b lam).domain ≤ (transportOp D j).domain := by
    show Submodule.span ℂ (Set.range b) ≤ LinearMap.range j.toLinearMap
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨u i, hu i⟩
  refine ⟨hdom, ?_⟩
  let f₁ : Submodule.span ℂ (Set.range b) →ₗ[ℂ] H := (diagonalOperator b lam).toFun
  let f₂ : Submodule.span ℂ (Set.range b) →ₗ[ℂ] H :=
    (transportOp D j).toFun ∘ₗ Submodule.inclusion hdom
  have hfun : f₁ = f₂ := by
    refine (Module.Basis.span b.orthonormal.linearIndependent).ext fun i => ?_
    have hbi : (Module.Basis.span b.orthonormal.linearIndependent i :
        Submodule.span ℂ (Set.range b)) = ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩ :=
      Module.Basis.span_apply _ i
    rw [hbi]
    show (diagonalOperator b lam).toFun ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩ =
      (transportOp D j).toFun (Submodule.inclusion hdom ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩)
    have e1 : (diagonalOperator b lam).toFun ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩ =
        (lam i : ℂ) • b i := diagonalOperator_apply_basis b lam i
    have hinc : (Submodule.inclusion hdom ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩ :
        (transportOp D j).domain) = ⟨j (u i), u i, rfl⟩ := Subtype.ext (hu i).symm
    have e2 := transportOp_apply D j (u i)
    rw [e1, hinc]
    show (lam i : ℂ) • b i = transportOp D j ⟨j (u i), u i, rfl⟩
    rw [e2, heig, LinearIsometry.map_smul, hu]
  intro x y hxy
  have hy : y = Submodule.inclusion hdom x := Subtype.ext hxy.symm
  rw [hy]
  exact LinearMap.congr_fun hfun x

/-- **Essential self-adjointness from an eigenbasis.** If a Hilbert basis of `H` consists of
images of eigenvectors of the symmetric operator `D` with real eigenvalues, then `D`, as an
operator on `H` with domain `j(E)`, is essentially self-adjoint, and its closure is the closure of
the diagonal operator. -/
theorem transportOp_closure_eq (D : E →ₗ[ℂ] E) (hD : D.IsSymmetric) (j : E →ₗᵢ[ℂ] H)
    (b : HilbertBasis ι ℂ H) (u : ι → E) (hu : ∀ i, j (u i) = b i) (lam : ι → ℝ)
    (heig : ∀ i, D (u i) = (lam i : ℂ) • u i) :
    (transportOp D j).closure = (diagonalOperator b lam).closure ∧
      (transportOp D j).IsEssentiallySelfAdjoint := by
  set T := diagonalOperator b lam
  set S := transportOp D j
  have hTS : T ≤ S := diagonalOperator_le_transportOp D j b u hu lam heig
  have hT : T.IsEssentiallySelfAdjoint := diagonalOperator_isEssentiallySelfAdjoint b lam
  have hTd : T.HasDenseDomain := hT.hasDenseDomain
  have hSd : S.HasDenseDomain := hTd.mono hTS.1
  have hSs : S.IsSymmetric := transportOp_isSymmetric hD j
  have hSc : S.IsClosable := hSs.isClosable hSd
  have h1 : T.closure ≤ S.closure := hSc.closure_mono hTS
  have hScs : S.closure.IsSymmetric := hSs.closure hSd
  have hScd : S.closure.HasDenseDomain := hasDenseDomain_iff_closure_hasDenseDomain.mp hSd
  have h2 : S.closure ≤ S.closure† := (isSymmetric_iff_le_adjoint hScd).mp hScs
  have hTcd : T.closure.HasDenseDomain := hasDenseDomain_iff_closure_hasDenseDomain.mp hTd
  have h3 : S.closure† ≤ T.closure† := adjoint_antitone (Or.inl hTcd) h1
  have h4 : T.closure† = T.closure := hT
  have heq : S.closure = T.closure := le_antisymm (h4 ▸ h2.trans h3) h1
  refine ⟨heq, ?_⟩
  rw [isEssentiallySelfAdjoint_def, heq]
  exact hT

/-- **Zero modes of the closure.** Under the hypotheses of `transportOp_closure_eq`, with
`ker D` finite-dimensional, the kernel of the self-adjoint closure is exactly `j(ker D)`. -/
theorem diagonalClosure_ker_eq (D : E →ₗ[ℂ] E) (hD : D.IsSymmetric) (j : E →ₗᵢ[ℂ] H)
    (b : HilbertBasis ι ℂ H) (u : ι → E) (hu : ∀ i, j (u i) = b i) (lam : ι → ℝ)
    (heig : ∀ i, D (u i) = (lam i : ℂ) • u i) [FiniteDimensional ℂ (LinearMap.ker D)] :
    (LinearMap.ker (diagonalOperator b lam).closure.toFun).map
        (diagonalOperator b lam).closure.domain.subtype =
      (LinearMap.ker D).map j.toLinearMap := by
  set T := diagonalOperator b lam
  set p := (LinearMap.ker D).map j.toLinearMap
  have hT : T.IsEssentiallySelfAdjoint := diagonalOperator_isEssentiallySelfAdjoint b lam
  -- images of zero modes have no component along nonzero eigenvalues
  have hsupp : ∀ ψ ∈ LinearMap.ker D, ∀ i, lam i ≠ 0 → inner ℂ (b i) (j ψ) = 0 := by
    intro ψ hψ i hi
    rw [← hu, LinearIsometry.inner_map_map]
    have h := hD (u i) ψ
    rw [heig, LinearMap.mem_ker.mp hψ, inner_zero_right, inner_smul_left,
      Complex.conj_ofReal] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (Complex.ofReal_eq_zero.mp h') hi
    · exact h'
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hx0 : T.closure x = 0 := hx
    have hfin : FiniteDimensional ℂ p := Module.Finite.map _ _
    have hclosed : IsClosed (p : Set H) := Submodule.isClosed_of_finiteDimensional p
    have hsum := b.hasSum_repr (x : H)
    refine hclosed.mem_of_tendsto hsum (Filter.Eventually.of_forall fun s => ?_)
    refine p.sum_mem fun i _ => ?_
    rw [b.repr_apply_apply]
    by_cases hi : lam i = 0
    · refine p.smul_mem _ ⟨u i, LinearMap.mem_ker.mpr ?_, hu i⟩
      rw [heig, hi, Complex.ofReal_zero, zero_smul]
    · rw [diagonalClosure_ker_inner b lam x hx0 i hi, zero_smul]
      exact p.zero_mem
  · rintro _ ⟨ψ, hψ, rfl⟩
    have hy := hsupp ψ hψ
    have hmemAdj : j ψ ∈ T.closure†.domain :=
      mem_adjoint_domain_of_exists (j ψ) ⟨0, fun x => by
        rw [inner_zero_left, diagonalClosure_inner_eq_zero b lam hy x]⟩
    have hmem : j ψ ∈ T.closure.domain := by
      have h4 : T.closure† = T.closure := hT
      rw [h4] at hmemAdj
      exact hmemAdj
    refine ⟨⟨j ψ, hmem⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
    -- `T̄(jψ)` has no component along nonzero eigenvalues, and is orthogonal to the range
    have hz : ∀ i, lam i ≠ 0 → inner ℂ (b i) (T.closure ⟨j ψ, hmem⟩) = 0 := by
      intro i hi
      rw [diagonalClosure_inner_basis]
      simp [hy i hi]
    have h0 := diagonalClosure_inner_eq_zero b lam hz ⟨j ψ, hmem⟩
    exact inner_self_eq_zero.mp h0

/-- **Essential self-adjointness and `L²` zero modes** (abstract form). Under an eigenbasis of
`D` in a completion: `D` is essentially self-adjoint on `j(E)`; the kernel of the self-adjoint
closure is `j(ker D)`; and its dimension is `dim ker D`. -/
theorem eigenbasis_esa_zero_modes (D : E →ₗ[ℂ] E) (hD : D.IsSymmetric) (j : E →ₗᵢ[ℂ] H)
    (b : HilbertBasis ι ℂ H) (u : ι → E) (hu : ∀ i, j (u i) = b i) (lam : ι → ℝ)
    (heig : ∀ i, D (u i) = (lam i : ℂ) • u i) [FiniteDimensional ℂ (LinearMap.ker D)] :
    (transportOp D j).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp D j).closure.toFun).map
          (transportOp D j).closure.domain.subtype = (LinearMap.ker D).map j.toLinearMap ∧
      Module.finrank ℂ ((LinearMap.ker D).map j.toLinearMap) =
        Module.finrank ℂ (LinearMap.ker D) := by
  obtain ⟨heq, hesa⟩ := transportOp_closure_eq D hD j b u hu lam heig
  refine ⟨hesa, ?_, ?_⟩
  · rw [heq]
    exact diagonalClosure_ker_eq D hD j b u hu lam heig
  · exact (Submodule.equivMapOfInjective _ j.injective _).finrank_eq.symm

end Main

/-! ## The magnetic torus -/

section Torus

variable {ι : Type*} {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]

/-- **The self-adjoint torus Dirac operator and its zero modes.** On the completion `H` of the
smooth magnetic-torus spinors, assume a Hilbert basis of `H` consisting of smooth eigenspinors
`u i` of `D̸` with real eigenvalues `λᵢ`. Then:
* the smooth Dirac operator is essentially self-adjoint on `H`;
* the kernel of its self-adjoint closure is the image of the smooth kernel;
* that kernel has dimension `N`, where `KLₓL_y = 2πN`, and every zero mode has chirality `+`. -/
theorem torus_l2_zero_modes (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N)
    (b : HilbertBasis ι ℂ (UniformSpace.Completion (TorusL2 K Lx Ly)))
    (u : ι → TorusL2 K Lx Ly) (hu : ∀ i, (u i : UniformSpace.Completion (TorusL2 K Lx Ly)) = b i)
    (lam : ι → ℝ) (heig : ∀ i, l2Dirac K Lx Ly (u i) = (lam i : ℂ) • u i) :
    (transportOp (l2Dirac K Lx Ly) UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (l2Dirac K Lx Ly)
          UniformSpace.Completion.toComplₗᵢ).closure.toFun).map
          (transportOp (l2Dirac K Lx Ly) UniformSpace.Completion.toComplₗᵢ).closure.domain.subtype =
        (LinearMap.ker (l2Dirac K Lx Ly)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)).toLinearMap ∧
      Module.finrank ℂ ((LinearMap.ker (l2Dirac K Lx Ly)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)).toLinearMap) = N ∧
      ∀ ψ ∈ LinearMap.ker (l2Dirac K Lx Ly), l2Chirality K Lx Ly ψ = ψ := by
  have hLy : 0 < Ly := Fact.out
  obtain ⟨hfin, hdim, hchi⟩ := smoothDirac_ker_finrank hK hLy N hN hFlux
  have : FiniteDimensional ℂ (LinearMap.ker (l2Dirac K Lx Ly)) := hfin
  obtain ⟨h1, h2, h3⟩ := eigenbasis_esa_zero_modes (l2Dirac K Lx Ly) l2Dirac_isSymmetric
    UniformSpace.Completion.toComplₗᵢ b u hu lam heig
  exact ⟨h1, h2, h3.trans hdim, hchi⟩

end Torus

end

end Coelestis.ParticlePhysics
