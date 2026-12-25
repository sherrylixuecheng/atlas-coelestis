import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Axial anomaly as an index: McKean–Singer, Landau levels and the Berezin Jacobian (PP-10)

Theory: the Adler–Bell–Jackiw anomaly for constant fields as an index theorem, derived from the
spectrum instead of from a heat-kernel expansion, and the Fujikawa Jacobian derived from the
change-of-variables rule of a finite Berezin integral.

Setting and results.
* Finite McKean–Singer. For any complex matrix `A : n → m` (chirality `+` modes `n`, chirality
  `−` modes `m`) and the mode-space Dirac operator `D̸ = [[0, A†], [A, 0]]`,
  `tr γ⁵ e^{−sD̸²} = tr e^{−sA†A} − tr e^{−sAA†} = #n − #m = dim ker A − dim ker A†` for every
  complex `s`: nonzero eigenvalues of `A†A` and `AA†` coincide and cancel in pairs.
* Landau levels from the ladder algebra. For adjoint operators `a`, `a†` on a complex inner
  product space with `[a, a†] = 1` and finite-dimensional `ker a`, the eigenspace of `a†a` at
  every `n ∈ ℕ` has dimension `dim ker a`, `ker(aa†) = 0`, and the eigenspace of `aa†` at `n + 1`
  has dimension `dim ker a`. With `D̸² = λ a†a` on chirality `+` and `λ aa†` on chirality `−`
  (the planar Dirac operator in a constant field, `λ = 2eB`), the chirality-weighted heat sum
  over the levels `0, …, M` equals `dim ker a` for every `s`, `λ` and `M`.
* Berezin integral and Jacobian. The Berezin integral on a finite Grassmann algebra is the
  top-degree coefficient; on a top monomial `θ_{v₁}⋯θ_{v_k}` in generators `e` it is the
  alternating form `e.det v`, unique up to normalization. Rotating the generators by `U`
  multiplies it by `det(U)⁻¹`. The chiral rotation `e^{iαγ⁵}` (a diagonal matrix of phases,
  equal to the matrix exponential) applied to `ψ` and `ψ̄` gives the Jacobian
  `det(e^{iαγ⁵})⁻² = exp(−2iα tr γ⁵ e^{−sD̸²})` for every cutoff `s`: the regularized Fujikawa
  identity on a mode-truncated space, derived rather than assumed.
* Magnetic translations. Two invertible operators with `T₁T₂ = ωT₂T₁`, `ω` a primitive `N`-th
  root of unity, on a finite-dimensional space force `N ∣ dim`. On the torus of flux `N` this
  is the statement `N ∣ dim ker a` for the lowest Landau level.

Proof sketch: trace the exponential series term by term (`tr (A†A)^{k+1} = tr (AA†)^{k+1}` by
cyclicity); `a` and `a†` map consecutive eigenspaces injectively into each other because
`‖av‖² = n‖v‖²` and `a†` is injective; `Basis.det_map` and `Basis.det_comp` for the Berezin rule;
determinants of the clock–shift relation give `ω^{dim} = 1`.

Not covered (named inputs that remain): the identification of the continuum fermion measure,
with its regularization, with the mode-truncated Berezin integral; non-constant fields; that the
lowest Landau level on the torus has dimension exactly `N` (here only `N ∣ dim ker a`, given
magnetic translations on `ker a`; the theta-function basis and its spanning are not
constructed); completeness of the `a†a` spectrum in `ℕ` on the torus Hilbert space.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Matrix NormedSpace

section FiniteMcKeanSinger

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma trace_pow_conj_mul (A : Matrix m n ℂ) (k : ℕ) :
    trace ((Aᴴ * A) ^ (k + 1)) = trace ((A * Aᴴ) ^ (k + 1)) := by
  have h : (Aᴴ * A) ^ (k + 1) = Aᴴ * ((A * Aᴴ) ^ k * A) := by
    induction k with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
  rw [h, Matrix.trace_mul_comm, pow_succ, Matrix.mul_assoc]

private lemma trace_exp_hasSum {p : Type*} [Fintype p] [DecidableEq p] (X : Matrix p p ℂ) :
    HasSum (fun k : ℕ => ((Nat.factorial k : ℂ)⁻¹) * trace (X ^ k)) (trace (exp X)) := by
  let _ : NormedRing (Matrix p p ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix p p ℂ) := Matrix.linftyOpNormedAlgebra
  have hs := (expSeries_summable' (𝕂 := ℂ) X).hasSum
  rw [congrFun (exp_eq_tsum ℂ) X]
  let T : Matrix p p ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap p ℂ ℂ)
  have h := T.hasSum hs
  simp only [T, LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply,
    Matrix.trace_smul, smul_eq_mul] at h
  convert h using 3
  rfl

/-- Finite-dimensional McKean–Singer formula: for the odd operator `D = [[0, A†], [A, 0]]` on
`ℂⁿ ⊕ ℂᵐ` (chirality `+1` on `ℂⁿ`, `−1` on `ℂᵐ`), `D² = A†A ⊕ AA†` and the chiral heat trace
`tr e^{−sA†A} − tr e^{−sAA†}` equals `n − m` for every `s`: all nonzero-power terms cancel by
trace cyclicity. -/
theorem mckean_singer_finite (A : Matrix m n ℂ) (s : ℂ) :
    trace (exp (-s • (Aᴴ * A))) - trace (exp (-s • (A * Aᴴ))) =
      (Fintype.card n : ℂ) - Fintype.card m := by
  have h := (trace_exp_hasSum (-s • (Aᴴ * A))).sub (trace_exp_hasSum (-s • (A * Aᴴ)))
  rw [← h.tsum_eq, tsum_eq_single 0]
  · simp
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [smul_pow, smul_pow, Matrix.trace_smul, Matrix.trace_smul, trace_pow_conj_mul]
    ring

end FiniteMcKeanSinger


/-! ## Landau levels: spectrum and index from the ladder algebra -/

open scoped InnerProductSpace
open Module.End

section LandauLevels

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private lemma ad_injective (a ad : V →ₗ[ℂ] V) (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ)
    (hComm : ∀ v : V, a (ad v) - ad (a v) = v) (v : V) (hv : ad v = 0) : v = 0 := by
  have h := hComm v
  rw [hv, map_zero, zero_sub] at h
  have h1 : ⟪v, v⟫_ℂ = -⟪a v, a v⟫_ℂ := by
    calc ⟪v, v⟫_ℂ = ⟪-ad (a v), v⟫_ℂ := by rw [h]
      _ = -⟪ad (a v), v⟫_ℂ := inner_neg_left _ _
      _ = -(starRingEnd ℂ) ⟪v, ad (a v)⟫_ℂ := by rw [inner_conj_symm]
      _ = -(starRingEnd ℂ) ⟪a v, a v⟫_ℂ := by rw [hAdj]
      _ = -⟪a v, a v⟫_ℂ := by rw [inner_conj_symm]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖v‖ ^ 2 = -‖a v‖ ^ 2 := by exact_mod_cast h1
  have h3 : ‖v‖ = 0 := by nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖a v‖, norm_nonneg v]
  exact norm_eq_zero.mp h3

private lemma norm_sq_lower (a ad : V →ₗ[ℂ] V) (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ)
    (μ : ℂ) (v : V) (hv : ad (a v) = μ • v) : ⟪a v, a v⟫_ℂ = μ * ⟪v, v⟫_ℂ := by
  rw [hAdj, hv, inner_smul_right]

private lemma lower_mem (a ad : V →ₗ[ℂ] V) (hComm : ∀ v : V, a (ad v) - ad (a v) = v)
    (n : ℕ) (v : V) (hv : v ∈ eigenspace (ad * a) ((n + 1 : ℕ) : ℂ)) :
    a v ∈ eigenspace (ad * a) (n : ℂ) := by
  rw [mem_eigenspace_iff, mul_apply_eq_comp] at hv ⊢
  have h := hComm (a v)
  rw [hv, map_smul] at h
  push_cast at h
  linear_combination (norm := module) -h

private lemma raise_mem (a ad : V →ₗ[ℂ] V) (hComm : ∀ v : V, a (ad v) - ad (a v) = v)
    (μ : ℂ) (v : V) (hv : v ∈ eigenspace (ad * a) μ) :
    ad v ∈ eigenspace (ad * a) (μ + 1) := by
  rw [mem_eigenspace_iff, mul_apply_eq_comp] at hv ⊢
  have h2 := congrArg ad (hComm v)
  rw [map_sub, hv, map_smul] at h2
  linear_combination (norm := module) h2

private lemma lower_injOn (a ad : V →ₗ[ℂ] V) (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ)
    (μ : ℂ) (hμ : μ ≠ 0) (v : V) (hv : v ∈ eigenspace (ad * a) μ) (h0 : a v = 0) : v = 0 := by
  rw [mem_eigenspace_iff, mul_apply_eq_comp] at hv
  have h := norm_sq_lower a ad hAdj μ v hv
  rw [h0, inner_zero_left] at h
  have h' : ⟪v, v⟫_ℂ = 0 := by
    rcases mul_eq_zero.mp h.symm with h | h
    · exact absurd h hμ
    · exact h
  exact inner_self_eq_zero.mp h'

/-- The ground level of `a†a` is the kernel of `a` (the lowest Landau level). -/
theorem landau_ground_level (a ad : V →ₗ[ℂ] V) (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ) :
    eigenspace (ad * a) 0 = LinearMap.ker a := by
  ext v
  rw [mem_eigenspace_iff, mul_apply_eq_comp, zero_smul, LinearMap.mem_ker]
  constructor
  · intro hv
    have h := norm_sq_lower a ad hAdj 0 v (by rw [hv, zero_smul])
    rw [zero_mul] at h
    exact inner_self_eq_zero.mp h
  · intro hv
    rw [hv, map_zero]

/-- Every Landau level has the degeneracy of the lowest one: for adjoint `a`, `a†` with
`[a, a†] = 1` and finite-dimensional `ker a`, the eigenspace of `a†a` at `n ∈ ℕ` is
finite-dimensional of dimension `dim ker a` (`a` and `a†` map consecutive levels injectively
into each other). -/
theorem landau_level_finrank (a ad : V →ₗ[ℂ] V) (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ)
    (hComm : ∀ v : V, a (ad v) - ad (a v) = v) [FiniteDimensional ℂ (LinearMap.ker a)]
    (n : ℕ) :
    FiniteDimensional ℂ (eigenspace (ad * a) (n : ℂ)) ∧
      Module.finrank ℂ (eigenspace (ad * a) (n : ℂ)) = Module.finrank ℂ (LinearMap.ker a) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, landau_ground_level a ad hAdj]
    exact ⟨inferInstance, rfl⟩
  | succ k ih =>
    obtain ⟨hfin, hdim⟩ := ih
    let lo : eigenspace (ad * a) ((k + 1 : ℕ) : ℂ) →ₗ[ℂ] eigenspace (ad * a) (k : ℂ) :=
      a.restrict (fun v hv => lower_mem a ad hComm k v hv)
    let up : eigenspace (ad * a) (k : ℂ) →ₗ[ℂ] eigenspace (ad * a) ((k + 1 : ℕ) : ℂ) :=
      ad.restrict (fun v hv => by
        have := raise_mem a ad hComm (k : ℂ) v hv
        push_cast
        exact this)
    have hlo : Function.Injective lo := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h0 : a (v : V) = 0 := by
        have := congrArg Subtype.val hv
        simpa [lo] using this
      exact Subtype.ext (lower_injOn a ad hAdj _ (by norm_cast) v v.2 h0)
    have hup : Function.Injective up := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h0 : ad (v : V) = 0 := by
        have := congrArg Subtype.val hv
        simpa [up] using this
      exact Subtype.ext (ad_injective a ad hAdj hComm v h0)
    have : FiniteDimensional ℂ (eigenspace (ad * a) ((k + 1 : ℕ) : ℂ)) :=
      Module.Finite.of_injective lo hlo
    refine ⟨inferInstance, le_antisymm ?_ ?_⟩
    · rw [← hdim]; exact LinearMap.finrank_le_finrank_of_injective hlo
    · rw [← hdim]; exact LinearMap.finrank_le_finrank_of_injective hup

/-- The partner chirality has no zero mode and the same level degeneracies: the eigenspace
of `aa†` at `0` is trivial, and at `n + 1` it has dimension `dim ker a`. -/
theorem landau_partner_finrank (a ad : V →ₗ[ℂ] V) (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ)
    (hComm : ∀ v : V, a (ad v) - ad (a v) = v) [FiniteDimensional ℂ (LinearMap.ker a)]
    (n : ℕ) :
    eigenspace (a * ad) 0 = ⊥ ∧
      Module.finrank ℂ (eigenspace (a * ad) ((n + 1 : ℕ) : ℂ)) =
        Module.finrank ℂ (LinearMap.ker a) := by
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro v hv
    rw [mem_eigenspace_iff, mul_apply_eq_comp, zero_smul] at hv
    have h : ⟪ad v, ad v⟫_ℂ = 0 := by rw [← hAdj, hv, inner_zero_left]
    exact (Submodule.mem_bot ℂ).mpr
      (ad_injective a ad hAdj hComm v (inner_self_eq_zero.mp h))
  · obtain ⟨hfin, hdim⟩ := landau_level_finrank a ad hAdj hComm (n + 1)
    let μ : ℂ := ((n + 1 : ℕ) : ℂ)
    have hμ : μ ≠ 0 := by simp only [μ]; exact_mod_cast Nat.succ_ne_zero n
    let up : eigenspace (a * ad) μ →ₗ[ℂ] eigenspace (ad * a) μ :=
      ad.restrict (fun v hv => by
        rw [mem_eigenspace_iff, mul_apply_eq_comp] at hv ⊢
        rw [hv, map_smul])
    let lo : eigenspace (ad * a) μ →ₗ[ℂ] eigenspace (a * ad) μ :=
      a.restrict (fun v hv => by
        rw [mem_eigenspace_iff, mul_apply_eq_comp] at hv ⊢
        rw [hv, map_smul])
    have hup : Function.Injective up := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h0 : ad (v : V) = 0 := by
        have := congrArg Subtype.val hv
        simpa [up] using this
      exact Subtype.ext (ad_injective a ad hAdj hComm v h0)
    have hlo : Function.Injective lo := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h0 : a (v : V) = 0 := by
        have := congrArg Subtype.val hv
        simpa [lo] using this
      exact Subtype.ext (lower_injOn a ad hAdj μ hμ v v.2 h0)
    have : FiniteDimensional ℂ (eigenspace (a * ad) μ) := Module.Finite.of_injective up hup
    rw [← hdim]
    exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hup)
      (LinearMap.finrank_le_finrank_of_injective hlo)

/-- Index from the spectrum (McKean–Singer for the Landau problem): with `D̸² = λ a†a` on
chirality `+` and `λ aa†` on chirality `−`, the chirality-weighted heat sum
`Σ_{m ≤ M} e^{−sλm} (dim E₊(m) − dim E₋(m))` equals `dim ker a` for every `s` and every
cutoff `M`: all nonzero levels cancel in pairs and only the lowest Landau level remains. -/
theorem landau_heat_supertrace (a ad : V →ₗ[ℂ] V) (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ)
    (hComm : ∀ v : V, a (ad v) - ad (a v) = v) [FiniteDimensional ℂ (LinearMap.ker a)]
    (s lam : ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), Real.exp (-(s * lam * m)) *
        ((Module.finrank ℂ (eigenspace (ad * a) (m : ℂ)) : ℝ) -
          Module.finrank ℂ (eigenspace (a * ad) (m : ℂ))) =
      Module.finrank ℂ (LinearMap.ker a) := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero]
  · have h0 := (landau_level_finrank a ad hAdj hComm 0).2
    have h1 : eigenspace (a * ad) ((0 : ℕ) : ℂ) = ⊥ := by
      rw [Nat.cast_zero]; exact (landau_partner_finrank a ad hAdj hComm 0).1
    rw [h0, h1, finrank_bot]
    simp
  · intro m _
    rw [(landau_level_finrank a ad hAdj hComm (m + 1)).2,
      (landau_partner_finrank a ad hAdj hComm m).2]
    ring

end LandauLevels


/-! ## Finite index, chiral supertrace and the Berezin Jacobian -/

section ChiralJacobian

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
open ComplexOrder in
/-- Index = difference of zero-mode counts: `#n − #m = dim ker A − dim ker A†`. -/
theorem index_eq_kernel_dims (A : Matrix m n ℂ) :
    (Fintype.card n : ℤ) - Fintype.card m =
      (Module.finrank ℂ (LinearMap.ker A.mulVecLin) : ℤ) -
        Module.finrank ℂ (LinearMap.ker Aᴴ.mulVecLin) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker Aᴴ.mulVecLin
  rw [Matrix.finrank_range_mulVecLin] at h1 h2
  rw [Matrix.rank_conjTranspose] at h2
  simp only [Module.finrank_fintype_fun_eq_card] at h1 h2
  omega

/-- The mode-space Dirac operator `D̸ = [[0, A†], [A, 0]]` on chirality `+` modes `n` and
chirality `−` modes `m`. -/
noncomputable def modeDirac (A : Matrix m n ℂ) : Matrix (n ⊕ m) (n ⊕ m) ℂ :=
  Matrix.fromBlocks 0 Aᴴ A 0

/-- The chirality `γ⁵ = diag(+1 on n, −1 on m)` on the mode space. -/
noncomputable def modeChirality (n m : Type*) [DecidableEq n] [DecidableEq m] :
    Matrix (n ⊕ m) (n ⊕ m) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => -1))

/-- The chiral rotation `e^{iαγ⁵}` on the mode space, as the diagonal matrix of phases. -/
noncomputable def chiralRotation (n m : Type*) [DecidableEq n] [DecidableEq m] (α : ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ => Complex.exp (α * Complex.I))
    (fun _ => Complex.exp (-(α * Complex.I))))

private lemma linear_exp_hasSum {p : Type*} [Fintype p] [DecidableEq p]
    (L : Matrix p p ℂ →ₗ[ℂ] ℂ) (X : Matrix p p ℂ) :
    HasSum (fun k : ℕ => ((Nat.factorial k : ℂ)⁻¹) * L (X ^ k)) (L (exp X)) := by
  let _ : NormedRing (Matrix p p ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix p p ℂ) := Matrix.linftyOpNormedAlgebra
  have hs := (expSeries_summable' (𝕂 := ℂ) X).hasSum
  rw [congrFun (exp_eq_tsum ℂ) X]
  let T : Matrix p p ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap L
  have h := T.hasSum hs
  simp only [T, LinearMap.coe_toContinuousLinearMap', map_smul, smul_eq_mul] at h
  convert h using 3
  rfl

private lemma modeDirac_sq (A : Matrix m n ℂ) :
    modeDirac A ^ 2 = Matrix.fromBlocks (Aᴴ * A) 0 0 (A * Aᴴ) := by
  simp [modeDirac, sq, Matrix.fromBlocks_multiply]

omit [Fintype m] [Fintype n] in
private lemma modeChirality_eq : modeChirality n m = Matrix.fromBlocks 1 0 0 (-1) := by
  rw [modeChirality, ← Matrix.fromBlocks_diagonal]
  simp [← Matrix.diagonal_one, Matrix.diagonal_neg]

/-- Finite McKean–Singer for the chiral supertrace: for every `s`,
`tr γ⁵ e^{−s D̸²} = #(+ modes) − #(− modes)`; every nonzero eigenvalue of `D̸²` occurs in a
`±` pair and cancels. -/
theorem chiral_supertrace_heat (A : Matrix m n ℂ) (s : ℂ) :
    trace (modeChirality n m * exp (-s • modeDirac A ^ 2)) =
      (Fintype.card n : ℂ) - Fintype.card m := by
  have h := linear_exp_hasSum
    ((Matrix.traceLinearMap (n ⊕ m) ℂ ℂ).comp (LinearMap.mulLeft ℂ (modeChirality n m)))
    (-s • modeDirac A ^ 2)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply] at h
  rw [← h.tsum_eq, tsum_eq_single 0]
  · simp [modeChirality_eq, Matrix.trace_fromBlocks]
    ring
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [smul_pow, modeDirac_sq, Matrix.fromBlocks_diagonal_pow, modeChirality_eq,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.neg_mul, Matrix.trace_fromBlocks, Matrix.trace_neg, smul_eq_mul]
    rw [trace_pow_conj_mul]
    ring

/-- The chiral rotation is the matrix exponential `exp(iα γ⁵)`. -/
theorem chiralRotation_eq_exp (α : ℝ) :
    chiralRotation n m α = exp (((α : ℂ) * Complex.I) • modeChirality n m) := by
  rw [modeChirality, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def, chiralRotation]
  congr 1
  funext i
  rcases i with i | i <;> simp [← Complex.exp_eq_exp_ℂ]

/-- `det e^{iαγ⁵} = exp(iα (#n − #m))`. -/
theorem chiralRotation_det (α : ℝ) :
    (chiralRotation n m α).det =
      Complex.exp ((α : ℂ) * Complex.I * ((Fintype.card n : ℂ) - Fintype.card m)) := by
  rw [chiralRotation, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
    ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  ring

/-- The chiral rotation `e^{iαγ⁵}` as a linear equivalence of the mode space (inverse
`e^{−iαγ⁵}`). -/
noncomputable def chiralRotationEquiv (n m : Type*) [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m]
    (α : ℝ) : (n ⊕ m → ℂ) ≃ₗ[ℂ] (n ⊕ m → ℂ) :=
  LinearEquiv.ofLinearMap (chiralRotation n m α).mulVecLin
    (chiralRotation n m (-α)).mulVecLin
    (by
      rw [← Matrix.mulVecLin_mul, chiralRotation, chiralRotation, Matrix.diagonal_mul_diagonal]
      convert Matrix.mulVecLin_one (R := ℂ) (n := n ⊕ m)
      rw [← Matrix.diagonal_one]
      congr 1
      funext i
      rcases i with i | i <;> simp [← Complex.exp_add])
    (by
      rw [← Matrix.mulVecLin_mul, chiralRotation, chiralRotation, Matrix.diagonal_mul_diagonal]
      convert Matrix.mulVecLin_one (R := ℂ) (n := n ⊕ m)
      rw [← Matrix.diagonal_one]
      congr 1
      funext i
      rcases i with i | i <;> simp [← Complex.exp_add])

/-- Berezin change of variables. The Berezin integral over the finite Grassmann algebra on
generators `e` is the top-degree coefficient; on a top monomial `θ_{v₁} ⋯ θ_{v_k}` it is the
alternating form `e.det v`. Passing to rotated generators `θ' = Uθ` (the basis `e.map U`)
multiplies it by `det(U)⁻¹`: `d(Uθ) = det(U)⁻¹ dθ`, the inverse of the bosonic rule. -/
theorem berezin_change_of_variables {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℂ M] (e : Module.Basis ι ℂ M) (U : M ≃ₗ[ℂ] M) (v : ι → M) :
    (e.map U).det v = (LinearMap.det (U : M →ₗ[ℂ] M))⁻¹ * e.det v := by
  rw [Module.Basis.det_map]
  have h := e.det_comp (U.symm : M →ₗ[ℂ] M) v
  simp only [LinearEquiv.coe_toLinearMap] at h
  rw [h, ← LinearEquiv.coe_inv_det, ← LinearEquiv.coe_det, Units.val_inv_eq_inv_val]

/-- Uniqueness of the Berezin integral: every alternating top form on the generators is a
multiple of `e.det`, so the change-of-variables rule does not depend on the normalization. -/
theorem berezin_unique {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℂ M] (e : Module.Basis ι ℂ M) (I : M [⋀^ι]→ₗ[ℂ] ℂ) :
    I = I e • e.det :=
  AlternatingMap.eq_smul_basis_det e I

/-- Regularized Fujikawa Jacobian, derived on the mode space. Rotate both Grassmann fields,
`ψ → e^{iαγ⁵}ψ` and `ψ̄ → ψ̄e^{iαγ⁵}` (the rotation is diagonal, so both act by the same
matrix). By the Berezin rule each measure picks up `det(e^{iαγ⁵})⁻¹`, and by the chiral
McKean–Singer identity the total Jacobian is `exp(−2iα tr γ⁵ e^{−sD̸²})`, for every heat-kernel
cutoff `s`. -/
theorem chiral_berezin_jacobian (A : Matrix m n ℂ) (α : ℝ) (s : ℂ)
    (v w : n ⊕ m → (n ⊕ m → ℂ)) :
    ((Pi.basisFun ℂ (n ⊕ m)).map (chiralRotationEquiv n m α)).det v *
        ((Pi.basisFun ℂ (n ⊕ m)).map (chiralRotationEquiv n m α)).det w =
      Complex.exp (-2 * ((α : ℂ) * Complex.I) *
          trace (modeChirality n m * exp (-s • modeDirac A ^ 2))) *
        ((Pi.basisFun ℂ (n ⊕ m)).det v * (Pi.basisFun ℂ (n ⊕ m)).det w) := by
  rw [berezin_change_of_variables, berezin_change_of_variables, chiral_supertrace_heat]
  have hdet : LinearMap.det (chiralRotationEquiv n m α : (n ⊕ m → ℂ) →ₗ[ℂ] (n ⊕ m → ℂ)) =
      (chiralRotation n m α).det := by
    rw [← Matrix.det_mulVecLin]
    rfl
  rw [hdet, chiralRotation_det, ← Complex.exp_neg]
  have hsplit : Complex.exp (-2 * ((α : ℂ) * Complex.I) *
      ((Fintype.card n : ℂ) - Fintype.card m)) =
      Complex.exp (-((α : ℂ) * Complex.I * ((Fintype.card n : ℂ) - Fintype.card m))) *
        Complex.exp (-((α : ℂ) * Complex.I * ((Fintype.card n : ℂ) - Fintype.card m))) := by
    rw [← Complex.exp_add]
    ring_nf
  rw [hsplit]
  ring

end ChiralJacobian


/-! ## Lowest-Landau-level degeneracy from the magnetic translations -/

section MagneticTranslations

/-- Clock–shift degeneracy. If two invertible operators on a finite-dimensional space obey
the magnetic-translation relation `T₁T₂ = ω T₂T₁` with `ω` a primitive `N`-th root of unity,
the dimension is a multiple of `N` (take determinants: `ω^{dim} = 1`). Applied to the lowest
Landau level `W = ker a` on a torus of flux `N`, where the translations by `Lₓ/N` and `L_y/N`
commute with `a` and satisfy this relation with `ω = e^{2πi/N}`, it gives `N ∣ dim ker a`. -/
theorem clock_shift_finrank_dvd {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (N : ℕ) (ω : ℂ) (hω : IsPrimitiveRoot ω N)
    (T₁ T₂ : W →ₗ[ℂ] W) (hUnit₁ : IsUnit T₁) (hUnit₂ : IsUnit T₂)
    (hClock : T₁ * T₂ = ω • (T₂ * T₁)) :
    N ∣ Module.finrank ℂ W := by
  have hdet := congrArg LinearMap.det hClock
  rw [LinearMap.det_smul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.det_comp,
    LinearMap.det_comp] at hdet
  have h1 := (LinearMap.isUnit_det T₁ hUnit₁).ne_zero
  have h2 := (LinearMap.isUnit_det T₂ hUnit₂).ne_zero
  have hpow : ω ^ Module.finrank ℂ W = 1 := by
    have hne : LinearMap.det T₁ * LinearMap.det T₂ ≠ 0 := mul_ne_zero h1 h2
    apply mul_right_cancel₀ hne
    rw [one_mul]
    calc ω ^ Module.finrank ℂ W * (LinearMap.det T₁ * LinearMap.det T₂)
        = ω ^ Module.finrank ℂ W * (LinearMap.det T₂ * LinearMap.det T₁) := by ring
      _ = LinearMap.det T₁ * LinearMap.det T₂ := hdet.symm
  exact (hω.pow_eq_one_iff_dvd _).mp hpow

end MagneticTranslations

end Coelestis.ParticlePhysics
