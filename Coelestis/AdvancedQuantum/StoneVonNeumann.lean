import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# QA-02 · Finite Stone–von Neumann theorem for clock and shift (proof)

Proofs of the statements in `CoelestisStatements/AdvancedQuantum/StoneVonNeumann.lean`, under the
same names. Catalogue id QA-02. Setting: `N ≥ 1` (`[NeZero N]`), `ω` a primitive `N`-th root of
unity, `E` a nonzero finite-dimensional complex inner-product space, `U V : E →ₗ[ℂ] E` preserving
the inner product with `U ^ N = 1`, `V ^ N = 1`, `V U = ω U V`, and no subspace other than `⊥`
and `⊤` invariant under both `U` and `V`.

**Proof sketch.**
1. Let `A = V ^ (N - 1)`, so `V A = A V = 1`, `A ^ N = 1` and, from `V U = ω U V`,
   `U A = ω A U`; hence `U A ^ n = ω ^ n A ^ n U`.
2. `U` has an eigenvector `x` (algebraically closed field, nonzero finite dimension). Its
   eigenvalue `μ` satisfies `μ ^ N = 1`, so `μ = ω ^ m` with `m < N`. Then
   `x₀ = A ^ (N - m) x` satisfies `U x₀ = x₀`; normalize it to `x₁`.
3. `f k = A ^ k x₁` (`k : Fin N`) satisfies `U f k = ω ^ k f k` and `V f (k + 1) = f k`. The
   `f k` are unit vectors (`A` is an isometry), and pairwise orthogonal: unitarity of `U` gives
   `⟪f j, f k⟫ = conj (ω ^ j) ω ^ k ⟪f j, f k⟫`, and `conj (ω ^ j) ω ^ k ≠ 1` for `j ≠ k`
   because `ω` is primitive.
4. The span of the `f k` is invariant under `U` and `V` and nonzero, hence everything
   (irreducibility). So `f` is an orthonormal basis indexed by `Fin N`, and its coordinate map
   `E ≃ₗᵢ EuclideanSpace ℂ (Fin N)` sends `U` to the clock and `V` to the shift (checked on the
   basis vectors).
5. The standard pair: the clock and the shift preserve the inner product (`‖ω‖ = 1`; reindexing
   the sum by `k ↦ k + 1`), have `N`-th power `1`, satisfy `shift ∘ clock = ω • clock ∘ shift`,
   and are irreducible: an invariant subspace `W ≠ ⊥` contains an eigenvector of the restricted
   clock, which must be a multiple of a standard basis vector `e_k` (the eigenvalues `ω ^ k` are
   distinct); applying the shift then puts every `e_j` in `W`.

Reused: Mathlib `Module.End.exists_eigenvalue`, `IsPrimitiveRoot.eq_pow_of_pow_eq_one`,
`IsPrimitiveRoot.pow_inj`, `IsPrimitiveRoot.norm'_eq_one`, `OrthonormalBasis.mk`.
-/

open Complex
open scoped ComplexConjugate InnerProductSpace
open Fin.NatCast

namespace Coelestis.AdvancedQuantum

/-- The standard **clock** operator on `ℂ^N = EuclideanSpace ℂ (Fin N)`:
`(clock g) k = ω ^ k · g k`, i.e. `clock e_k = ω ^ k e_k`. -/
noncomputable def weylClock (N : ℕ) (ω : ℂ) :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) where
  toFun g := WithLp.toLp 2 (fun k => ω ^ (k : ℕ) * g k)
  map_add' g h := by ext k; simp [mul_add]
  map_smul' c g := by ext k; simp; ring

/-- The standard **shift** operator on `ℂ^N`: `(shift g) k = g (k + 1)` (indices mod `N`),
i.e. `shift e_k = e_{k - 1}`. -/
noncomputable def weylShift (N : ℕ) [NeZero N] :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) where
  toFun g := WithLp.toLp 2 (fun k => g (k + 1))
  map_add' g h := by ext k; simp
  map_smul' c g := by ext k; simp

/-- A pair of operators is **irreducible** if the only subspaces invariant under both are `⊥`
and `⊤`. -/
def IsWeylIrreducible {E : Type*} [AddCommGroup E] [Module ℂ E] (U V : E →ₗ[ℂ] E) : Prop :=
  ∀ W : Submodule ℂ E, (∀ x ∈ W, U x ∈ W) → (∀ x ∈ W, V x ∈ W) → W = ⊥ ∨ W = ⊤

namespace StoneVonNeumannAux

theorem pow_val_add_one {M : Type*} [Monoid M] {N : ℕ} [NeZero N] {a : M} (ha : a ^ N = 1)
    (k : Fin N) : a ^ ((k + 1 : Fin N) : ℕ) = a ^ (k : ℕ) * a := by
  rw [Fin.val_add, ← pow_eq_pow_mod _ ha, pow_add, Fin.val_one', ← pow_eq_pow_mod _ ha, pow_one]

theorem single_apply (N : ℕ) (i j : Fin N) :
    (EuclideanSpace.single i (1 : ℂ)) j = if j = i then 1 else 0 := by
  simp [PiLp.single_apply]

theorem weylClock_apply (N : ℕ) (ω : ℂ) (g : EuclideanSpace ℂ (Fin N)) (k : Fin N) :
    weylClock N ω g k = ω ^ (k : ℕ) * g k := rfl

theorem weylShift_apply (N : ℕ) [NeZero N] (g : EuclideanSpace ℂ (Fin N)) (k : Fin N) :
    weylShift N g k = g (k + 1) := rfl

theorem weylClock_single (N : ℕ) (ω : ℂ) (i : Fin N) :
    weylClock N ω (EuclideanSpace.single i 1) = ω ^ (i : ℕ) • EuclideanSpace.single i 1 := by
  ext j
  rw [weylClock_apply, PiLp.smul_apply, single_apply, smul_eq_mul]
  split_ifs with h <;> simp [h]

theorem weylShift_single (N : ℕ) [NeZero N] (i : Fin N) :
    weylShift N (EuclideanSpace.single i 1) = EuclideanSpace.single (i - 1) 1 := by
  ext j
  rw [weylShift_apply, single_apply, single_apply]
  congr 1
  exact propext (eq_sub_iff_add_eq).symm

/-- Powers of an inner-product-preserving map preserve the inner product. -/
theorem inner_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V : E →ₗ[ℂ] E)
    (hV : ∀ x y : E, ⟪V x, V y⟫_ℂ = ⟪x, y⟫_ℂ) (n : ℕ) (x y : E) :
    ⟪(V ^ n) x, (V ^ n) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hV, ih]

end StoneVonNeumannAux

open StoneVonNeumannAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Finite Stone–von Neumann theorem** (Weyl–Heisenberg group over `ℤ/N`): an irreducible
pair of unitaries `U, V` with `U ^ N = V ^ N = 1` and `V U = ω U V`, `ω` a primitive `N`-th root
of unity, is unitarily equivalent to the standard clock and shift on `ℂ^N`. -/
theorem stoneVonNeumann_clockShift {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    [FiniteDimensional ℂ E] [Nontrivial E] (U V : E →ₗ[ℂ] E)
    (hUunitary : ∀ x y : E, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hVunitary : ∀ x y : E, ⟪V x, V y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hUpow : U ^ N = 1) (hVpow : V ^ N = 1) (hWeyl : V * U = ω • (U * V))
    (hIrred : IsWeylIrreducible U V) :
    ∃ W : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N),
      (∀ x : E, W (U x) = weylClock N ω (W x)) ∧ (∀ x : E, W (V x) = weylShift N (W x)) := by
  classical
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel (NeZero.one_le)
  set A : E →ₗ[ℂ] E := V ^ (N - 1) with hAdef
  have hVA : V * A = 1 := by rw [hAdef, ← pow_succ', hN1, hVpow]
  have hAV : A * V = 1 := by rw [hAdef, ← pow_succ, hN1, hVpow]
  have hAN : A ^ N = 1 := by rw [hAdef, ← pow_mul, mul_comm, pow_mul, hVpow, one_pow]
  have hUA : U * A = ω • (A * U) := by
    calc U * A = (A * V) * U * A := by rw [hAV, one_mul]
      _ = A * (V * U) * A := by simp only [mul_assoc]
      _ = A * (ω • (U * V)) * A := by rw [hWeyl]
      _ = ω • (A * U * (V * A)) := by
          rw [mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
      _ = ω • (A * U) := by rw [hVA, mul_one]
  have hUAn : ∀ n : ℕ, U * A ^ n = ω ^ n • (A ^ n * U) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, hUA, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul,
        ← mul_assoc, pow_succ']
  have hAinner : ∀ n : ℕ, ∀ x y : E, ⟪(A ^ n) x, (A ^ n) y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro n x y
    rw [hAdef, ← pow_mul]
    exact inner_pow V hVunitary _ x y
  have hAnorm : ∀ n : ℕ, ∀ x : E, ‖(A ^ n) x‖ = ‖x‖ := by
    intro n x
    have h := hAinner n x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : ‖(A ^ n) x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'
  -- Step 2: an eigenvector of `U` with eigenvalue `1`.
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue U
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hUx : U x = μ • x := hx.apply_eq_smul
  have hx0 : x ≠ 0 := hx.2
  have hUnx : ∀ n : ℕ, (U ^ n) x = μ ^ n • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hUx, smul_smul, pow_succ]
  have hμN : μ ^ N = 1 := by
    have h := hUnx N
    rw [hUpow, one_apply_eq_self] at h
    exact smul_left_injective ℂ hx0 (by simpa using h.symm)
  obtain ⟨m, hmN, hωm⟩ := hω.eq_pow_of_pow_eq_one hμN
  set x₀ := (A ^ (N - m)) x with hx₀def
  have hUx₀ : U x₀ = x₀ := by
    rw [hx₀def, ← mul_apply_eq_comp, hUAn, LinearMap.smul_apply, mul_apply_eq_comp, hUx,
      map_smul, smul_smul, ← hωm, ← pow_add, Nat.sub_add_cancel hmN.le, hω.pow_eq_one, one_smul]
  have hx₀0 : x₀ ≠ 0 := by
    intro h
    apply hx0
    rw [← norm_eq_zero, ← hAnorm (N - m) x, ← hx₀def, h, norm_zero]
  set x₁ : E := ((‖x₀‖ : ℂ)⁻¹) • x₀ with hx₁def
  have hx₁norm : ‖x₁‖ = 1 := norm_smul_inv_norm hx₀0
  have hUx₁ : U x₁ = x₁ := by rw [hx₁def, map_smul, hUx₀]
  -- Step 3: the candidate basis.
  set f : Fin N → E := fun k => (A ^ (k : ℕ)) x₁ with hfdef
  have hUf : ∀ k : Fin N, U (f k) = ω ^ (k : ℕ) • f k := by
    intro k
    simp only [hfdef]
    rw [← mul_apply_eq_comp, hUAn, LinearMap.smul_apply, mul_apply_eq_comp, hUx₁]
  have hVf1 : ∀ j : Fin N, V (f (j + 1)) = f j := by
    intro j
    simp only [hfdef]
    rw [pow_val_add_one hAN, pow_mul_comm', ← mul_apply_eq_comp, ← mul_assoc, hVA, one_mul]
  have hVf : ∀ k : Fin N, V (f k) = f (k - 1) := by
    intro k
    have h := hVf1 (k - 1)
    rwa [sub_add_cancel] at h
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (NeZero.ne N)
  have hon : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro i j
    split_ifs with hij
    · subst hij
      simp only [hfdef]
      rw [hAinner, inner_self_eq_norm_sq_to_K, hx₁norm]; simp
    · by_contra hne
      have h := hUunitary (f i) (f j)
      rw [hUf, hUf, inner_smul_left, inner_smul_right, ← mul_assoc] at h
      have hc : conj (ω ^ (i : ℕ)) * ω ^ (j : ℕ) = 1 := by
        have h' : (conj (ω ^ (i : ℕ)) * ω ^ (j : ℕ) - 1) * ⟪f i, f j⟫_ℂ = 0 := by
          rw [sub_mul, h, one_mul, sub_self]
        rcases mul_eq_zero.1 h' with h'' | h''
        · exact sub_eq_zero.1 h''
        · exact absurd h'' hne
      have hci : conj (ω ^ (i : ℕ)) * ω ^ (i : ℕ) = 1 := by
        rw [Complex.conj_mul', norm_pow, hω1]; simp
      have hpow : ω ^ (j : ℕ) = ω ^ (i : ℕ) := by
        have hne0 : conj (ω ^ (i : ℕ)) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hci; exact zero_ne_one hci
        exact mul_left_cancel₀ hne0 (hc.trans hci.symm)
      exact hij (Fin.ext (hω.pow_inj i.isLt j.isLt hpow.symm))
  -- Step 4: irreducibility makes `f` a basis.
  set S : Submodule ℂ E := Submodule.span ℂ (Set.range f) with hSdef
  have hSU : ∀ y ∈ S, U y ∈ S := by
    have hle : S ≤ S.comap U := by
      rw [hSdef, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      show U (f k) ∈ S
      rw [hUf]
      exact S.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
    exact fun y hy => hle hy
  have hSV : ∀ y ∈ S, V y ∈ S := by
    have hle : S ≤ S.comap V := by
      rw [hSdef, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      show V (f k) ∈ S
      rw [hVf]
      exact Submodule.subset_span ⟨k - 1, rfl⟩
    exact fun y hy => hle hy
  have hSne : S ≠ ⊥ := by
    intro hbot
    have hmem : f 0 ∈ S := Submodule.subset_span ⟨0, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have : ‖f 0‖ = 1 := hon.1 0
    rw [hmem, norm_zero] at this
    exact zero_ne_one this
  have hStop : S = ⊤ := (hIrred S hSU hSV).resolve_left hSne
  let b : OrthonormalBasis (Fin N) ℂ E := OrthonormalBasis.mk hon hStop.ge
  have hb : ∀ k, b k = f k := fun k => by simp [b]
  have hWb : ∀ k, b.repr (f k) = EuclideanSpace.single k 1 := fun k => by
    rw [← hb, b.repr_self]
  refine ⟨b.repr, ?_, ?_⟩
  · have hlin : (b.repr.toLinearEquiv.toLinearMap ∘ₗ U) =
        (weylClock N ω ∘ₗ b.repr.toLinearEquiv.toLinearMap) := by
      refine b.toBasis.ext fun k => ?_
      simp only [OrthonormalBasis.coe_toBasis, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, hb]
      rw [hUf, map_smul, hWb, weylClock_single]
    intro y
    exact LinearMap.congr_fun hlin y
  · have hlin : (b.repr.toLinearEquiv.toLinearMap ∘ₗ V) =
        (weylShift N ∘ₗ b.repr.toLinearEquiv.toLinearMap) := by
      refine b.toBasis.ext fun k => ?_
      simp only [OrthonormalBasis.coe_toBasis, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, hb]
      rw [hVf, hWb, hWb, weylShift_single]
    intro y
    exact LinearMap.congr_fun hlin y

/-- Corollary: the representation space of an irreducible clock–shift pair has dimension `N`. -/
theorem finrank_eq_of_isWeylIrreducible {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    [FiniteDimensional ℂ E] [Nontrivial E] (U V : E →ₗ[ℂ] E)
    (hUunitary : ∀ x y : E, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hVunitary : ∀ x y : E, ⟪V x, V y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hUpow : U ^ N = 1) (hVpow : V ^ N = 1) (hWeyl : V * U = ω • (U * V))
    (hIrred : IsWeylIrreducible U V) :
    Module.finrank ℂ E = N := by
  obtain ⟨W, -, -⟩ :=
    stoneVonNeumann_clockShift hω U V hUunitary hVunitary hUpow hVpow hWeyl hIrred
  rw [W.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-- Uniqueness form: two irreducible clock–shift pairs with the same `N` and `ω`, on two
spaces `E` and `F`, are unitarily equivalent to each other. -/
theorem clockShift_unitarilyEquivalent {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    [FiniteDimensional ℂ E] [Nontrivial E] [FiniteDimensional ℂ F] [Nontrivial F]
    (U V : E →ₗ[ℂ] E) (U' V' : F →ₗ[ℂ] F)
    (hUunitary : ∀ x y : E, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hVunitary : ∀ x y : E, ⟪V x, V y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hUpow : U ^ N = 1) (hVpow : V ^ N = 1) (hWeyl : V * U = ω • (U * V))
    (hIrred : IsWeylIrreducible U V)
    (hU'unitary : ∀ x y : F, ⟪U' x, U' y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hV'unitary : ∀ x y : F, ⟪V' x, V' y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hU'pow : U' ^ N = 1) (hV'pow : V' ^ N = 1) (hWeyl' : V' * U' = ω • (U' * V'))
    (hIrred' : IsWeylIrreducible U' V') :
    ∃ W : E ≃ₗᵢ[ℂ] F, (∀ x : E, W (U x) = U' (W x)) ∧ (∀ x : E, W (V x) = V' (W x)) := by
  obtain ⟨W₁, hW₁U, hW₁V⟩ :=
    stoneVonNeumann_clockShift hω U V hUunitary hVunitary hUpow hVpow hWeyl hIrred
  obtain ⟨W₂, hW₂U, hW₂V⟩ :=
    stoneVonNeumann_clockShift hω U' V' hU'unitary hV'unitary hU'pow hV'pow hWeyl' hIrred'
  refine ⟨W₁.trans W₂.symm, fun x => ?_, fun x => ?_⟩
  · apply W₂.injective
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, hW₂U, hW₁U]
  · apply W₂.injective
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, hW₂V, hW₁V]

/-! ### The standard pair satisfies the hypotheses -/

/-- The standard clock is unitary for `ω` an `N`-th root of unity. -/
theorem weylClock_inner {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    (g h : EuclideanSpace ℂ (Fin N)) :
    ⟪weylClock N ω g, weylClock N ω h⟫_ℂ = ⟪g, h⟫_ℂ := by
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (NeZero.ne N)
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [weylClock_apply, weylClock_apply]
  have hk : conj (ω ^ (k : ℕ)) * ω ^ (k : ℕ) = 1 := by
    rw [Complex.conj_mul', norm_pow, hω1]; simp
  simp only [RCLike.inner_apply, map_mul]
  linear_combination (conj (g k) * h k) * hk

/-- The standard shift is unitary. -/
theorem weylShift_inner (N : ℕ) [NeZero N] (g h : EuclideanSpace ℂ (Fin N)) :
    ⟪weylShift N g, weylShift N h⟫_ℂ = ⟪g, h⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [weylShift_apply]
  exact Equiv.sum_comp (Equiv.addRight 1) (fun k => ⟪g k, h k⟫_ℂ)

/-- `clock ^ N = 1`. -/
theorem weylClock_pow {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N) :
    weylClock N ω ^ N = 1 := by
  have hn : ∀ n : ℕ, ∀ g : EuclideanSpace ℂ (Fin N), ∀ k : Fin N,
      (weylClock N ω ^ n) g k = (ω ^ (k : ℕ)) ^ n * g k := by
    intro n
    induction n with
    | zero => intro g k; simp
    | succ n ih =>
      intro g k
      rw [pow_succ', mul_apply_eq_comp, weylClock_apply, ih, pow_succ]; ring
  refine LinearMap.ext fun g => ?_
  ext k
  rw [hn, ← pow_mul, mul_comm (k : ℕ) N, pow_mul, hω.pow_eq_one, one_pow, one_mul, one_apply_eq_self]

/-- `shift ^ N = 1`. -/
theorem weylShift_pow (N : ℕ) [NeZero N] : weylShift N ^ N = 1 := by
  have hn : ∀ n : ℕ, ∀ g : EuclideanSpace ℂ (Fin N), ∀ k : Fin N,
      (weylShift N ^ n) g k = g (k + (n : Fin N)) := by
    intro n
    induction n with
    | zero => intro g k; simp
    | succ n ih =>
      intro g k
      rw [pow_succ, mul_apply_eq_comp, ih, weylShift_apply, Nat.cast_succ, add_assoc]
  refine LinearMap.ext fun g => ?_
  ext k
  rw [hn, Fin.natCast_self, add_zero, one_apply_eq_self]

/-- The standard pair satisfies the Weyl relation `shift ∘ clock = ω • clock ∘ shift`. -/
theorem weylShift_mul_weylClock {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N) :
    weylShift N * weylClock N ω = ω • (weylClock N ω * weylShift N) := by
  refine LinearMap.ext fun g => ?_
  ext k
  rw [mul_apply_eq_comp, LinearMap.smul_apply, mul_apply_eq_comp, weylShift_apply,
    weylClock_apply, PiLp.smul_apply, weylClock_apply, weylShift_apply,
    pow_val_add_one hω.pow_eq_one, smul_eq_mul]
  ring

/-- The standard clock–shift pair is irreducible. -/
theorem weylClockShift_isWeylIrreducible {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N) :
    IsWeylIrreducible (weylClock N ω) (weylShift N) := by
  classical
  intro W hWU hWV
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hbot
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((weylClock N ω).restrict hWU)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hcv : weylClock N ω (v : EuclideanSpace ℂ (Fin N)) = μ • (v : EuclideanSpace ℂ (Fin N)) :=
    congrArg Subtype.val hv.apply_eq_smul
  have hv0 : (v : EuclideanSpace ℂ (Fin N)) ≠ 0 := by
    intro h; exact hv.2 (Subtype.ext h)
  obtain ⟨k, hk⟩ : ∃ k, (v : EuclideanSpace ℂ (Fin N)) k ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hv0 (by ext j; simp [hall j])
  have hcomp : ∀ j : Fin N, ω ^ (j : ℕ) * (v : EuclideanSpace ℂ (Fin N)) j =
      μ * (v : EuclideanSpace ℂ (Fin N)) j := by
    intro j
    have := congrArg (fun g : EuclideanSpace ℂ (Fin N) => g j) hcv
    simpa [weylClock_apply] using this
  have hμk : μ = ω ^ (k : ℕ) := (mul_right_cancel₀ hk (hcomp k)).symm
  have hzero : ∀ j : Fin N, j ≠ k → (v : EuclideanSpace ℂ (Fin N)) j = 0 := by
    intro j hjk
    have h := hcomp j
    rw [hμk] at h
    have hne : ω ^ (j : ℕ) ≠ ω ^ (k : ℕ) := fun he =>
      hjk (Fin.ext (hω.pow_inj j.isLt k.isLt he))
    have h' : (ω ^ (j : ℕ) - ω ^ (k : ℕ)) * (v : EuclideanSpace ℂ (Fin N)) j = 0 := by
      rw [sub_mul, h, sub_self]
    exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hne)
  have hvk : (v : EuclideanSpace ℂ (Fin N)) =
      (v : EuclideanSpace ℂ (Fin N)) k • EuclideanSpace.single k 1 := by
    ext j
    rw [PiLp.smul_apply, single_apply, smul_eq_mul]
    split_ifs with hj
    · rw [hj, mul_one]
    · rw [mul_zero, hzero j hj]
  have hsk : EuclideanSpace.single k (1 : ℂ) ∈ W := by
    obtain ⟨c, hc⟩ : ∃ c, c = (v : EuclideanSpace ℂ (Fin N)) k := ⟨_, rfl⟩
    have hvk' : (v : EuclideanSpace ℂ (Fin N)) = c • EuclideanSpace.single k 1 := hc ▸ hvk
    have hc0 : c ≠ 0 := hc ▸ hk
    have h1 : c⁻¹ • (v : EuclideanSpace ℂ (Fin N)) ∈ W := W.smul_mem _ v.2
    rwa [hvk', smul_smul, inv_mul_cancel₀ hc0, one_smul] at h1
  have hsn : ∀ n : ℕ, EuclideanSpace.single (k - n) (1 : ℂ) ∈ W := by
    intro n
    induction n with
    | zero => simpa using hsk
    | succ n ih =>
      have := hWV _ ih
      rw [weylShift_single] at this
      rwa [Nat.cast_succ, ← sub_sub]
  have hsall : ∀ j : Fin N, EuclideanSpace.single j (1 : ℂ) ∈ W := by
    intro j
    have := hsn ((k - j : Fin N) : ℕ)
    rwa [Fin.cast_val_eq_self, sub_sub_cancel] at this
  rw [Submodule.eq_top_iff']
  intro g
  rw [← (EuclideanSpace.basisFun (Fin N) ℂ).sum_repr g]
  refine Submodule.sum_mem _ fun j _ => W.smul_mem _ ?_
  rw [EuclideanSpace.basisFun_apply]
  exact hsall j

end Coelestis.AdvancedQuantum
