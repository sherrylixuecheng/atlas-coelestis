import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# QA-02 · Finite Stone–von Neumann theorem for clock and shift (statement)

**Theory.** The Stone–von Neumann theorem (Stone 1930, von Neumann 1931) says that the canonical
commutation relations in Weyl's exponentiated form have, up to unitary equivalence, only one
irreducible representation. This file states its finite analogue for the Weyl–Heisenberg group
over `ℤ/N`: the "clock" `U` and "shift" `V` with `U ^ N = V ^ N = 1` and the Weyl relation
`V U = ω U V` play the roles of `e^{i a x}` and `e^{i b p}`.

**Setting and assumptions** (all explicit hypotheses):
* `N ≥ 1`, as the instance `[NeZero N]`; `ω` a primitive `N`-th root of unity
  (`IsPrimitiveRoot ω N`). For `N = 1` everything is trivial (`ω = 1`, dimension 1).
* `E` a finite-dimensional complex inner-product space with `E ≠ 0` (`[Nontrivial E]`; an
  irreducible representation is nonzero by convention).
* `U V : E →ₗ[ℂ] E` unitary, stated as preservation of the inner product (in finite dimension
  this is equivalent to unitarity), with `U ^ N = 1`, `V ^ N = 1`, `V * U = ω • (U * V)`.
* Irreducibility (`IsWeylIrreducible`): no subspace other than `⊥`, `⊤` is invariant under both
  `U` and `V`.

**Standard pair.** On `ℂ^N = EuclideanSpace ℂ (Fin N)`, with indices in `Fin N` added mod `N`:
`(clock g) k = ω ^ k g k` and `(shift g) k = g (k + 1)`, i.e. `clock e_k = ω ^ k e_k` and
`shift e_k = e_{k-1}`; then `shift ∘ clock = ω • clock ∘ shift`. (With `ω = -1`, `N = 2` these
are the Pauli matrices `Z` and `X`.)

**Results.**
* `stoneVonNeumann_clockShift`: every such irreducible pair is unitarily equivalent to the
  standard pair: there is a linear isometric equivalence `W : E ≃ₗᵢ[ℂ] ℂ^N` with
  `W ∘ U = clock ∘ W` and `W ∘ V = shift ∘ W`.
* `finrank_eq_of_isWeylIrreducible`: in particular `dim E = N`.
* `clockShift_unitarilyEquivalent`: any two irreducible pairs (same `N`, `ω`) are unitarily
  equivalent to each other.
* `weylClock_inner`, `weylShift_inner`, `weylClock_pow`, `weylShift_pow`,
  `weylShift_mul_weylClock`, `weylClockShift_isWeylIrreducible`: the standard pair satisfies all
  the hypotheses, including irreducibility (existence of the representation).

**Not covered here.** The continuum Stone–von Neumann theorem for the Weyl form of the canonical
commutation relations on `L²(ℝⁿ)` (strongly continuous one-parameter unitary groups, Schrödinger
representation); the decomposition of a reducible representation into a direct sum of copies of
the standard one; projective representations of `ℤ/N × ℤ/N` for non-primitive `ω`; the
multi-qudit (`(ℤ/N)ⁿ`) and general locally compact abelian group (Mackey) versions.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AdvancedQuantum/StoneVonNeumann.lean` under the same names.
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

/-- Formalization result · Successor power identity for a wrapped finite index. -/
theorem pow_val_add_one {M : Type*} [Monoid M] {N : ℕ} [NeZero N] {a : M} (ha : a ^ N = 1)
    (k : Fin N) : a ^ ((k + 1 : Fin N) : ℕ) = a ^ (k : ℕ) * a := by
  sorry

theorem single_apply (N : ℕ) (i j : Fin N) :
    (EuclideanSpace.single i (1 : ℂ)) j = if j = i then 1 else 0 := by
  sorry

theorem weylClock_apply (N : ℕ) (ω : ℂ) (g : EuclideanSpace ℂ (Fin N)) (k : Fin N) :
    weylClock N ω g k = ω ^ (k : ℕ) * g k := by
  sorry

theorem weylShift_apply (N : ℕ) [NeZero N] (g : EuclideanSpace ℂ (Fin N)) (k : Fin N) :
    weylShift N g k = g (k + 1) := by
  sorry

/-- Formalization result · The Weyl clock acts diagonally on a standard basis vector. -/
theorem weylClock_single (N : ℕ) (ω : ℂ) (i : Fin N) :
    weylClock N ω (EuclideanSpace.single i 1) = ω ^ (i : ℕ) • EuclideanSpace.single i 1 := by
  sorry

/-- Formalization result · The Weyl shift advances a standard basis vector. -/
theorem weylShift_single (N : ℕ) [NeZero N] (i : Fin N) :
    weylShift N (EuclideanSpace.single i 1) = EuclideanSpace.single (i - 1) 1 := by
  sorry

/-- Formalization result · Eigenvector inner-product relation under powers of a unitary. -/
theorem inner_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V : E →ₗ[ℂ] E)
    (hV : ∀ x y : E, ⟪V x, V y⟫_ℂ = ⟪x, y⟫_ℂ) (n : ℕ) (x y : E) :
    ⟪(V ^ n) x, (V ^ n) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  sorry

end StoneVonNeumannAux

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
  sorry

/-- Corollary: the representation space of an irreducible clock–shift pair has dimension `N`. -/
theorem finrank_eq_of_isWeylIrreducible {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    [FiniteDimensional ℂ E] [Nontrivial E] (U V : E →ₗ[ℂ] E)
    (hUunitary : ∀ x y : E, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hVunitary : ∀ x y : E, ⟪V x, V y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hUpow : U ^ N = 1) (hVpow : V ^ N = 1) (hWeyl : V * U = ω • (U * V))
    (hIrred : IsWeylIrreducible U V) :
    Module.finrank ℂ E = N := by
  sorry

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
  sorry

/-! ### The standard pair satisfies the hypotheses -/

/-- The standard clock is unitary for `ω` an `N`-th root of unity. -/
theorem weylClock_inner {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    (g h : EuclideanSpace ℂ (Fin N)) :
    ⟪weylClock N ω g, weylClock N ω h⟫_ℂ = ⟪g, h⟫_ℂ := by
  sorry

/-- The standard shift is unitary. -/
theorem weylShift_inner (N : ℕ) [NeZero N] (g h : EuclideanSpace ℂ (Fin N)) :
    ⟪weylShift N g, weylShift N h⟫_ℂ = ⟪g, h⟫_ℂ := by
  sorry

/-- `clock ^ N = 1`. -/
theorem weylClock_pow {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N) :
    weylClock N ω ^ N = 1 := by
  sorry

/-- `shift ^ N = 1`. -/
theorem weylShift_pow (N : ℕ) [NeZero N] : weylShift N ^ N = 1 := by
  sorry

/-- The standard pair satisfies the Weyl relation `shift ∘ clock = ω • clock ∘ shift`. -/
theorem weylShift_mul_weylClock {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N) :
    weylShift N * weylClock N ω = ω • (weylClock N ω * weylShift N) := by
  sorry

/-- The standard clock–shift pair is irreducible. -/
theorem weylClockShift_isWeylIrreducible {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N) :
    IsWeylIrreducible (weylClock N ω) (weylShift N) := by
  sorry

end Coelestis.AdvancedQuantum
