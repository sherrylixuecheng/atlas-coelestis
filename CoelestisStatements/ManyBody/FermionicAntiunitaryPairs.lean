import Mathlib

/-!
# MB-19 · Canonical pairs of a skew-unitary block

A normalized positive-singular-value anomalous block is a complex
skew-symmetric unitary matrix A. Multiplying coordinate conjugation
by A gives a conjugate-linear map J that reverses the inner product
and satisfies J² = −1. Every unit vector u then gives the canonical
orthonormal pair (u, Ju), on which J sends (u, Ju) to (Ju, −u).
The pair plane and its orthogonal complement are invariant. The
restricted map on the complement obeys the same identities, and the
complement has complex dimension two less in a finite-dimensional
space. This supplies a recursion step inside a supplied normalized
block.
-/

set_option autoImplicit false
open Matrix WithLp
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Coelestis.ManyBody

noncomputable def fermionicCoordinateConj (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι →ₗ⋆[ℂ] EuclideanSpace ℂ ι where
  toFun x := toLp 2 (star (ofLp x))
  map_add' x y := by
    ext i
    exact map_add (starRingEnd ℂ) (x i) (y i)
  map_smul' c x := by
    ext i
    exact map_mul (starRingEnd ℂ) c (x i)

noncomputable def fermionicSkewConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : EuclideanSpace ℂ ι →ₗ⋆[ℂ] EuclideanSpace ℂ ι :=
  A.toEuclideanLin.comp (fermionicCoordinateConj ι)

theorem fermionic_skew_conj_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (x y : EuclideanSpace ℂ ι) :
    ⟪fermionicSkewConj A x, fermionicSkewConj A y⟫_ℂ = star ⟪x, y⟫_ℂ := by
  sorry

theorem fermionic_skew_conj_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hskew : Aᵀ = -A)
    (x : EuclideanSpace ℂ ι) :
    fermionicSkewConj A (fermionicSkewConj A x) = -x := by
  sorry

section Pairs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The canonical pair plane anchored at u. -/
def fermionicPairPlane (J : E →ₗ⋆[ℂ] E) (u : E) : Submodule ℂ E :=
  Submodule.span ℂ ({u, J u} : Set E)

theorem fermionic_canonical_pair (J : E →ₗ⋆[ℂ] E)
    (hinner : ∀ x y, ⟪J x, J y⟫_ℂ = star ⟪x, y⟫_ℂ)
    (hsq : ∀ x, J (J x) = -x) (u : E) (hu : ‖u‖ = 1) :
    Orthonormal ℂ (![u, J u] : Fin 2 → E) ∧
      J ((![u, J u] : Fin 2 → E) 0) = (![u, J u] : Fin 2 → E) 1 ∧
      J ((![u, J u] : Fin 2 → E) 1) = -(![u, J u] : Fin 2 → E) 0 := by
  sorry

theorem fermionic_pair_plane_invariant (J : E →ₗ⋆[ℂ] E)
    (hsq : ∀ x, J (J x) = -x) (u : E) {x : E}
    (hx : x ∈ fermionicPairPlane J u) : J x ∈ fermionicPairPlane J u := by
  sorry

theorem fermionic_pair_complement_invariant (J : E →ₗ⋆[ℂ] E)
    (hinner : ∀ x y, ⟪J x, J y⟫_ℂ = star ⟪x, y⟫_ℂ)
    (hsq : ∀ x, J (J x) = -x) (u : E) {x : E}
    (hx : x ∈ (fermionicPairPlane J u)ᗮ) : J x ∈ (fermionicPairPlane J u)ᗮ := by
  sorry
/-- One recursive step, with the same antiunitary equations on the next block. -/
theorem fermionic_pair_complement_step [FiniteDimensional ℂ E]
    (J : E →ₗ⋆[ℂ] E)
    (hinner : ∀ x y, ⟪J x, J y⟫_ℂ = star ⟪x, y⟫_ℂ)
    (hsq : ∀ x, J (J x) = -x) (u : E) (hu : ‖u‖ = 1) :
    let K := (fermionicPairPlane J u)ᗮ
    Module.finrank ℂ K + 2 = Module.finrank ℂ E ∧
      ∃ (J' : K →ₗ⋆[ℂ] K), (∀ x : K, (J' x : E) = J (x : E)) ∧
        (∀ x y : K, ⟪J' x, J' y⟫_ℂ = star ⟪x, y⟫_ℂ) ∧
        (∀ x : K, J' (J' x) = -x) := by
  sorry

end Pairs

theorem fermionic_skew_unitary_pair_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hskew : Aᵀ = -A)
    (u : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) :
    let J := fermionicSkewConj A
    let w : Fin 2 → EuclideanSpace ℂ ι := ![u, J u]
    Orthonormal ℂ w ∧ (Matrix.of (fun i j : Fin 2 => ⟪w i, J (w j)⟫_ℂ)) = !![0, -1; 1, 0] := by
  sorry

end Coelestis.ManyBody
