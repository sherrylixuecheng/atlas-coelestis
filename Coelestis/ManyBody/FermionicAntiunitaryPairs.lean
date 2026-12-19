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
  have hAdj (w : EuclideanSpace ℂ ι) :
      A.toEuclideanLin.adjoint (A.toEuclideanLin w) = w := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    apply WithLp.ofLp_injective 2
    change Aᴴ *ᵥ (A *ᵥ ofLp w) = ofLp w
    rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  change ⟪A.toEuclideanLin (fermionicCoordinateConj ι x),
    A.toEuclideanLin (fermionicCoordinateConj ι y)⟫_ℂ = _
  rw [← LinearMap.adjoint_inner_right, hAdj]
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  change star (ofLp y) ⬝ᵥ star (star (ofLp x)) = star (ofLp y ⬝ᵥ star (ofLp x))
  rw [star_star, Matrix.star_dotProduct, dotProduct_comm (star (ofLp x))]

theorem fermionic_skew_conj_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hskew : Aᵀ = -A)
    (x : EuclideanSpace ℂ ι) :
    fermionicSkewConj A (fermionicSkewConj A x) = -x := by
  have hAt : (Aᴴ)ᵀ = -Aᴴ := by
    rw [← Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, hskew,
      Matrix.conjTranspose_neg]
  have hA' : A * Aᴴ = 1 := mul_eq_one_comm.mp hA
  have hVec : ofLp x ᵥ* Aᴴ = (Aᴴ)ᵀ *ᵥ ofLp x := by
    simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose (Aᴴ)ᵀ (ofLp x)
  apply WithLp.ofLp_injective 2
  change A *ᵥ star (A *ᵥ star (ofLp x)) = -ofLp x
  rw [Matrix.star_mulVec, star_star, hVec, hAt, Matrix.mulVec_mulVec, Matrix.mul_neg,
    hA', Matrix.neg_mulVec, Matrix.one_mulVec]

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
  have horth : ⟪J u, u⟫_ℂ = 0 := by
    have h := hinner u (J u)
    rw [hsq, inner_neg_right] at h
    change -⟪J u, u⟫_ℂ = (starRingEnd ℂ) ⟪u, J u⟫_ℂ at h
    rw [inner_conj_symm] at h
    linear_combination -h / 2
  have horth' : ⟪u, J u⟫_ℂ = 0 := (inner_eq_zero_symm.mp horth)
  have hu' : ⟪u, u⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hu]
  have hJu : ⟪J u, J u⟫_ℂ = 1 := by rw [hinner, hu', star_one]
  refine ⟨orthonormal_iff_ite.mpr ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · change ⟪u, u⟫_ℂ = 1
      exact hu'
    · change ⟪u, J u⟫_ℂ = 0
      exact horth'
    · change ⟪J u, u⟫_ℂ = 0
      exact horth
    · change ⟪J u, J u⟫_ℂ = 1
      exact hJu
  · simp
  · simpa using hsq u

theorem fermionic_pair_plane_invariant (J : E →ₗ⋆[ℂ] E)
    (hsq : ∀ x, J (J x) = -x) (u : E) {x : E}
    (hx : x ∈ fermionicPairPlane J u) : J x ∈ fermionicPairPlane J u := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
  apply Submodule.mem_span_pair.mpr
  refine ⟨-(star b), star a, ?_⟩
  simp only [map_add, map_smulₛₗ, starRingEnd_apply, hsq, smul_neg, neg_smul]
  rw [add_comm]

theorem fermionic_pair_complement_invariant (J : E →ₗ⋆[ℂ] E)
    (hinner : ∀ x y, ⟪J x, J y⟫_ℂ = star ⟪x, y⟫_ℂ)
    (hsq : ∀ x, J (J x) = -x) (u : E) {x : E}
    (hx : x ∈ (fermionicPairPlane J u)ᗮ) : J x ∈ (fermionicPairPlane J u)ᗮ := by
  apply ((fermionicPairPlane J u).mem_orthogonal (J x)).mpr
  intro y hy
  have hJy := fermionic_pair_plane_invariant J hsq u hy
  have h := ((fermionicPairPlane J u).mem_orthogonal x).mp hx (J y) hJy
  have horth := hinner (J y) x
  rw [hsq, inner_neg_left, h, star_zero, neg_eq_zero] at horth
  exact horth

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
  dsimp only
  let V := fermionicPairPlane J u
  let K := Vᗮ
  let w : Fin 2 → E := ![u, J u]
  have hw : Orthonormal ℂ w := (fermionic_canonical_pair J hinner hsq u hu).1
  have hrange : Set.range w = ({u, J u} : Set E) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [w]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, by simp [w]⟩
      · exact ⟨1, by simp [w]⟩
  have hrank : Module.finrank ℂ V = 2 := by
    have h := finrank_span_eq_card hw.linearIndependent
    rw [hrange, Fintype.card_fin] at h
    exact h
  have hdim := V.finrank_add_finrank_orthogonal
  rw [hrank, add_comm] at hdim
  refine ⟨hdim, ?_⟩
  let J' : K →ₗ⋆[ℂ] K :=
    { toFun := fun x => ⟨J (x : E), fermionic_pair_complement_invariant J hinner hsq u x.property⟩
      map_add' := fun x y => Subtype.ext (J.map_add x.val y.val)
      map_smul' := fun c x => Subtype.ext (J.map_smulₛₗ c x.val) }
  exact ⟨J', fun _ => rfl, fun x y => hinner x y, fun x => Subtype.ext (hsq x)⟩

end Pairs

theorem fermionic_skew_unitary_pair_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hskew : Aᵀ = -A)
    (u : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) :
    let J := fermionicSkewConj A
    let w : Fin 2 → EuclideanSpace ℂ ι := ![u, J u]
    Orthonormal ℂ w ∧ (Matrix.of (fun i j : Fin 2 => ⟪w i, J (w j)⟫_ℂ)) = !![0, -1; 1, 0] := by
  let J := fermionicSkewConj A
  let w : Fin 2 → EuclideanSpace ℂ ι := ![u, J u]
  obtain ⟨hw, h₀, h₁⟩ :=
    fermionic_canonical_pair J (fermionic_skew_conj_inner A hA)
      (fermionic_skew_conj_square A hA hskew) u hu
  refine ⟨hw, ?_⟩
  have hgram : ∀ i j : Fin 2, ⟪w i, w j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp hw
  change J (w 0) = w 1 at h₀
  change J (w 1) = -(w 0) at h₁
  ext i j
  fin_cases i <;> fin_cases j
  · change ⟪w 0, J (w 0)⟫_ℂ = 0
    rw [h₀, hgram, if_neg (by decide)]
  · change ⟪w 0, J (w 1)⟫_ℂ = -1
    rw [h₁, inner_neg_right, hgram, if_pos rfl]
  · change ⟪w 1, J (w 0)⟫_ℂ = 1
    rw [h₀, hgram, if_pos rfl]
  · change ⟪w 1, J (w 1)⟫_ℂ = 0
    rw [h₁, inner_neg_right, hgram, if_neg (by decide), neg_zero]

end Coelestis.ManyBody
