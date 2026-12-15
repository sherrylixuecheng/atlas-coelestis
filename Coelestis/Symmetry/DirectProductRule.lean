import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Coelestis.Symmetry.IsotypicProjector

/-!
# SY-14 · Direct-product (vanishing-integral) selection rule for finite groups

**Theory (Wigner 1931).** For a finite group `G` acting unitarily, the matrix element
`⟨ψ_a | O_w | ψ_c⟩` of an operator transforming as `Γ_b` between states of `Γ_a` and `Γ_c` vanishes
unless `Γ_a* ⊗ Γ_b ⊗ Γ_c` contains the trivial representation, i.e. unless
`m = (1/|G|) ∑_g conj(χ_a(g)) χ_b(g) χ_c(g)` is nonzero. Setting, assumptions and what is not
covered: see the statement file `CoelestisStatements/Symmetry/DirectProductRule.lean`.

**Proof sketch.**
* SY-14.1: Mathlib's `card_inv_mul_sum_char_eq_finrank` (average character = dimension of the
  invariants, via the averaging projection) applied to `Γ_a* ⊗ (Γ_b ⊗ Γ_c)`, whose character is
  `χ_a(g⁻¹) χ_b(g) χ_c(g)` (`char_tensor`, `char_dual`); `χ_a(g⁻¹) = conj χ_a(g)` is
  `char_inv_eq_star` from SY-03.
* SY-14.2: the same average for `Hom(V_a, V_b ⊗ V_c)` (`char_linHom`) shows that it has no
  invariants; the canonical isomorphism `V_a* ⊗ X ≅ Hom(V_a, X)` (`dualTensorHom`) is
  `G`-equivariant and injective, so `Γ_a* ⊗ (Γ_b ⊗ Γ_c)` has none either.
* SY-14.3: an equivariant `f : V_b ⊗ V_c → V_a` is an invariant vector of `Hom(V_b ⊗ V_c, V_a)`,
  whose average character is `m` after reindexing `g ↦ g⁻¹`; so the invariants are zero.
* SY-14.4: the orthogonal projection `P_A` commutes with a unitary `U` when `A` is `G`-stable, so
  `w ⊗ c ↦ P_A(O(w) c)` is an equivariant map `V_b ⊗ C → A`, which is zero by SY-14.3; finally
  `⟪a, O(w) c⟫ = ⟪P_A a, O(w) c⟫ = ⟪a, P_A(O(w) c)⟫ = 0`.

Catalogue: SY-14 (propositions SY-14.1–SY-14.4).
-/
namespace Coelestis.Symmetry
open Module Representation TensorProduct

variable {G : Type*} [Group G] [Fintype G]
variable {Va Vb Vc : Type*} [AddCommGroup Va] [Module ℂ Va] [AddCommGroup Vb] [Module ℂ Vb]
  [AddCommGroup Vc] [Module ℂ Vc]

/-- **SY-14.1 (character formula for the trivial multiplicity).** For finite-dimensional
representations `Γ_a, Γ_b, Γ_c`, `(1/|G|) ∑_g conj(χ_a(g)) χ_b(g) χ_c(g)` equals the dimension of
the space of `G`-invariant vectors of `Γ_a* ⊗ (Γ_b ⊗ Γ_c)`: the number of times the trivial
representation occurs in the direct product. -/
theorem sum_star_char_mul_char_mul_char_eq_finrank_invariants [FiniteDimensional ℂ Va]
    [FiniteDimensional ℂ Vb] [FiniteDimensional ℂ Vc]
    (ρa : Representation ℂ G Va) (ρb : Representation ℂ G Vb) (ρc : Representation ℂ G Vc) :
    (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, starRingEnd ℂ (ρa.character g) * ρb.character g * ρc.character g =
      finrank ℂ (invariants (V := Dual ℂ Va ⊗[ℂ] (Vb ⊗[ℂ] Vc)) (tprod (dual ρa) (tprod ρb ρc))) := by
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp [Nat.card_eq_fintype_card])
  rw [← card_inv_mul_sum_char_eq_finrank, Nat.card_eq_fintype_card]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [char_tensor, char_tensor, Pi.mul_apply, Pi.mul_apply, char_dual, char_inv_eq_star, mul_assoc]

/-- `Hom_G(V_a, V_b ⊗ V_c) = 0` when the trivial multiplicity of `Γ_a* ⊗ Γ_b ⊗ Γ_c` vanishes. -/
theorem invariants_linHom_tprod_eq_bot [FiniteDimensional ℂ Va]
    [FiniteDimensional ℂ Vb] [FiniteDimensional ℂ Vc]
    (ρa : Representation ℂ G Va) (ρb : Representation ℂ G Vb) (ρc : Representation ℂ G Vc)
    (hMult : (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, starRingEnd ℂ (ρa.character g) * ρb.character g * ρc.character g = 0) :
    invariants (linHom ρa (tprod ρb ρc)) = ⊥ := by
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp [Nat.card_eq_fintype_card])
  have hsum : (Nat.card G : ℂ)⁻¹ * ∑ g : G, (linHom ρa (tprod ρb ρc)).character g = 0 := by
    rw [← hMult, Nat.card_eq_fintype_card]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [char_linHom, char_tensor, Pi.mul_apply]
    rw [char_inv_eq_star]; ring
  rw [card_inv_mul_sum_char_eq_finrank] at hsum
  exact Submodule.finrank_eq_zero.mp (by exact_mod_cast hsum)

/-- **SY-14.2 (no invariant in the direct product).** If the trivial multiplicity
`(1/|G|) ∑_g conj(χ_a(g)) χ_b(g) χ_c(g)` is zero, then `Γ_a* ⊗ (Γ_b ⊗ Γ_c)` has no nonzero
`G`-invariant vector. -/
theorem invariants_dual_tprod_eq_bot [FiniteDimensional ℂ Va]
    [FiniteDimensional ℂ Vb] [FiniteDimensional ℂ Vc]
    (ρa : Representation ℂ G Va) (ρb : Representation ℂ G Vb) (ρc : Representation ℂ G Vc)
    (hMult : (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, starRingEnd ℂ (ρa.character g) * ρb.character g * ρc.character g = 0) :
    invariants (V := Dual ℂ Va ⊗[ℂ] (Vb ⊗[ℂ] Vc)) (tprod (dual ρa) (tprod ρb ρc)) = ⊥ := by
  have hbot := invariants_linHom_tprod_eq_bot ρa ρb ρc hMult
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hφ : dualTensorHom ℂ Va (Vb ⊗[ℂ] Vc) v ∈ invariants (linHom ρa (tprod ρb ρc)) := by
    intro g
    rw [← LinearMap.comp_apply, ← dualTensorHom_comm, LinearMap.comp_apply]
    congr 1
    exact hv g
  rw [hbot, Submodule.mem_bot] at hφ
  exact dualTensorHom_bijective.1 (hφ.trans (map_zero _).symm)

/-- **SY-14.3 (Wigner–Eckart form).** If the trivial multiplicity of `Γ_a* ⊗ Γ_b ⊗ Γ_c` is zero,
every linear map `f : V_b ⊗ V_c → V_a` that commutes with the symmetry operations
(`f ∘ (ρ_b(g) ⊗ ρ_c(g)) = ρ_a(g) ∘ f`) is zero. -/
theorem eq_zero_of_comp_tprod_eq [FiniteDimensional ℂ Va]
    [FiniteDimensional ℂ Vb] [FiniteDimensional ℂ Vc]
    (ρa : Representation ℂ G Va) (ρb : Representation ℂ G Vb) (ρc : Representation ℂ G Vc)
    (hMult : (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, starRingEnd ℂ (ρa.character g) * ρb.character g * ρc.character g = 0)
    (f : Vb ⊗[ℂ] Vc →ₗ[ℂ] Va) (hEquiv : ∀ g, f ∘ₗ tprod ρb ρc g = ρa g ∘ₗ f) :
    f = 0 := by
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp [Nat.card_eq_fintype_card])
  have hsum : (Nat.card G : ℂ)⁻¹ * ∑ g : G, (linHom (tprod ρb ρc) ρa).character g = 0 := by
    rw [← hMult, Nat.card_eq_fintype_card]
    congr 1
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
    simp only [char_linHom, char_tensor, Pi.mul_apply, Equiv.inv_apply]
    rw [← char_inv_eq_star, inv_inv]; ring
  rw [card_inv_mul_sum_char_eq_finrank] at hsum
  have hbot := Submodule.finrank_eq_zero.mp (by exact_mod_cast hsum)
  have hf : f ∈ invariants (linHom (tprod ρb ρc) ρa) := by
    intro g
    rw [linHom_apply, ← LinearMap.comp_assoc, ← hEquiv g, LinearMap.comp_assoc,
      ← Module.End.mul_eq_comp (tprod ρb ρc g), ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_eq_id, LinearMap.comp_id]
  rw [hbot] at hf
  exact hf


omit [Fintype G] in
/-- The orthogonal projection onto an invariant subspace commutes with a unitary representation. -/
theorem starProjection_comm_of_unitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (U : Representation ℂ G H)
    (hUnitary : ∀ g x y, inner ℂ (U g x) (U g y) = inner ℂ x y) (A : Subrepresentation U)
    (g : G) (v : H) :
    A.toSubmodule.starProjection (U g v) = U g (A.toSubmodule.starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (A.apply_mem_toSubmodule g (Submodule.starProjection_apply_mem _ _)) fun w hw => ?_
  have hw' : U g (U g⁻¹ w) = w := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [← map_sub, ← hw', hUnitary]
  exact Submodule.starProjection_inner_eq_zero (K := A.toSubmodule) v _
    (A.apply_mem_toSubmodule g⁻¹ hw)

/-- **SY-14.4 (vanishing-integral selection rule).** Let `G` act unitarily by `U` on a
finite-dimensional complex inner-product space `H`, let `A` and `C` be `G`-stable subspaces (states
of symmetry `Γ_a` and `Γ_c`), and let the operators `O(w)`, `w ∈ V_b`, transform as `Γ_b`:
`U(g) O(w) = O(ρ_b(g) w) U(g)`. If `Γ_a* ⊗ Γ_b ⊗ Γ_c` does not contain the trivial representation,
`(1/|G|) ∑_g conj(χ_A(g)) χ_b(g) χ_C(g) = 0`, then every matrix element `⟪a, O(w) c⟫` with
`a ∈ A`, `c ∈ C` vanishes. -/
theorem inner_eq_zero_of_sum_char_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [FiniteDimensional ℂ Vb]
    (U : Representation ℂ G H) (hUnitary : ∀ g x y, inner ℂ (U g x) (U g y) = inner ℂ x y)
    (A C : Subrepresentation U) (ρb : Representation ℂ G Vb) (O : Vb →ₗ[ℂ] H →ₗ[ℂ] H)
    (hO : ∀ g w, U g ∘ₗ O w = O (ρb g w) ∘ₗ U g)
    (hMult : (Fintype.card G : ℂ)⁻¹ * ∑ g : G, starRingEnd ℂ (A.toRepresentation.character g) *
        ρb.character g * C.toRepresentation.character g = 0)
    {a c : H} (ha : a ∈ A) (hc : c ∈ C) (w : Vb) :
    inner ℂ a (O w c) = 0 := by
  -- the map `w ⊗ c ↦ P_A (O w c)` from `V_b ⊗ C` to `A`
  let F : Vb ⊗[ℂ] C.toSubmodule →ₗ[ℂ] A.toSubmodule :=
    (A.toSubmodule.orthogonalProjectionOnto : H →ₗ[ℂ] A.toSubmodule) ∘ₗ
      TensorProduct.lift (LinearMap.lcomp ℂ H C.toSubmodule.subtype ∘ₗ O)
  have hF : ∀ g, F ∘ₗ tprod ρb C.toRepresentation g = A.toRepresentation g ∘ₗ F := by
    intro g
    have key : ∀ t, (F t : H) = A.toSubmodule.starProjection
        (TensorProduct.lift (LinearMap.lcomp ℂ H C.toSubmodule.subtype ∘ₗ O) t) := fun _ => rfl
    apply TensorProduct.ext'
    intro x y
    apply Subtype.ext
    change (F (tprod ρb C.toRepresentation g (x ⊗ₜ y)) : H) =
      U g (F (x ⊗ₜ y) : H)
    rw [key, key, ← starProjection_comm_of_unitary U hUnitary]
    congr 1
    simp only [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
      LinearMap.comp_apply, LinearMap.lcomp_apply, Submodule.subtype_apply]
    rw [← LinearMap.comp_apply (U g), hO]
    rfl
  have hF0 := eq_zero_of_comp_tprod_eq A.toRepresentation ρb C.toRepresentation hMult F hF
  have : A.toSubmodule.starProjection (O w c) = 0 := by
    have := congrArg (fun φ => (φ (w ⊗ₜ ⟨c, hc⟩) : H)) hF0
    exact this
  rw [← Submodule.starProjection_eq_self_iff.mpr ha,
    Submodule.inner_starProjection_left_eq_right, this, inner_zero_right]

end Coelestis.Symmetry
