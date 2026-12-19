import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# SY-14 · Direct-product (vanishing-integral) selection rule for finite groups (statement)

**Theory (Wigner 1931).** Let a finite symmetry group `G` act on the states of a molecule. If the
states `ψ_a` transform as the representation `Γ_a`, the states `ψ_c` as `Γ_c`, and the operator
components `O_w` (dipole components, a perturbation, …) as `Γ_b`, then every matrix element
`⟨ψ_a | O_w | ψ_c⟩` vanishes unless the direct product `Γ_a* ⊗ Γ_b ⊗ Γ_c` contains the totally
symmetric (trivial) representation. In character language: the number of times the trivial
representation occurs is

  `m = (1/|G|) ∑_{g ∈ G} conj(χ_a(g)) χ_b(g) χ_c(g)`,

and `m = 0` forces all these matrix elements to be zero. The inversion (Laporte, SY-06) rule is the
case `G = {E, i}`: an odd operator has no matrix elements between two even (or two odd) states.

The four propositions:
* SY-14.1 `m` is the dimension of the space of `G`-invariant vectors of `Γ_a* ⊗ (Γ_b ⊗ Γ_c)`, i.e.
  the multiplicity of the trivial representation in the direct product;
* SY-14.2 if `m = 0`, the direct product `Γ_a* ⊗ (Γ_b ⊗ Γ_c)` has no nonzero invariant vector;
* SY-14.3 (Wigner–Eckart form) if `m = 0`, every `G`-equivariant linear map `Γ_b ⊗ Γ_c → Γ_a`
  is zero (the "reduced matrix element" has nothing to live in);
* SY-14.4 (the selection rule) for a unitary representation `U` on a finite-dimensional complex
  inner-product space `H`, invariant subspaces `A` (states of `Γ_a`) and `C` (states of `Γ_c`),
  and a family of operators `O : V_b → End(H)` transforming as `Γ_b`, `m = 0` implies
  `⟪a, O(w) c⟫ = 0` for all `a ∈ A`, `c ∈ C`, `w ∈ V_b`.

**Setting and assumptions.**
* `G` finite (`[Group G] [Fintype G]`), complex scalars; representations are Mathlib's
  `Representation ℂ G V` on finite-dimensional spaces; `χ` is `Representation.character`
  (`χ(g) = tr ρ(g)`). Tensor products are `Representation.tprod`, the contragredient (dual)
  representation is `Representation.dual` (`ρ*(g) = ρ(g⁻¹)ᵀ`).
* The trivial-multiplicity condition is written with `conj(χ_a(g))` (`starRingEnd ℂ`), the usual
  physics form; it equals `χ_a(g⁻¹)`, the character of `Γ_a*`.
* No irreducibility is assumed: `Γ_a`, `Γ_b`, `Γ_c` may be reducible (then `m` counts the trivial
  representation in the whole product), and `A`, `C` in SY-14.4 can be any `G`-stable subspaces,
  e.g. an isotypic component or a single irreducible copy. In SY-14.4, `Γ_a` and `Γ_c` are the
  representations `G` induces on `A` and `C` (`Subrepresentation.toRepresentation`).
* Unitarity in SY-14.4 is the explicit hypothesis `⟪U g x, U g y⟫ = ⟪x, y⟫`. "`O` transforms as
  `Γ_b`" is the explicit hypothesis `U(g) O(w) = O(ρ_b(g) w) U(g)`, i.e.
  `U(g) O(w) U(g)⁻¹ = O(ρ_b(g) w)`. `O` is linear in its label `w`; the operators `O(w)` need not
  be Hermitian. The bra is antilinear: `⟪a, ·⟫` is Mathlib's `inner ℂ a ·`, conjugate-linear in `a`.

**Not covered here.** The converse (when `m ≠ 0` some matrix element is generically nonzero);
the full Wigner–Eckart theorem (`m`-dimensional space of reduced matrix elements and
Clebsch–Gordan coefficients); continuous groups such as `SO(3)` (angular-momentum selection
rules); antiunitary symmetries (time reversal); infinite-dimensional Hilbert spaces and
unbounded operators; explicit point-group character tables or spin.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Symmetry/DirectProductRule.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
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
      finrank ℂ (invariants (V := Dual ℂ Va ⊗[ℂ] (Vb ⊗[ℂ] Vc))
        (tprod (dual ρa) (tprod ρb ρc))) := by
  sorry

/-- Formalization result · Vanishing multiplicity implies vanishing invariant tensor-product intertwiner space. -/
theorem invariants_linHom_tprod_eq_bot [FiniteDimensional ℂ Va]
    [FiniteDimensional ℂ Vb] [FiniteDimensional ℂ Vc]
    (ρa : Representation ℂ G Va) (ρb : Representation ℂ G Vb) (ρc : Representation ℂ G Vc)
    (hMult : (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, starRingEnd ℂ (ρa.character g) * ρb.character g * ρc.character g = 0) :
    invariants (linHom ρa (tprod ρb ρc)) = ⊥ := by
  sorry

/-- **SY-14.2 (no invariant in the direct product).** If the trivial multiplicity
`(1/|G|) ∑_g conj(χ_a(g)) χ_b(g) χ_c(g)` is zero, then `Γ_a* ⊗ (Γ_b ⊗ Γ_c)` has no nonzero
`G`-invariant vector. -/
theorem invariants_dual_tprod_eq_bot [FiniteDimensional ℂ Va]
    [FiniteDimensional ℂ Vb] [FiniteDimensional ℂ Vc]
    (ρa : Representation ℂ G Va) (ρb : Representation ℂ G Vb) (ρc : Representation ℂ G Vc)
    (hMult : (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, starRingEnd ℂ (ρa.character g) * ρb.character g * ρc.character g = 0) :
    invariants (V := Dual ℂ Va ⊗[ℂ] (Vb ⊗[ℂ] Vc)) (tprod (dual ρa) (tprod ρb ρc)) = ⊥ := by
  sorry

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
  sorry

omit [Fintype G] in
/-- Formalization result · Projection onto an invariant subspace commutes with the unitary action. -/
theorem starProjection_comm_of_unitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (U : Representation ℂ G H)
    (hUnitary : ∀ g x y, inner ℂ (U g x) (U g y) = inner ℂ x y) (A : Subrepresentation U)
    (g : G) (v : H) :
    A.toSubmodule.starProjection (U g v) = U g (A.toSubmodule.starProjection v) := by
  sorry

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
  sorry

end Coelestis.Symmetry
