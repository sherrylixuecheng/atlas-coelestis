import Mathlib

/-!
# Exchange of two spin-½ (or isospin-½) factors (NP-12)

On `ℂ² ⊗ ℂ²` the exchange of the two factors is `TensorProduct.comm`. The triplet subspace is
spanned by the three Clebsch–Gordan vectors `↑↑`, `↓↓`, `↑↓ + ↓↑` of total spin `S = 1`, and the
singlet by `↑↓ - ↓↑` (`S = 0`). This file proves that the exchange fixes every triplet vector and
negates every singlet vector, and restricts it to each subspace. The restricted maps carry the
invariance proof, so they live here and are shared by `Coelestis/` and `CoelestisStatements/`.

Not covered: the identification of these spans with the `S(S+1) = 2` and `0` eigenspaces of the
total spin operator.

Entry: NP-12. Written by Claude Opus 5.5 medium; not yet built.
-/

set_option autoImplicit false

namespace CoelestisShared.NP12PairSwap

open scoped TensorProduct

/-- Spin (or isospin) up. -/
noncomputable def up : Fin 2 → ℂ := Pi.single 0 1

/-- Spin (or isospin) down. -/
noncomputable def down : Fin 2 → ℂ := Pi.single 1 1

/-- Exchange of the two factors of `ℂ² ⊗ ℂ²`. -/
noncomputable def pairSwap : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) :=
  (TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).toLinearMap

/-- The `S = 1` triplet, spanned by its three Clebsch–Gordan vectors. -/
noncomputable def triplet : Submodule ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  Submodule.span ℂ
    ({up ⊗ₜ[ℂ] up, down ⊗ₜ[ℂ] down, up ⊗ₜ[ℂ] down + down ⊗ₜ[ℂ] up} :
      Set ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)))

/-- The `S = 0` singlet. -/
noncomputable def singlet : Submodule ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  Submodule.span ℂ
    ({up ⊗ₜ[ℂ] down - down ⊗ₜ[ℂ] up} : Set ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)))

theorem pairSwap_tmul (u v : Fin 2 → ℂ) : pairSwap (u ⊗ₜ[ℂ] v) = v ⊗ₜ[ℂ] u := by
  rw [pairSwap, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]

theorem triplet_le_ker : triplet ≤ LinearMap.ker (pairSwap - LinearMap.id) := by
  rw [triplet, Submodule.span_le]
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl <;>
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      map_add, pairSwap_tmul] <;>
    abel

theorem singlet_le_ker : singlet ≤ LinearMap.ker (pairSwap + LinearMap.id) := by
  rw [singlet, Submodule.span_le]
  intro y hy
  simp only [Set.mem_singleton_iff] at hy
  subst hy
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    map_sub, pairSwap_tmul]
  abel

/-- The exchange fixes every triplet vector. -/
theorem pairSwap_of_mem_triplet {x : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)} (hx : x ∈ triplet) :
    pairSwap x = x := by
  have hKer := triplet_le_ker hx
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hKer
  exact hKer

/-- The exchange negates every singlet vector. -/
theorem pairSwap_of_mem_singlet {x : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)} (hx : x ∈ singlet) :
    pairSwap x = -x := by
  have hKer := singlet_le_ker hx
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg] at hKer
  exact hKer

theorem pairSwap_mapsTo_triplet :
    ∀ x ∈ triplet, pairSwap x ∈ triplet := fun x hx => by
  rw [pairSwap_of_mem_triplet hx]
  exact hx

theorem pairSwap_mapsTo_singlet :
    ∀ x ∈ singlet, pairSwap x ∈ singlet := fun x hx => by
  rw [pairSwap_of_mem_singlet hx]
  exact singlet.neg_mem hx

/-- The exchange restricted to the triplet. -/
noncomputable def tripletSwap : triplet →ₗ[ℂ] triplet :=
  pairSwap.restrict (p := triplet) (q := triplet) pairSwap_mapsTo_triplet

/-- The exchange restricted to the singlet. -/
noncomputable def singletSwap : singlet →ₗ[ℂ] singlet :=
  pairSwap.restrict (p := singlet) (q := singlet) pairSwap_mapsTo_singlet

theorem tripletSwap_apply (x : triplet) : tripletSwap x = x := by
  apply Subtype.ext
  rw [tripletSwap, LinearMap.coe_restrict_apply]
  exact pairSwap_of_mem_triplet x.2

theorem singletSwap_apply (x : singlet) : singletSwap x = -x := by
  apply Subtype.ext
  rw [singletSwap, LinearMap.coe_restrict_apply, Submodule.coe_neg]
  exact pairSwap_of_mem_singlet x.2

end CoelestisShared.NP12PairSwap
