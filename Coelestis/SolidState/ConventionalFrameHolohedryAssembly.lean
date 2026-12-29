import Coelestis.SolidState.IntegralArithmeticConjugacyAssembly

/-!
# Exact full actions from conventional cell symmetries (SS-11)

A prescribed normalized matrix group lifts into the actual lattice
isometries when every action preserves the exact coordinate grid and the
physical metric pulled back by the frame. If its cardinality equals the
actual holohedry order, the inclusion is equality. The conclusion aligns
the full group in the same coordinates that describe the lattice.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- An entire conventional matrix action agrees with the actual physical holohedry
when its maps preserve the lattice grid and pulled-back metric and it has the actual order. -/
theorem conventional_grid_actions_of_holohedry_order (L : Submodule ℤ E3)
    [Finite (LatticeIsometry L)] (F : V3 ≃ₗ[ℝ] E3) (S : Set V3) (G : Set M3)
    (hGrid : F '' S = (L : Set E3))
    (hMaps : ∀ A ∈ G, (fun x : V3 => A *ᵥ x) '' S = S)
    (hMetric : ∀ A ∈ G, ∀ x y : V3, ⟪F (A *ᵥ x), F (A *ᵥ y)⟫ = ⟪F x, F y⟫)
    (hOrder : G.ncard = Nat.card (LatticeIsometry L)) :
    conjugatedLatticeAction F '' matrixLatticeActions G = actualLatticeActions L := by
  let H := conjugatedLatticeAction F '' matrixLatticeActions G
  have hSub : H ⊆ actualLatticeActions L := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    let g := F.toLinearMap.comp (A.mulVecLin.comp F.symm.toLinearMap)
    have hg (x : V3) : g (F x) = F (A *ᵥ x) := by simp [g]
    have hGram (x y : E3) : ⟪g x, g y⟫ = ⟪x, y⟫ := by
      obtain ⟨u, rfl⟩ := F.surjective x
      obtain ⟨v, rfl⟩ := F.surjective y
      rw [hg, hg, hMetric A hA u v]
    have hInto (x : E3) (hx : x ∈ L) : g x ∈ L := by
      change x ∈ (L : Set E3) at hx
      change g x ∈ (L : Set E3)
      rw [← hGrid] at hx ⊢
      obtain ⟨u, hu, rfl⟩ := hx
      refine ⟨A *ᵥ u, ?_, (hg u).symm⟩
      rw [← hMaps A hA]
      exact ⟨u, hu, rfl⟩
    have hOnto (y : E3) (hy : y ∈ L) : ∃ x ∈ L, g x = y := by
      change y ∈ (L : Set E3) at hy
      rw [← hGrid] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      rw [← hMaps A hA] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      refine ⟨F u, ?_, hg u⟩
      change F u ∈ (L : Set E3)
      rw [← hGrid]
      exact ⟨u, hu, rfl⟩
    exact ⟨⟨g.isometryOfInner hGram, hInto, hOnto⟩, rfl⟩
  have hFA : (actualLatticeActions L).Finite := Set.finite_range _
  apply Set.eq_of_subset_of_ncard_le hSub ?_ hFA
  have hInj : Function.Injective (conjugatedLatticeAction F) := by
    intro f g he
    funext x
    have h := congrArg (fun k : E3 → E3 => F.symm (k (F x))) he
    simpa [conjugatedLatticeAction] using h
  have hActual : (actualLatticeActions L).ncard = Nat.card (LatticeIsometry L) := by
    refine Set.ncard_range_of_injective ?_
    intro f g he
    exact Subtype.ext (LinearIsometry.ext (congrFun he))
  have hModel : (matrixLatticeActions G).ncard = G.ncard :=
    Set.ncard_image_of_injective G Matrix.mulVec_injective
  change (actualLatticeActions L).ncard ≤ (conjugatedLatticeAction F '' matrixLatticeActions G).ncard
  rw [hActual, Set.ncard_image_of_injective _ hInj, hModel, hOrder]

/-- An independent sign choice preserves every coset of the normalized half-grid. -/
theorem normalized_half_grid_sign_image (S : Set (Fin 3 → Fin 2)) (s : Fin 3 → Bool) :
    orthoSign s '' orthoNormalizedGrid S = orthoNormalizedGrid S := by
  have hHalf (u : Fin 2) : ∃ m : ℤ, -orthoHalf u = (m : ℝ) + orthoHalf u := by
    fin_cases u
    · exact ⟨0, by norm_num [orthoHalf]⟩
    · exact ⟨-1, by norm_num [orthoHalf]⟩
  have hPres (x : V3) (hx : x ∈ orthoNormalizedGrid S) :
      orthoSign s x ∈ orthoNormalizedGrid S := by
    obtain ⟨n, u, hu, hx⟩ := hx
    choose d hd using fun i => hHalf (u i)
    refine ⟨fun i => if s i then -n i + d i else n i, u, hu, fun i => ?_⟩
    cases hs : s i <;> simp [orthoSign, hs, hx, hd, add_assoc, add_comm, add_left_comm]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hPres y hy
  · intro hx
    refine ⟨orthoSign s x, hPres x hx, ?_⟩
    funext i
    cases hs : s i <;> simp [orthoSign, hs]

/-- Permuting axes maps the normalized half-grid to the half-grid of the
correspondingly permuted offsets. -/
theorem normalized_half_grid_permutation_image (S : Set (Fin 3 → Fin 2))
    (σ : Equiv.Perm (Fin 3)) :
    (fun x : V3 => x ∘ σ.symm) '' orthoNormalizedGrid S =
      orthoNormalizedGrid ((fun u : Fin 3 → Fin 2 => u ∘ σ.symm) '' S) := by
  ext y
  constructor
  · rintro ⟨x, ⟨n, u, hu, hx⟩, rfl⟩
    exact ⟨n ∘ σ.symm, u ∘ σ.symm, ⟨u, hu, rfl⟩, fun i => hx (σ.symm i)⟩
  · rintro ⟨m, _, ⟨u, hu, rfl⟩, hy⟩
    refine ⟨y ∘ σ, ⟨m ∘ σ, u, hu, fun i => ?_⟩, ?_⟩
    · simpa only [Function.comp_apply, σ.symm_apply_apply] using hy (σ i)
    · funext i
      exact congrArg y (σ.apply_symm_apply i)

end Coelestis.SolidState
