import Coelestis.Elasticity.SaintVenantDisplacement3D

/-!
# EA-61 · Double-curl Saint–Venant sufficiency in three dimensions

For a symmetric componentwise C² small strain on an open domain,
the vanishing of the existing double Levi-Civita incompatibility tensor
is equivalent to the full component identities. The contraction uses
the existing orientation e_ikl e_jmn ∂_m ∂_k ε_ln. Each contraction is
an oriented four-term residual, and the two pair antisymmetries and
repeated-index zeros recover all component choices.

On an open convex domain, the checked component reconstruction then
gives a C³ displacement with that strain. Symmetry is required on the
domain. The result uses classical pointwise derivatives.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.LinearElasticity

open Filter Set
open scoped Topology

local notation "V₃" => LeanSolid.Math.Vector 3

private noncomputable def orientedResidual
    (ε : Fin 3 → Fin 3 → V₃ → ℝ) (k l m n : Fin 3) (x : V₃) : ℝ :=
  partialDeriv (partialDeriv (ε l n) k) m x -
    partialDeriv (partialDeriv (ε k n) l) m x -
    partialDeriv (partialDeriv (ε l m) k) n x +
    partialDeriv (partialDeriv (ε k m) l) n x

private lemma orientedResidual_swap_first
    (ε : Fin 3 → Fin 3 → V₃ → ℝ) (k l m n : Fin 3) (x : V₃) :
    orientedResidual ε l k m n x = -orientedResidual ε k l m n x := by
  unfold orientedResidual
  ring

private lemma orientedResidual_swap_second
    (ε : Fin 3 → Fin 3 → V₃ → ℝ) (k l m n : Fin 3) (x : V₃) :
    orientedResidual ε k l n m x = -orientedResidual ε k l m n x := by
  unfold orientedResidual
  ring

private lemma incompatibility_eq_oriented
    (ε : Fin 3 → Fin 3 → V₃ → ℝ) (i j : Fin 3) (x : V₃) :
    incompatibility3 ε i j x = orientedResidual ε (i + 1) (i + 2) (j + 1) (j + 2) x := by
  fin_cases i <;> fin_cases j <;>
    norm_num [incompatibility3, Fin.sum_univ_three, leviCivita3, orientedResidual] <;> ring

private lemma distinct_pair_orientation :
    ∀ k l : Fin 3, k ≠ l → ∃ a : Fin 3,
      (k = a + 1 ∧ l = a + 2) ∨ (k = a + 2 ∧ l = a + 1) := by
  decide

private lemma orientedResidual_zero_of_inc
    (ε : Fin 3 → Fin 3 → V₃ → ℝ) (x : V₃)
    (h : ∀ i j, incompatibility3 ε i j x = 0)
    (k l m n : Fin 3) : orientedResidual ε k l m n x = 0 := by
  have hRows (a m n : Fin 3) : orientedResidual ε (a + 1) (a + 2) m n x = 0 := by
    rcases eq_or_ne m n with rfl | hne
    · unfold orientedResidual
      ring
    obtain ⟨b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := distinct_pair_orientation m n hne
    · exact (incompatibility_eq_oriented ε a b x).symm.trans (h a b)
    · rw [orientedResidual_swap_second ε (a + 1) (a + 2) (b + 1) (b + 2),
        ← incompatibility_eq_oriented ε a b x, h a b, neg_zero]
  rcases eq_or_ne k l with rfl | hne
  · unfold orientedResidual
    ring
  obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := distinct_pair_orientation k l hne
  · exact hRows a m n
  · rw [orientedResidual_swap_first ε (a + 1) (a + 2) m n, hRows a m n, neg_zero]

private lemma partial_compatible_eqOn {Ω : Set V₃} (hOpen : IsOpen Ω) {f g : V₃ → ℝ}
    (heq : EqOn f g Ω) (j : Fin 3) : EqOn (partialDeriv f j) (partialDeriv g j) Ω := by
  intro x hx
  have h : f =ᶠ[𝓝 x] g := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact heq hz
  unfold partialDeriv
  rw [h.fderiv_eq]

private lemma orientedResidual_eq_component {Ω : Set V₃} (hOpen : IsOpen Ω)
    (ε : Fin 3 → Fin 3 → V₃ → ℝ)
    (hSmooth : ∀ i j, ContDiffOn ℝ 2 (ε i j) Ω)
    (hSymm : ∀ x ∈ Ω, ∀ i j, ε i j x = ε j i x)
    (x : V₃) (hx : x ∈ Ω) (i j k l : Fin 3) :
    orientedResidual ε l i k j x =
      partialDeriv (partialDeriv (ε i j) k) l x +
        partialDeriv (partialDeriv (ε k l) i) j x -
        partialDeriv (partialDeriv (ε i k) j) l x -
        partialDeriv (partialDeriv (ε j l) i) k x := by
  have h₂ (a b c d : Fin 3) :
      EqOn (partialDeriv (partialDeriv (ε a b) c) d)
        (partialDeriv (partialDeriv (ε b a) c) d) Ω :=
    partial_compatible_eqOn hOpen (partial_compatible_eqOn hOpen (fun _ hz => hSymm _ hz a b) c) d
  unfold orientedResidual
  rw [h₂ l j i k hx, h₂ l k i j hx,
    partial_partial_comm_at ((hSmooth i j).contDiffAt (hOpen.mem_nhds hx)) l k,
    partial_partial_comm_at ((hSmooth i k).contDiffAt (hOpen.mem_nhds hx)) l j]
  ring

/-- For symmetric C² strains, zero double curl is equivalent to the
three-dimensional Saint–Venant component identities on an open domain. -/
theorem saintVenant_doubleCurl_iff_components_3d {Ω : Set (LeanSolid.Math.Vector 3)}
    (hOpen : IsOpen Ω) (ε : Fin 3 → Fin 3 → LeanSolid.Math.Vector 3 → ℝ)
    (hSmooth : ∀ i j, ContDiffOn ℝ 2 (ε i j) Ω)
    (hSymm : ∀ x ∈ Ω, ∀ i j, ε i j x = ε j i x) :
    (∀ x ∈ Ω, ∀ i j, incompatibility3 ε i j x = 0) ↔
      ∀ x ∈ Ω, ∀ i j k l,
        partialDeriv (partialDeriv (ε i j) k) l x +
          partialDeriv (partialDeriv (ε k l) i) j x -
          partialDeriv (partialDeriv (ε i k) j) l x -
          partialDeriv (partialDeriv (ε j l) i) k x = 0 := by
  constructor
  · intro h x hx i j k l
    rw [← orientedResidual_eq_component hOpen ε hSmooth hSymm x hx i j k l]
    exact orientedResidual_zero_of_inc ε x (h x hx) l i k j
  · intro h x hx i j
    rw [incompatibility_eq_oriented, orientedResidual_eq_component hOpen ε hSmooth hSymm x hx]
    exact h x hx _ _ _ _

/-- On an open convex domain, a symmetric C² small strain with zero double
curl is the strain of a componentwise C³ displacement. -/
theorem saintVenant_displacement_of_doubleCurl_3d {Ω : Set (LeanSolid.Math.Vector 3)}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω)
    (ε : Fin 3 → Fin 3 → LeanSolid.Math.Vector 3 → ℝ)
    (hSmooth : ∀ i j, ContDiffOn ℝ 2 (ε i j) Ω)
    (hSymm : ∀ x ∈ Ω, ∀ i j, ε i j x = ε j i x)
    (hCurl : ∀ x ∈ Ω, ∀ i j, incompatibility3 ε i j x = 0) :
    ∃ u : LeanSolid.Math.Vector 3 → LeanSolid.Math.Vector 3,
      (∀ i, ContDiffOn ℝ 3 (fun x => u x i) Ω) ∧
      ∀ x ∈ Ω, ∀ i j, strainField u x i j = ε i j x := by
  exact saintVenant_displacement_of_compatibility_3d hConvex hOpen ε hSmooth hSymm
    ((saintVenant_doubleCurl_iff_components_3d hOpen ε hSmooth hSymm).mp hCurl)

end Coelestis.Elasticity
