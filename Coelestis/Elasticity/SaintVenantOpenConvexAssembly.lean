import Coelestis.Elasticity.SaintVenantDoubleCurlDisplacement3D
import Coelestis.Elasticity.SaintVenantRigidMotion3D
import PDE.Analysis.Calculus.LocalExtension
import Mathlib.Tactic.NormNum

/-!
# EA-61 · Saint–Venant compatibility and displacement on one domain

A displacement whose components are C³ on an open subset of three-dimensional
Cartesian space has small strain with vanishing incompatibility there. On an
open convex domain, this condition characterizes C² symmetric strains arising
from a C³ displacement. Every other realization differs by a translation and
a skew linear map. The necessity uses a globally smooth germ representative
at each interior point. These classical results include the empty domain.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.LinearElasticity
open scoped Topology

local notation "V₃" => LeanSolid.Math.Vector 3

private lemma saintVenant_partial_congr_near {f g : V₃ → ℝ} {x : V₃}
    (h : f =ᶠ[𝓝 x] g) (j : Fin 3) : partialDeriv f j =ᶠ[𝓝 x] partialDeriv g j := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  unfold partialDeriv
  rw [hy]

private lemma saintVenant_incompatibility_congr_near
    {ε η : Fin 3 → Fin 3 → V₃ → ℝ} {x : V₃}
    (h : ∀ a b, ε a b =ᶠ[𝓝 x] η a b) (i j : Fin 3) :
    incompatibility3 ε i j x = incompatibility3 η i j x := by
  have hSecond (a b k l : Fin 3) :
      partialDeriv (partialDeriv (ε a b) k) l x = partialDeriv (partialDeriv (η a b) k) l x :=
    (saintVenant_partial_congr_near (saintVenant_partial_congr_near (h a b) k) l).eq_of_nhds
  simp only [incompatibility3, hSecond]

/-- Local necessity, with C³ regularity of the displacement required only on the
open domain where the double-curl identity is evaluated. -/
theorem saintVenant_incompatibility_of_displacement_on_open_3d {Ω : Set V₃}
    (hOpen : IsOpen Ω) (u : V₃ → V₃)
    (hu : ∀ i, ContDiffOn ℝ 3 (fun x => u x i) Ω) :
    ∀ x ∈ Ω, ∀ i j, incompatibility3 (fun a b y => strainField u y a b) i j x = 0 := by
  intro x hx i j
  have huAt : ContDiffAt ℝ 3 u x := (contDiffOn_pi.mpr hu).contDiffAt (hOpen.mem_nhds hx)
  obtain ⟨v, hv, _, hNear⟩ := huAt.exists_contDiff_compactSupport_eventuallyEq (m := 3)
  have hComp (a : Fin 3) : (fun y => u y a) =ᶠ[𝓝 x] fun y => v y a := by
    filter_upwards [hNear] with y hy
    exact congrFun hy a
  have hStrain (a b : Fin 3) : (fun y => strainField u y a b) =ᶠ[𝓝 x]
      fun y => strainField v y a b := by
    filter_upwards [saintVenant_partial_congr_near (hComp a) b,
      saintVenant_partial_congr_near (hComp b) a] with y hy₁ hy₂
    simp only [strainField_apply, hy₁, hy₂]
  exact (saintVenant_incompatibility_congr_near hStrain i j).trans
    (saintVenant_incompatibility_3d v (contDiff_pi.mp hv) i j x)

/-- Symmetric small strains on an open convex domain are realizable exactly
when their incompatibility vanishes, with the indicated rigid-motion ambiguity. -/
theorem saintVenant_doubleCurl_iff_displacement_mod_rigid_motion_3d {Ω : Set V₃}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω) (ε : Fin 3 → Fin 3 → V₃ → ℝ)
    (hSmooth : ∀ i j, ContDiffOn ℝ 2 (ε i j) Ω)
    (hSymm : ∀ x ∈ Ω, ∀ i j, ε i j x = ε j i x) :
    (∀ x ∈ Ω, ∀ i j, incompatibility3 ε i j x = 0) ↔
      ∃ u : V₃ → V₃, (∀ i, ContDiffOn ℝ 3 (fun x => u x i) Ω) ∧
        (∀ x ∈ Ω, ∀ i j, strainField u x i j = ε i j x) ∧
        ∀ v : V₃ → V₃, (∀ i, ContDiffOn ℝ 3 (fun x => v x i) Ω) →
          (∀ x ∈ Ω, ∀ i j, strainField v x i j = ε i j x) →
          ∃ (b : V₃) (W : Matrix (Fin 3) (Fin 3) ℝ),
            (∀ i j, W i j = -W j i) ∧ ∀ x ∈ Ω, v x - u x = b + W.mulVec x := by
  constructor
  · intro hCurl
    obtain ⟨u, hu, hStrain⟩ := saintVenant_displacement_of_doubleCurl_3d
      hConvex hOpen ε hSmooth hSymm hCurl
    refine ⟨u, hu, hStrain, fun v hv hStrainV => ?_⟩
    exact (saintVenant_equal_strain_iff_rigid_motion_3d hConvex hOpen v u
      (fun i => (hv i).of_le (by norm_num)) (fun i => (hu i).of_le (by norm_num))).mp
        fun x hx i j => (hStrainV x hx i j).trans (hStrain x hx i j).symm
  · rintro ⟨u, hu, hStrain, _⟩ x hx i j
    have hNear (a b : Fin 3) : ε a b =ᶠ[𝓝 x] fun y => strainField u y a b := by
      filter_upwards [hOpen.mem_nhds hx] with y hy
      exact (hStrain y hy a b).symm
    exact (saintVenant_incompatibility_congr_near hNear i j).trans
      (saintVenant_incompatibility_of_displacement_on_open_3d hOpen u hu x hx i j)

end Coelestis.Elasticity
