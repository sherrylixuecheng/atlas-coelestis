import Coelestis.Elasticity.SaintVenantDoubleCurlDisplacement3D

/-!
# EA-61 · Nonconstant compatible strain

The strain with all diagonal components equal to the first Cartesian
coordinate and with zero off-diagonal components has zero double curl.
The reconstruction realizes its nonzero diagonal strain at the center
of a unit ball around (1,1,1).
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.LinearElasticity
open Metric

local notation "V₃" => LeanSolid.Math.Vector 3

private def center : V₃ := fun _ => 1

example : ∃ u : V₃ → V₃,
    (∀ i, ContDiffOn ℝ 3 (fun x => u x i) (ball center 1)) ∧
      strainField u center 0 0 = 1 := by
  let ε (i j : Fin 3) (x : V₃) : ℝ := if i = j then x 0 else 0
  let L : V₃ →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 3)
  have hcoord (x : V₃) : fderiv ℝ (fun y : V₃ => y 0) x = L := L.hasFDerivAt.fderiv
  have hSmooth (i j : Fin 3) : ContDiffOn ℝ 2 (ε i j) (ball center 1) := by
    by_cases h : i = j
    · simp only [ε, ite_eq_left h]
      change ContDiffOn ℝ 2 (L : V₃ → ℝ) (ball center 1)
      exact L.contDiff.contDiffOn
    · simp only [ε, ite_eq_right h]
      exact contDiffOn_const
  have hSymm (x : V₃) (_ : x ∈ ball center 1) (i j : Fin 3) : ε i j x = ε j i x := by
    simp [ε, eq_comm]
  have hfirst (i j k : Fin 3) : ∃ c : ℝ, partialDeriv (ε i j) k = fun _ => c := by
    by_cases h : i = j
    · refine ⟨L (Pi.single k 1), ?_⟩
      funext x
      simp [ε, h, partialDeriv, hcoord]
    · refine ⟨0, ?_⟩
      funext x
      simp [ε, h, partialDeriv]
  have hsecond (i j k l : Fin 3) (x : V₃) :
      partialDeriv (partialDeriv (ε i j) k) l x = 0 := by
    obtain ⟨c, hc⟩ := hfirst i j k
    rw [hc]
    simp [partialDeriv]
  have hCurl (x : V₃) (_ : x ∈ ball center 1) (i j : Fin 3) : incompatibility3 ε i j x = 0 := by
    simp [incompatibility3, hsecond]
  obtain ⟨u, huC, hu⟩ := saintVenant_displacement_of_doubleCurl_3d
    (convex_ball center 1) isOpen_ball ε hSmooth hSymm hCurl
  exact ⟨u, huC, by simpa [ε, center] using hu center (mem_ball_self one_pos) 0 0⟩

end Coelestis.Elasticity
