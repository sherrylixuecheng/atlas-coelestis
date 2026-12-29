import Coelestis.Elasticity.SaintVenantDisplacement3D

/-!
# EA-61 · Nonzero constant strain on a ball

The strain with diagonal entries 2 and off-diagonal entries 1 is symmetric,
smooth and compatible. It is realized on the unit ball, including the
nonzero shear entry at its center.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.LinearElasticity
open Metric

local notation "V₃" => LeanSolid.Math.Vector 3

example : ∃ u : V₃ → V₃,
    (∀ i, ContDiffOn ℝ 3 (fun x => u x i) (ball 0 1)) ∧
      strainField u (0 : V₃) 0 0 = 2 ∧ strainField u (0 : V₃) 0 1 = 1 := by
  let ε (i j : Fin 3) (_ : V₃) : ℝ := if i = j then 2 else 1
  have hs (x : V₃) (_ : x ∈ ball (0 : V₃) 1) (i j : Fin 3) : ε i j x = ε j i x :=
    by simp [ε, eq_comm]
  have hc (x : V₃) (_ : x ∈ ball (0 : V₃) 1) (i j k l : Fin 3) :
      partialDeriv (partialDeriv (ε i j) k) l x +
        partialDeriv (partialDeriv (ε k l) i) j x -
        partialDeriv (partialDeriv (ε i k) j) l x -
        partialDeriv (partialDeriv (ε j l) i) k x = 0 := by
    have hfirst (a b c : Fin 3) : partialDeriv (ε a b) c = fun _ : V₃ => 0 := by
      funext z
      by_cases hab : a = b <;> simp [ε, partialDeriv, hab]
    simp only [hfirst]
    simp [partialDeriv]
  obtain ⟨u, huC, hu⟩ := saintVenant_displacement_of_compatibility_3d
    (convex_ball (0 : V₃) 1) isOpen_ball ε (fun _ _ => contDiffOn_const) hs hc
  have hz : (0 : V₃) ∈ ball 0 1 := mem_ball_self one_pos
  exact ⟨u, huC, by simpa [ε] using hu 0 hz 0 0, by simpa [ε] using hu 0 hz 0 1⟩

end Coelestis.Elasticity
