import Coelestis.ParticlePhysics.ElectroweakPotentialMassParent
import Mathlib.Tactic.NormNum

namespace Coelestis.ParticlePhysics.Test

open StandardModel Matrix Complex

/-! With `μ² = 4`, `λ = 1`, and `g = g' = 1`, the constant field `(0, √2)` minimizes
the potential. Turning on only `W¹ = 1` gives a kinetic term of `1/2`. -/

example : let P : HiggsField.Potential := ⟨4, 1⟩
    IsMinOn (fun (ψ, y) => P.toFun ψ y) Set.univ
      (HiggsField.const (HiggsVec.ofReal 2), (0 : SpaceTime)) := by
  intro P
  apply ((electroweak_potential_vacuum P (by norm_num [P]) (by norm_num [P])).1
    (HiggsField.const (HiggsVec.ofReal 2)) 0).mpr
  refine ⟨1, ?_⟩
  norm_num [P, map_one, one_apply_eq_self]

example : (∑ k, Complex.normSq
    ((((-I) • higgsGaugeAction 1 1 1 0 0 0) *ᵥ (HiggsVec.ofReal 2).ofLp) k)) = 1 / 2 := by
  let P : HiggsField.Potential := ⟨4, 1⟩
  have h := (electroweak_masses_from_higgs_potential P (by norm_num [P]) (by norm_num [P])
    (gp := 1) one_pos).1 (0 : SpaceTime) 1 0 0 0
  norm_num [P, dotProduct, Fin.sum_univ_two] at h ⊢
  exact h

end Coelestis.ParticlePhysics.Test
