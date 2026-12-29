import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.GreenOperators
import Physlib.Electromagnetism.Kinematics.EMPotential
import Physlib.Electromagnetism.Dynamics.CurrentDensity

/-!
# EL-08 · Retarded Lorenz-gauge potentials for past-compact currents

In flat Minkowski spacetime with light speed one and the electromagnetic
coupling absorbed into the four-current, a smooth conserved current with
past-compact support has a smooth retarded potential. Each coordinate solves
the sourced wave equation, its support lies in the causal future of the
current, and the potential satisfies the Lorenz condition. Uniqueness holds
among smooth potentials with past-compact coordinate supports.

The construction uses the localized scalar retarded Green operator.
The divergence satisfies the homogeneous wave equation by current
conservation and vanishes by past-compact uniqueness.
Catalogue id: EL-08.
-/

set_option autoImplicit false

open Electromagnetism Minkowski KleinGordon.Spacetime GreenOperator WaveEquation SpaceTime
  minkowskiMatrix
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- A smooth conserved past-compact four-current has a causal retarded
potential in Lorenz gauge, unique among smooth past-compact solutions of the
component wave equations. -/
theorem retarded_pastCompact_maxwell {d : ℕ} (J : LorentzCurrentDensity d)
    (hJ : ContDiff ℝ ∞ J) (hJPC : (causalRelation d).IsPastCompact (tsupport J))
    (hConserved : ∀ x, ∑ μ, ∂_ μ (fun y => J y μ) x = 0) :
    ∃ A : ElectromagneticPotential d,
      ContDiff ℝ ∞ A ∧
      (∀ μ, (∑ ν, (η ν ν : ℝ) • ∂_ ν (∂_ ν (fun x => A x μ))) = fun x => J x μ) ∧
      (∀ μ, tsupport (fun x => A x μ) ⊆ (causalRelation d).causalFuture (tsupport J)) ∧
      (∀ x, ∑ μ, ∂_ μ (fun y => A y μ) x = 0) ∧
      ∀ B : ElectromagneticPotential d, ContDiff ℝ ∞ B →
        (∀ μ, (causalRelation d).IsPastCompact (tsupport (fun x => B x μ))) →
        (∀ μ, (∑ ν, (η ν ν : ℝ) • ∂_ ν (∂_ ν (fun x => B x μ))) = fun x => J x μ) →
        B = A := by
  sorry

end Coelestis.Electromagnetism
