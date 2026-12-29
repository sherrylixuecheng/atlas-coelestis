import CoelestisStatements.Electromagnetism.LorenzGaugeResidualAssembly
import CoelestisStatements.Electromagnetism.RetardedPastCompactMaxwellAssembly
import Physlib.Electromagnetism.Dynamics.IsExtrema

/-!
# EL-08 · The sourced Maxwell field of retarded Lorenz-gauge potentials

For a smooth conserved four-current on flat Minkowski spacetime with
past-compact support, the causal Lorenz-gauge potential solves Physlib's
sourced Maxwell equation `∂_μ F^{μν} = μ₀ J^ν`. The wave operator uses
the Minkowski time coordinate with light speed one. The permeability
`μ₀` appears explicitly in the normalized wave source.

The divergence of the actual antisymmetric field-strength tensor is the
wave operator minus the raised derivative of the potential divergence.
For any competing smooth Maxwell potential with past-compact coordinate
supports, a retarded scalar correction puts it in Lorenz gauge and
preserves its field strength. Scalar wave uniqueness then identifies
the two field strengths without requiring the competing potential to
be in any prescribed gauge.

Catalogue id: EL-08.
-/

set_option autoImplicit false

open Electromagnetism ElectromagneticPotential Minkowski KleinGordon.Spacetime GreenOperator
  WaveEquation SpaceTime minkowskiMatrix realLorentzTensor TensorSpecies Tensor
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- In Lorenz gauge, Physlib's sourced Maxwell equation is equivalent to
the componentwise wave equation with source `μ₀ J`. -/
theorem lorenz_isExtrema_iff_wave {d : ℕ} (𝓕 : FreeSpace)
    (A : ElectromagneticPotential d) (J : LorentzCurrentDensity d)
    (hA : ContDiff ℝ ∞ A) (hJ : ContDiff ℝ ∞ J)
    (hLorenz : ∀ x, ∑ μ, ∂_ μ (fun y => A y μ) x = 0) :
    IsExtrema 𝓕 A J ↔
      ∀ ν, (∑ μ, (η μ μ : ℝ) • ∂_ μ (∂_ μ (fun x => A x ν))) = fun x => 𝓕.μ₀ * J x ν := by
  sorry

/-- Existence of a causal smooth Maxwell potential in Lorenz gauge and
uniqueness of its field strength within smooth Maxwell potentials with
past-compact coordinate supports. -/
theorem retarded_maxwell_field_exists_unique {d : ℕ} (𝓕 : FreeSpace)
    (J : LorentzCurrentDensity d) (hJ : ContDiff ℝ ∞ J)
    (hJPC : (causalRelation d).IsPastCompact (tsupport J))
    (hConserved : ∀ x, ∑ μ, ∂_ μ (fun y => J y μ) x = 0) :
    ∃ A : ElectromagneticPotential d,
      ContDiff ℝ ∞ A ∧ IsExtrema 𝓕 A J ∧
      (∀ μ, tsupport (fun x => A x μ) ⊆ (causalRelation d).causalFuture (tsupport J)) ∧
      (∀ x, ∑ μ, ∂_ μ (fun y => A y μ) x = 0) ∧
      ∀ B : ElectromagneticPotential d, ContDiff ℝ ∞ B →
        (∀ μ, (causalRelation d).IsPastCompact (tsupport (fun x => B x μ))) →
        IsExtrema 𝓕 B J → B.toFieldStrength = A.toFieldStrength := by
  sorry

end Coelestis.Electromagnetism
