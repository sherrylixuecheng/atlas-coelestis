import CoelestisStatements.Elasticity.EshelbyKelvinDipoleTranslated

/-! # EA-14 · Weak test pairing of a translated Kelvin dipole -/

set_option autoImplicit false

open MeasureTheory
open scoped Space SchwartzMap

namespace Coelestis.Elasticity

/-- In the weak Navier pairing, the source of a translated Kelvin dipole is a test derivative at its center. -/
theorem eshelby_kelvin_dipole_translated_weak_pairing (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (a : EuclideanSpace ℝ (Fin 3)) (i k : Fin 3) (η : 𝓢(Space 3, ℝ)) :
    μ * (∑ j : Fin 3, ∫ x,
      Space.deriv j (Space.deriv j (η : Space 3 → ℝ)) x *
        kelvinPartial (fun z => kelvinDisplacement μ ν F z i) k (x - Space.basis.repr.symm a).val) +
      (lam + μ) * (∑ j : Fin 3, ∫ x,
        Space.deriv j (Space.deriv i (η : Space 3 → ℝ)) x *
          kelvinPartial (fun z => kelvinDisplacement μ ν F z j) k (x - Space.basis.repr.symm a).val) =
      F i * Space.deriv k (η : Space 3 → ℝ) (Space.basis.repr.symm a) := by
  sorry

end Coelestis.Elasticity
