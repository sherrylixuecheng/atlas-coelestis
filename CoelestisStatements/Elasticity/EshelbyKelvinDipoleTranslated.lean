import CoelestisStatements.Elasticity.EshelbyKelvinDipoleDistribution
import Physlib.SpaceAndTime.Space.Translations

/-! # EA-14 · Distributional Kelvin dipoles centered at inclusion source points -/

set_option autoImplicit false

open Physlib.Distribution
open scoped Space

namespace Coelestis.Elasticity

/-- The translated Kelvin dipole has its differentiated point-force source at the chosen point. -/
theorem eshelby_kelvin_dipole_translated_distributional_navier (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (a : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    ∃ hG : ∀ i, Space.IsDistBounded (fun x : Space 3 =>
        kelvinPartial (fun z => kelvinDisplacement μ ν F z i) k (x - Space.basis.repr.symm a).val),
      ∀ i : Fin 3,
        μ • (Δᵈ (Space.distOfFunction _ (hG i))) +
          (lam + μ) • Space.distDeriv i
            (∑ j : Fin 3, Space.distDeriv j (Space.distOfFunction _ (hG j))) =
          (-F i) • Space.distDeriv k (diracDelta ℝ (Space.basis.repr.symm a)) := by
  sorry

end Coelestis.Elasticity
