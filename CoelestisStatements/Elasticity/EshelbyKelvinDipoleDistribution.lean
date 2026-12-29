import CoelestisStatements.Elasticity.KelvinWeakGradient

/-! # EA-14 · The displacement kernel of a Kelvin force dipole -/

set_option autoImplicit false

open Physlib.Distribution
open scoped Space

namespace Coelestis.Elasticity

/-- The actual classical Kelvin dipole displacement has precisely a differentiated point-force source. -/
theorem eshelby_kelvin_dipole_distributional_navier (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (k : Fin 3) :
    ∃ hG : ∀ i, Space.IsDistBounded
        (fun x : Space 3 => kelvinPartial (fun z => kelvinDisplacement μ ν F z i) k x.val),
      ∀ i : Fin 3,
        μ • (Δᵈ (Space.distOfFunction _ (hG i))) +
          (lam + μ) • Space.distDeriv i
            (∑ j : Fin 3, Space.distDeriv j (Space.distOfFunction _ (hG j))) =
          (-F i) • Space.distDeriv k (diracDelta ℝ (0 : Space 3)) := by
  sorry

end Coelestis.Elasticity
