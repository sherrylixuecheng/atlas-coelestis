import CoelestisStatements.Astrophysics.BondiPolytropic
import Mathlib.Topology.Order.IntermediateValue

/-!
# AC-16 · The monatomic Bondi endpoint

At γ = 5/3 a differentiable steady flow obeying the local wind and
Bernoulli identities cannot reach the sound speed at a positive radius.
At the critical normalized flux, the subsonic root of the endpoint
Bernoulli equation tends to Mach one at zero radius from above.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- At γ = 5/3 the local Bernoulli and wind equations rule out an ordinary
sonic point at positive radius when the ambient sound speed is positive. -/
theorem bondi_monatomic_no_positive_sonic_point {G M c r a v vPrime : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hv : 0 < v)
    (hBern : v ^ 2 / 2 + 3 * a / 2 - G * M / r = 3 * c ^ 2 / 2)
    (hWind : r ^ 2 * (v ^ 2 - a) * vPrime = v * (2 * a * r - G * M)) :
    v ^ 2 ≠ a := by
  sorry

/-- For x = r c∞² / (GM), t = √Mach, and normalized flux λ = 1/4,
the endpoint Bernoulli equation is this polynomial identity. -/
def IsBondiMonatomicSubsonicRoot (x t : ℝ) : Prop :=
  t ∈ Ioo (0 : ℝ) 1 ∧ t ^ 4 + 3 = 4 * t * (1 + 3 * x / 2)

/-- At each positive normalized radius there is exactly one critical subsonic root. -/
theorem bondi_monatomic_subsonic_root_unique (x : ℝ) (hx : 0 < x) :
    ∃! t, IsBondiMonatomicSubsonicRoot x t := by
  sorry

/-- The critical subsonic normalized profile approaches unit Mach number
as the normalized radius approaches zero from above. -/
theorem bondi_monatomic_subsonic_mach_at_zero :
    ∃ t : ℝ → ℝ,
      (∀ x > 0, IsBondiMonatomicSubsonicRoot x (t x)) ∧
      Tendsto (fun x => t x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  sorry

end Coelestis.Astrophysics
