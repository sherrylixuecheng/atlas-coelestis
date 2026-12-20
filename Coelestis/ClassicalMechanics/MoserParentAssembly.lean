import Coelestis.ClassicalMechanics.MoserPullbackTransport
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Operator
namespace Coelestis.ClassicalMechanics
/-- Human reference: Moser, Trans. Amer. Math. Soc. 120 (1965), 286--294,
https://doi.org/10.1090/S0002-9947-1965-0180455-6.  This is the coordinate
pullback-invariance identity along a supplied smooth trajectory. -/
theorem moser_parent_pullback_assembly {n : ℕ}
    (J Ω A Ωdot : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hJ : ∀ t, HasDerivAt J (A t * J t) t)
    (hJT : ∀ t, HasDerivAt (fun s => (J s)ᵀ) ((J t)ᵀ * (A t)ᵀ) t)
    (hΩ : ∀ t, HasDerivAt Ω (Ωdot t) t)
    (hMoser : ∀ t, Ωdot t + (A t)ᵀ * Ω t + Ω t * A t = 0)
    (t : ℝ) : (J t)ᵀ * Ω t * J t = (J 0)ᵀ * Ω 0 * J 0 :=
  moser_pullback_transport J Ω A Ωdot hJ hJT hΩ hMoser t
end Coelestis.ClassicalMechanics
