import CoelestisStatements.Nonequilibrium.MaxwellReflectionSupport
import CoelestisStatements.Nonequilibrium.CartesianMaxwellInvariant
import CoelestisStatements.Nonequilibrium.CollisionSymmetrization

/-!
# NE-19 · Equality in the homogeneous Boltzmann H-theorem

Use strictly positive densities, a full-support collision measure and
a kernel positive almost everywhere. Twice differentiable log densities
on the coordinate axes suffice. The only tail test needed is that the
density at two opposite velocities is below its value at rest, as holds
for rapidly decaying densities. No symmetry about zero drift is imposed.
-/

set_option autoImplicit false
open MeasureTheory BoltzmannGaussian Filter
namespace Coelestis.Nonequilibrium

noncomputable def gasVelocity (x y z : ℝ) : Velocity3 := WithLp.toLp 2 ![x,y,z]

abbrev GasCollision := Velocity3 × Velocity3 × Direction3

noncomputable def gasIncoming (f : Velocity3 → ℝ) (p : GasCollision) :=
  f p.1 * f p.2.1

noncomputable def gasOutgoing (f : Velocity3 → ℝ) (p : GasCollision) :=
  f (postVelocity p.1 p.2.1 p.2.2) * f (postPartnerVelocity p.1 p.2.1 p.2.2)

/-- The exponential form includes arbitrary drift and strictly negative curvature. -/
def GasMaxwellian (f : Velocity3 → ℝ) : Prop :=
  ∃ a b c d β : ℝ, 0 < β ∧ ∀ v, f v =
    Real.exp (a + b * v 0 + c * v 1 + d * v 2 - β * ‖v‖^2)

/-- Regularity and a weak tail condition on a snapshot of the gas. -/
structure GasRegular (f : Velocity3 → ℝ) : Prop where
  pos : ∀ v, 0 < f v
  cont : Continuous f
  smooth : ∀ u : ℝ → Velocity3, (u = (fun x => gasVelocity x 0 0) ∨
    u = (fun x => gasVelocity 0 x 0) ∨ u = (fun x => gasVelocity 0 0 x)) →
    Differentiable ℝ (fun x => Real.log (f (u x))) ∧
    Differentiable ℝ (deriv (fun x => Real.log (f (u x))))
  tail : ∃ r : ℝ, f (gasVelocity r 0 0) < f (gasVelocity 0 0 0) ∧
    f (gasVelocity (-r) 0 0) < f (gasVelocity 0 0 0)

/-- The usual Euclidean norm in the coordinates used by the invariant lemma. -/
theorem gas_velocity_energy (x y z : ℝ) :
    ‖gasVelocity x y z‖^2 = x^2 + y^2 + z^2 := by
  sorry

/-- Detailed balance almost everywhere implies a drifting Maxwellian.
The sign follows by cancelling the odd part at opposite tail velocities. -/
theorem gas_maxwellian_of_balance (μ : Measure GasCollision) [μ.IsOpenPosMeasure]
    (f : Velocity3 → ℝ) (h : GasRegular f) (he : gasIncoming f =ᵐ[μ] gasOutgoing f) :
    GasMaxwellian f := by
  sorry

/-- The converse uses the actual reflection map and both conservation laws. -/
theorem gas_balance_of_maxwellian {f : Velocity3 → ℝ} (h : GasMaxwellian f)
    (p : GasCollision) : gasIncoming f p = gasOutgoing f p := by
  sorry

/-- Equality criterion for the actual collision integral. -/
theorem gas_dissipation_eq_zero (μ : Measure GasCollision) [μ.IsOpenPosMeasure]
    (K : GasCollision → ℝ) (hk : ∀ᵐ p ∂μ, 0 < K p)
    (f : Velocity3 → ℝ) (h : GasRegular f)
    (hi : Integrable (fun p => K p * collisionEntropyPair (gasIncoming f p) (gasOutgoing f p)) μ) :
    collisionEntropyDissipation μ K (gasIncoming f) (gasOutgoing f) = 0 ↔ GasMaxwellian f := by
  sorry

end Coelestis.Nonequilibrium
