import CoelestisStatements.Plasma.GradShafranovRegularFlux
import CoelestisStatements.Plasma.GradShafranovCartesian

/-!
# PL-29 · Cartesian equilibrium from regular meridional flux levels

On an open positive-radius meridional domain, assume a globally C² flux ψ with nonzero
differential on the domain, preconnected levels, differentiable toroidal function F and
pressure p, and positive permeability μ. The cylindrical balance uses the current from
the flux operator. A transverse line and its local inverse give differentiable profiles
on the attained flux values. The chain rule yields the scalar equation, and a smooth
cutoff extends each profile germ to a differentiable function for the Cartesian theorem.
No assumption of a single transverse coordinate is needed. Critical levels, the axis,
disconnected levels and boundary conditions are outside this result.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter Set
open scoped Topology

/-- A differentiable quantity factoring through a regular flux has a differentiable
profile at every attained value, even if the profile is arbitrary outside the image. -/
theorem gradShafranov_profile_differentiable
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F : ℝ × ℝ → ℝ) (G : ℝ → ℝ)
    (hFactor : ∀ q ∈ D, F q = G (ψ q))
    (q : ℝ × ℝ) (hq : q ∈ D) (hψ : ContDiffAt ℝ 1 ψ q)
    (hRegular : fderiv ℝ ψ q ≠ 0) (hF : DifferentiableAt ℝ F q) :
    DifferentiableAt ℝ G (ψ q) := by
  sorry

/-- The cylindrical equilibrium determines differentiable flux profiles and the
Grad–Shafranov equation. At each Cartesian point above the domain the profile germs
admit differentiable representatives satisfying Cartesian force balance. -/
theorem gradShafranov_regular_cartesian_equilibrium
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F p : ℝ × ℝ → ℝ) (μ : ℝ)
    (hμ : 0 < μ) (hR : ∀ q ∈ D, 0 < q.1) (hψ : ContDiff ℝ 2 ψ)
    (hF : ∀ q ∈ D, DifferentiableAt ℝ F q) (hp : ∀ q ∈ D, DifferentiableAt ℝ p q)
    (hRegular : ∀ q ∈ D, fderiv ℝ ψ q ≠ 0)
    (hConnected : ∀ c : ℝ, IsPreconnected {q ∈ D | ψ q = c})
    (hBalance : ∀ q ∈ D,
      let BR := -fluxDerivZ ψ q / q.1
      let BZ := fluxDerivR ψ q / q.1
      let Bφ := F q / q.1
      let JR := -fluxDerivZ F q / (μ * q.1)
      let JZ := fluxDerivR F q / (μ * q.1)
      let Jφ := -gradShafranovOperator q.1 (fluxDerivR ψ q)
        (fluxDerivR (fluxDerivR ψ) q) (fluxDerivZ (fluxDerivZ ψ) q) / (μ * q.1)
      Jφ * BZ - JZ * Bφ = fluxDerivR p q ∧
        JR * Bφ - Jφ * BR = fluxDerivZ p q ∧ JZ * BR - JR * BZ = 0) :
    ∃ G P : ℝ → ℝ, (∀ q ∈ D, F q = G (ψ q) ∧ p q = P (ψ q)) ∧
      (∀ q ∈ D, DifferentiableAt ℝ G (ψ q) ∧ DifferentiableAt ℝ P (ψ q) ∧
        gradShafranovOperator q.1 (fluxDerivR ψ q)
          (fluxDerivR (fluxDerivR ψ) q) (fluxDerivZ (fluxDerivZ ψ) q) +
          G (ψ q) * deriv G (ψ q) + μ * q.1 ^ 2 * deriv P (ψ q) = 0) ∧
      (∀ x : Fin 3 → ℝ, (cylRadius x, x 2) ∈ D →
        ∃ g w : ℝ → ℝ, Differentiable ℝ g ∧ Differentiable ℝ w ∧
          g =ᶠ[𝓝 (ψ (cylRadius x, x 2))] G ∧ w =ᶠ[𝓝 (ψ (cylRadius x, x 2))] P ∧
          ∀ i, crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ g) x) (axisymField ψ g x) i =
            partialDeriv3 (fun y => w (ψ (cylRadius y, y 2))) x i) := by
  sorry

end Coelestis.Plasma
