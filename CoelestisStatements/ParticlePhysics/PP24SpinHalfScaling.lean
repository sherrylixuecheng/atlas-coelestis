import CoelestisStatements.ParticlePhysics.PartonDiracRepresentation
import CoelestisStatements.ParticlePhysics.PartonShellConvolution

/-!
# PP-24.1 · Prescribed spin-half parton trace and shell scaling identity

This child fixes a finite-dimensional, massless collinear one-photon parton model.
The Dirac current numerator is the four-dimensional chiral Clifford trace, and the
incoming parton density is represented by a bounded-continuous shell test function
whose value at the selected fraction is prescribed by the reduced numerator.
The theorem combines those two identities with the affine shell Jacobian and gives
`F₁ = ρ x / 2` and `F₂ = x ρ x`.

The assumptions are explicit null parent and outgoing momenta, spacelike transfer,
positive `P·q`, and the stated density matching. QCD factorization, target-mass and
higher-twist effects, radiative corrections, empirical Bjorken scaling, and a
first-principles derivation of the hadronic convolution are outside this scope.
-/

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction Lorentz.Vector
namespace Coelestis.ParticlePhysics

open Coelestis.QuantumFieldTheory

 theorem pp24_spin_half_trace_convolution_scaling
    (p p' j k : Lorentz.Vector)
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (x : ℝ) (ρ : ℝ → ℝ)
    (μ ν : Fin 1 ⊕ Fin 3) (g : ℝ →ᵇ ℝ)
    (hP : disDot P P = 0) (hPq : 0 < disDot P q) (hq : disDot q q < 0)
    (hOut : disDot (fun i => x * P i + q i) (fun i => x * P i + q i) = 0)
    (hDensity : g x = (ρ x / x) *
      spinHalfPartonNumerator (fun i => x * P i) (fun i => x * P i + q i) μ ν) :
    Matrix.trace (partonSlash p' * partonSlash j * partonSlash p * partonSlash k) =
      4 * ((⟪p', j⟫ₘ : ℂ) * ⟪p, k⟫ₘ - (⟪p', p⟫ₘ : ℂ) * ⟪j, k⟫ₘ +
        (⟪p', k⟫ₘ : ℂ) * ⟪j, p⟫ₘ) ∧
    Tendsto (fun ε : ℝ => ∫ ξ,
      scalarPropagatorJump ((2 * disDot P q) * (ξ - x)) ε * (g ξ : ℂ))
      (𝓝[>] 0)
      (𝓝 ((↑(-2 * Real.pi * transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν) : ℂ) *
        Complex.I)) ∧ x * ρ x = 2 * x * (ρ x / 2) := by
  sorry

end Coelestis.ParticlePhysics
