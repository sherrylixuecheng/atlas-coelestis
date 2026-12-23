import Coelestis.ParticlePhysics.PartonDiracRepresentation
import Coelestis.ParticlePhysics.PartonShellConvolution

/-!
# PP-50.1 · Prescribed spin-half parton trace and affine shell scaling identity

This module fixes a finite-dimensional, massless collinear one-photon parton
model. Its conclusion has three parts: the four-dimensional trace of the
product of four parton slash matrices `p' j p k` equals
`4 (⟪p',j⟫⟪p,k⟫ - ⟪p',p⟫⟪j,k⟫ + ⟪p',k⟫⟪j,p⟫)`; the regulated shell convolution
of a bounded-continuous test density `g` tends, as `ε → 0⁺`, to
`-2π i` times the transverse DIS tensor with `F₁ = ρ x / 2` and
`F₂ = x ρ x`; and the Callan–Gross coefficient identity
`x ρ x = 2 x (ρ x / 2)`.

The hypotheses are a null parent momentum `P`, positive `P·q`, spacelike
transfer `q`, a null outgoing momentum `x P + q`, and the density matching
`g x = (ρ x / x) * spinHalfPartonNumerator …` at the selected fraction.

Proof sketch: the trace is `parton_dirac_current_trace`; the convolution
limit and coefficient identity are the two parts of
`spin_half_parton_weak_convolution`.

QCD factorization, empirical Bjorken scaling, target-mass and higher-twist
effects, radiative corrections and a first-principles hadronic convolution
are outside scope. Catalogue: PP-50 (proposition PP-50.1), scope-closed child
of PP-22.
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
  exact ⟨parton_dirac_current_trace p p' j k,
    (spin_half_parton_weak_convolution P q x ρ μ ν g hP hPq hq hOut hDensity).1,
    (spin_half_parton_weak_convolution P q x ρ μ ν g hP hPq hq hOut hDensity).2⟩

end Coelestis.ParticlePhysics
