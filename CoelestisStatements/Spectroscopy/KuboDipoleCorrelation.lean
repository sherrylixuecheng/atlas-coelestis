import CoelestisStatements.Spectroscopy.KuboGaussianPhaseLimit

/-!
# SP-13 · Two-time correlation of a phase-modulated dipole

The unit-magnitude complex dipole rotates at a fixed carrier angular
frequency plus a real, pathwise locally integrable frequency fluctuation.
The two-time product cancels the phase accumulated before the observation
interval. For centered Gaussian modulation with exponential covariance,
apply the Gaussian quadrature result on the translated interval to
obtain the Hermitian Kubo lag correlation. The model here supplies a
dipole trace to weak-drive spectroscopy; it does not model backreaction
of the optical field on the fluctuating frequency.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate Topology

namespace Coelestis.Spectroscopy

/-- Unit-amplitude dipole with angular carrier frequency `ω₀` and accumulated noise. -/
noncomputable def kuboPhaseDipole {Ω : Type*} (X : Ω → ℝ → ℝ) (ω₀ : ℝ)
    (ω : Ω) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ω₀ * t + ∫ u in (0 : ℝ)..t, X ω u : ℝ) : ℂ))

/-- The two-time product depends on the accumulated modulation between the two times. -/
theorem kubo_phase_dipole_product {Ω : Type*} (X : Ω → ℝ → ℝ) (ω₀ : ℝ)
    (hPath : ∀ ω a b, IntervalIntegrable (X ω) volume a b) (ω : Ω) (t s : ℝ) :
    kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) =
      Complex.exp (Complex.I * ((ω₀ * (t - s) + ∫ u in s..t, X ω u : ℝ) : ℂ)) := by
  sorry

/-- The Gaussian Kubo envelope is the two-time correlation of the phase-modulated dipole,
with the carrier phase retained and the envelope evaluated at the absolute lag. -/
theorem kubo_phase_dipole_correlation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ Δ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hPath : ∀ ω a b, IntervalIntegrable (X ω) volume a b)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hQuad : ∀ s ℓ : ℝ, 0 ≤ ℓ →
      ∃ (nodes : ℕ → Finset ℝ) (weights : ℕ → ℝ → ℝ) (M : Ω → ℝ),
        MemLp M 2 P ∧
        (∀ᵐ ω ∂P, ∀ n, ‖∑ u ∈ nodes n, weights n u * X ω (u + s)‖ ≤ ‖M ω‖) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n => ∑ u ∈ nodes n, weights n u * X ω (u + s))
          atTop (𝓝 (kuboRandomPhase (fun ω u => X ω (u + s)) ℓ ω))))
    (hFirst : ∀ s ℓ : ℝ, 0 ≤ ℓ → Integrable (fun p : Ω × ℝ => X p.1 (p.2 + s))
      (P.prod (volume.restrict (Icc 0 ℓ))))
    (hPair : ∀ s ℓ : ℝ, 0 ≤ ℓ →
      Integrable (fun p : Ω × (ℝ × ℝ) => X p.1 (p.2.1 + s) * X p.1 (p.2.2 + s))
        (P.prod ((volume.restrict (Icc 0 ℓ)).prod (volume.restrict (Icc 0 ℓ)))))
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ))
    (t s : ℝ) :
    (∫ ω, kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) ∂P) =
      Complex.exp (Complex.I * (↑(ω₀ * (t - s)) : ℂ)) *
        (Real.exp (-(Δ ^ 2 * τ ^ 2 *
          (Real.exp (-|t - s| / τ) + |t - s| / τ - 1))) : ℂ) := by
  sorry

end Coelestis.Spectroscopy
