import CoelestisStatements.SolidElectronic.EffectiveMassContinuumWindow
import CoelestisStatements.SolidElectronic.EffectiveMassBandLeakage

/-!
# BS-09 · Small-window convergence on the effective-mass energy scale

Consider the continuum scalar-potential fibre equation on the momentum
window [-δ, δ]. Assume a bounded continuous fibre state, a fixed normalized
Lipschitz band, a uniform complement gap, a smooth stationary dispersion,
and an O(δ) Fourier kernel on the transfer window. The latter scaling
keeps the convolution term at the O(δ²) kinetic energy scale. Orthogonal
projection controls the complement by the integral potential strength
divided by the gap. Together with the continuum residual formula this gives
a uniform O(δ) bound after division by δ². The fibre equation, spectral gap
and Bloch frame are inputs.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false

namespace Coelestis.SolidElectronic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A gap on the band complement bounds the unprojected part of a continuous
fibre solution by the convolution strength. -/
theorem effective_mass_continuum_gap_leakage
    (a b : ℝ) (u : H) (hu : ‖u‖ = 1) (ψ : ℝ → H) (K : ℝ → ℂ)
    (A : H →ₗ[ℂ] H) (hA : A.IsSymmetric) (ε energy g p : ℝ)
    (hg : 0 < g) (hband : A u = (ε : ℂ) • u)
    (hgap : ∀ v : H, ⟪u, v⟫_ℂ = 0 → g * ‖v‖ ≤ ‖A v - (energy : ℂ) • v‖)
    (hEq : A (ψ p) + (∫ q in Icc a b, K q • ψ q) = (energy : ℂ) • ψ p) :
    ‖effectiveMassLeakage u (ψ p)‖ ≤ (∫ q in Icc a b, ‖K q‖ * ‖ψ q‖) / g := by
  sorry

/-- Under weak, slow convolution scaling and a uniform isolation gap, the
quadratic-envelope residual divided by δ² vanishes uniformly in the
shrinking momentum window. -/
theorem effective_mass_continuum_scaled_residual
    (ε : ℝ → ℝ) (V : ℝ → ℝ → ℂ) (u : ℝ → H) (ψ : ℝ → ℝ → H)
    (energy : ℝ → ℝ) (A : ℝ → H →ₗ[ℂ] H)
    (g M K C : ℝ) (hg : 0 < g) (hM : 0 ≤ M) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hV : ∀ δ, Continuous (V δ)) (hψ : ∀ δ, Continuous (ψ δ))
    (hu : ∀ q, ‖u q‖ = 1) {L : NNReal} (hLip : LipschitzWith L u)
    (hsmooth : ContDiff ℝ 3 ε) (hstationary : deriv ε 0 = 0)
    (hthird : ∀ t ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 3 ε t| ≤ M)
    (hAsymmetric : ∀ p, (A p).IsSymmetric)
    (hband : ∀ p, A p (u p) = (ε p : ℂ) • u p)
    (hgap : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Icc (-δ) δ, ∀ v : H,
      ⟪u p, v⟫_ℂ = 0 → g * ‖v‖ ≤ ‖A p v - (energy δ : ℂ) • v‖)
    (hkernel : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ k ∈ Icc (-(2 * δ)) (2 * δ), ‖V δ k‖ ≤ K * δ)
    (hbound : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ q ∈ Icc (-δ) δ, ‖ψ δ q‖ ≤ C)
    (hEq : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Icc (-δ) δ,
      A p (ψ δ p) + (∫ q in Icc (-δ) δ, V δ (p - q) • ψ δ q) = (energy δ : ℂ) • ψ δ p) :
    let f := fun δ q => ⟪u q, ψ δ q⟫_ℂ
    let residual := fun δ p =>
      ‖continuumEnvelopeAction (-δ) δ (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0))
        (V δ) (f δ) p - (energy δ : ℂ) * f δ p‖ / δ ^ 2
    (∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Icc (-δ) δ,
      residual δ p ≤ (M * C / 6 + 4 * K * (L : ℝ) * C + 4 * K ^ 2 * C / g) * δ) ∧
    (∀ p : ℝ → ℝ, (∀ᶠ δ in 𝓝[>] (0 : ℝ), p δ ∈ Icc (-δ) δ) →
      Tendsto (fun δ => residual δ (p δ)) (𝓝[>] 0) (𝓝 0)) := by
  sorry

end Coelestis.SolidElectronic
