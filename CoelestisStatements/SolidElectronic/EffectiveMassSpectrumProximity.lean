import CoelestisStatements.SolidElectronic.EffectiveMassTimePropagation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# BS-09 · Spectral proximity of a continuum effective-mass quasimode

A nonzero quasimode for a bounded self-adjoint operator locates a point in
its real operator spectrum within its norm-normalized residual. The
argument uses the extremal spectrum of the self-adjoint inverse of the
shifted operator whenever the trial energy is in the resolvent set.

On the compact continuum momentum window, the BS-41 pointwise residual
bound gives an L² bound with the square root of the window length. A
supplied bounded symmetric L² realization of the envelope operator then
gives a quantitative distance and a true spectral point. A point in the
operator spectrum need not have an eigenvector. Construction of the L²
realization and spectral estimates for an unbounded full Hamiltonian are
separate.

Catalogue parent: BS-09. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace Coelestis.SolidElectronic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A nonzero Hilbert-space quasimode bounds the distance to the real spectrum
of a bounded self-adjoint operator and yields a spectral witness. -/
theorem effective_mass_quasimode_spectrum_distance
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (f : H) (hf : f ≠ 0) (E : ℝ) :
    let r := ‖T f - (E : ℂ) • f‖ / ‖f‖
    Metric.infDist E (spectrum ℝ T) ≤ r ∧
      ∃ nearby ∈ spectrum ℝ T, dist E nearby ≤ r := by
  sorry

/-- The BS-41 shrinking-window residual places the trial energy near the
real spectrum of the supplied bounded L² envelope realization. -/
theorem effective_mass_continuum_spectrum_distance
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
      A p (ψ δ p) + (∫ q in Icc (-δ) δ, V δ (p - q) • ψ δ q) = (energy δ : ℂ) • ψ δ p)
    (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (B : EffectiveMassWindowL2 δ →L[ℂ] EffectiveMassWindowL2 δ)
    (hB : (B : EffectiveMassWindowL2 δ →ₗ[ℂ] EffectiveMassWindowL2 δ).IsSymmetric)
    (f : EffectiveMassWindowL2 δ) (hf₀ : f ≠ 0)
    (hf : ⇑f =ᵐ[volume.restrict (Icc (-δ) δ)] fun q => ⟪u q, ψ δ q⟫_ℂ)
    (hAction : ⇑(B f) =ᵐ[volume.restrict (Icc (-δ) δ)]
      continuumEnvelopeAction (-δ) δ (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0))
        (V δ) (fun q => ⟪u q, ψ δ q⟫_ℂ)) :
    let r := Real.sqrt (2 * δ) *
      ((M * C / 6 + 4 * K * (L : ℝ) * C + 4 * K ^ 2 * C / g) * δ ^ 3) / ‖f‖
    Metric.infDist (energy δ) (spectrum ℝ B) ≤ r ∧
      ∃ nearby ∈ spectrum ℝ B, dist (energy δ) nearby ≤ r := by
  sorry

end Coelestis.SolidElectronic
