import CoelestisStatements.SolidElectronic.EffectiveMassContinuumScaling
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.L2Space

/-!
# BS-09 · Time propagation of a continuum effective-mass quasimode

For a bounded symmetric Hamiltonian, comparison of the unitary evolution
of a quasimode with its scalar phase gives a norm error bounded by elapsed
time times the stationary residual norm. On a shrinking momentum window,
the projected residual estimate supplies the L² residual bound. The
Hamiltonian's continuum action and the isolated-band data are supplied.
Reconstruction of general microscopic wave packets and unbounded
Hamiltonians are separate. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open NormedSpace MeasureTheory Set
open scoped InnerProductSpace

namespace Coelestis.SolidElectronic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded-Hamiltonian Schrödinger flow with ℏ = 1. -/
noncomputable def effectiveMassSchrodingerFlow (A : H →L[ℂ] H) (t : ℝ) (f : H) : H :=
  exp (t • ((-Complex.I) • A)) f

/-- A stationary quasimode follows its scalar phase up to elapsed time times the residual norm. -/
theorem effectiveMass_quasimode_time_error (A : H →L[ℂ] H)
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (f : H) (energy t : ℝ) (ht : 0 ≤ t) :
    ‖effectiveMassSchrodingerFlow A t f -
        (Complex.exp ((t : ℂ) * (-Complex.I * (energy : ℂ)))) • f‖ ≤
      t * ‖A f - (energy : ℂ) • f‖ := by
  sorry

/-- Scalar momentum amplitudes on the compact continuum window. -/
noncomputable abbrev EffectiveMassWindowL2 (δ : ℝ) :=
  Lp ℂ 2 (volume.restrict (Icc (-δ) δ))

/-- Propagation of the projected Bloch quasimode under a supplied bounded symmetric
realization of the continuum quadratic envelope action. -/
theorem effectiveMass_continuum_time_error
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
    (f : EffectiveMassWindowL2 δ)
    (hf : ⇑f =ᵐ[volume.restrict (Icc (-δ) δ)] fun q => ⟪u q, ψ δ q⟫_ℂ)
    (hAction : ∀ (φ : ℝ → ℂ), Continuous φ → ∀ ξ : EffectiveMassWindowL2 δ,
      (⇑ξ =ᵐ[volume.restrict (Icc (-δ) δ)] φ) →
        ⇑(B ξ) =ᵐ[volume.restrict (Icc (-δ) δ)]
          continuumEnvelopeAction (-δ) δ (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0))
            (V δ) φ)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖effectiveMassSchrodingerFlow B t f -
        (Complex.exp ((t : ℂ) * (-Complex.I * (energy δ : ℂ)))) • f‖ ≤
      t * (Real.sqrt (2 * δ) * ((M * C / 6 + 4 * K * (L : ℝ) * C +
        4 * K ^ 2 * C / g) * δ ^ 3)) := by
  sorry

end Coelestis.SolidElectronic
