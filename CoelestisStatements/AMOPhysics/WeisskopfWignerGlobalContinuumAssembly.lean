import CoelestisStatements.AMOPhysics.WeisskopfWignerSpectralDiscretizationAssembly
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-!
# AM-07 · Global continuum spectral amplitude and finite-bath convergence

A finite positive measure on detuning space defines the exact
continuum memory kernel. The normalized Volterra amplitude extends
to all nonnegative times and is unique there. If the spectral
mass is B, conjugate the integrated Volterra map by the weight
`exp(−λ t)` with `λ=1+B`. Its contraction constant is
`q=B/λ²<1` on every finite forward interval. The normalized
window solutions agree on their overlaps.

For a measurable spectral partition with mesh error η, the actual
finite star-Hamiltonian amplitude satisfies the corresponding
finite-kernel Volterra equation. The weighted fixed-point residual
gives a uniform error bound
`exp(λT) (B η T/λ²)/(1−q)²` on every finite forward horizon.
The derivative at zero is zero. No infinite-time decay or Markov
linewidth is asserted.
Catalogue id: AM-07.
-/

set_option autoImplicit false

open Complex MeasureTheory Filter Set
open scoped Topology NNReal

namespace Coelestis.AMOPhysics

/-- For every finite positive spectral measure, construct a normalized
continuum amplitude on the full nonnegative time axis. It is unique
there among continuous amplitudes satisfying the forward equation.
The actual finite Hamiltonian approximants converge uniformly on
each finite horizon at the stated mesh rate. -/
theorem weisskopfWigner_global_spectral_continuum_discretization
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    let B := μ.real univ
    let lam := 1 + B
    ∃ c : ℝ → ℂ, Continuous c ∧ c 0 = 1 ∧ deriv c 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt c
        (-(∫ s in (0 : ℝ)..t, weisskopfWignerSpectralKernel μ (t - s) * c s)) t) ∧
      (∀ c' : ℝ → ℂ, Continuous c' → c' 0 = 1 →
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt c'
          (-(∫ s in (0 : ℝ)..t, weisskopfWignerSpectralKernel μ (t - s) * c' s)) (Ici 0) t) →
        EqOn c' c (Ici 0)) ∧
      (∀ T : ℝ, 0 ≤ T →
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
        (cell : ℝ → ι) (Δ : ι → ℝ) (η : ℝ),
        Measurable cell → 0 ≤ η → (∀ᵐ ω ∂μ, |ω - Δ (cell ω)| ≤ η) →
        ∀ t ∈ Icc (0 : ℝ) T,
          ‖weisskopfWignerFiniteBathState Δ (weisskopfWignerSpectralCellCoupling μ cell) t none - c t‖ ≤
            Real.exp (lam * T) * (B * η * T / lam ^ 2) / (1 - B / lam ^ 2) ^ 2) := by
  sorry

end Coelestis.AMOPhysics
