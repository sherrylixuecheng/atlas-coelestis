import CoelestisStatements.AMOPhysics.WeisskopfWignerFiniteBathAssembly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-!
# AM-07 · Finite-bath discretization of a continuum spectral measure

Let μ be a finite positive Borel measure on the real detuning axis,
with total mass B. A finite measurable partition assigns every detuning
to a representative. The corresponding finite Hamiltonian uses the
square root of each cell mass as its coupling. An almost-everywhere
detuning mesh error bounds the difference between the exact finite
kernel and the Fourier kernel of μ.

On the forward interval [0,T] with B T² < 1, the integrated Volterra
map is a contraction in the supremum norm. This constructs the
normalized continuum amplitude. The finite matrix-exponential
amplitude is the fixed point for its actual finite kernel. A residual
estimate gives uniform convergence as the mesh error tends to zero.
No global-time convergence or Markov approximation is asserted.
Catalogue id: AM-07.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- The continuum memory kernel of the finite positive detuning measure. -/
noncomputable def weisskopfWignerSpectralKernel (μ : Measure ℝ) (u : ℝ) : ℂ :=
  ∫ ω, Complex.exp (-(I * (ω : ℂ) * (u : ℂ))) ∂μ

/-- Each finite coupling is the nonnegative square root of its spectral cell mass. -/
noncomputable def weisskopfWignerSpectralCellCoupling {ι : Type*}
    (μ : Measure ℝ) (cell : ℝ → ι) (j : ι) : ℂ :=
  (Real.sqrt (μ.real (cell ⁻¹' {j})) : ℂ)

/-- Assigning spectral mass to finite detuning representatives gives
the kernel error bounded by total mass times detuning mesh times delay. -/
theorem weisskopfWigner_spectral_discrete_kernel_bound {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (cell : ℝ → ι) (Δ : ι → ℝ) (η u : ℝ)
    (hCell : Measurable cell) (hη : 0 ≤ η)
    (hMesh : ∀ᵐ ω ∂μ, |ω - Δ (cell ω)| ≤ η) :
    ‖weisskopfWignerFiniteBathKernel Δ (weisskopfWignerSpectralCellCoupling μ cell) u -
      weisskopfWignerSpectralKernel μ u‖ ≤ μ.real univ * η * |u| ∧
    ‖weisskopfWignerFiniteBathKernel Δ (weisskopfWignerSpectralCellCoupling μ cell) u‖ ≤ μ.real univ := by
  sorry

/-- On the stated short forward interval the normalized continuum
Volterra amplitude exists and is unique there, and actual finite
Hamiltonian amplitudes approach it with the explicit mesh bound. -/
theorem weisskopfWigner_spectral_continuum_discretization
    (μ : Measure ℝ) [IsFiniteMeasure μ] (T : ℝ) (hT : 0 ≤ T)
    (hShort : μ.real univ * T ^ 2 < 1) :
    ∃ c : ℝ → ℂ, Continuous c ∧ c 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt c
        (-(∫ s in (0 : ℝ)..t, weisskopfWignerSpectralKernel μ (t - s) * c s)) t) ∧
      (∀ c' : ℝ → ℂ, Continuous c' → c' 0 = 1 →
        (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt c'
          (-(∫ s in (0 : ℝ)..t, weisskopfWignerSpectralKernel μ (t - s) * c' s)) t) →
        EqOn c' c (Icc 0 T)) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
        (cell : ℝ → ι) (Δ : ι → ℝ) (η : ℝ),
        Measurable cell → 0 ≤ η → (∀ᵐ ω ∂μ, |ω - Δ (cell ω)| ≤ η) →
        ∀ t ∈ Icc (0 : ℝ) T,
          ‖weisskopfWignerFiniteBathState Δ (weisskopfWignerSpectralCellCoupling μ cell) t none - c t‖ ≤
            μ.real univ * η * T ^ 3 / (1 - μ.real univ * T ^ 2) ^ 2) := by
  sorry

end Coelestis.AMOPhysics
