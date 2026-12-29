import CoelestisStatements.CriticalPhenomena.FSSFourierInfrared
import CoelestisShared.CriticalPhenomena.FSSInfiniteVolume
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# CP-18 · Infrared control of weak spectral limits away from zero momentum

The finite periodic Gibbs spectrum for one spin coordinate has weights given by
the expected squared Fourier amplitudes divided by the square of the number of
sites. Nonnegative tests supported away from zero momentum remove its zero
mode. The finite infrared estimate then controls the spectral test sum by the
uniform momentum-grid average weighted by the inverse lattice dispersion.

Given weak convergence of the finite spectral test sums and convergence of the
weighted grid averages to the corresponding reference integral, the same
inequality holds for the limiting spectrum. This stage assumes both limits
and does not identify the weak spectrum with an infinite-volume two-point law.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology BoundedContinuousFunction

namespace Coelestis.CriticalPhenomena

/-- The periodic momentum angle of each coordinate of a finite Fourier mode. -/
noncomputable def fssIRGridMomentum {d L : ℕ} (p : Fin d → ZMod L) : Fin d → Real.Angle :=
  fun j => (fssFIAngle (p j) : Real.Angle)

/-- The oriented-bond lattice dispersion on the momentum torus. -/
noncomputable def fssIRDispersion {d : ℕ} (q : Fin d → Real.Angle) : ℝ :=
  4 * ∑ j, (1 - Real.Angle.cos (q j))

/-- The mass of one finite Gibbs Fourier mode for a fixed spin component. -/
noncomputable def fssIRModeMass {d L N : ℕ} [NeZero L] {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) (σ : S → Fin N → ℝ) (β : ℝ) (k : Fin N) (p : Fin d → ZMod L) : ℝ :=
  (∫ ω, ‖∑ x, Complex.exp (↑(fssFIAngle (fssFIPairing p x)) * Complex.I) *
      (σ (ω x) k : ℂ)‖ ^ 2 ∂(fssFIGibbsMeasure μ₀ σ (fssFITorusCoupling β))) /
    (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2

/-- Away from the zero mode, the finite Gibbs infrared bound passes to the weak spectrum. -/
theorem fss_infrared_spectral_limit_of_weak_convergence
    {d N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 < β) (k : Fin N) (φ : ℕ → ℕ)
    [MeasurableSpace Real.Angle] [BorelSpace Real.Angle]
    (μ ν : Measure (Fin d → Real.Angle)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hWeak : ∀ f : (Fin d → Real.Angle) →ᵇ ℝ,
      Tendsto (fun n => ∑ p : Fin d → ZMod (fssIVSide (φ n)),
        f (fssIRGridMomentum p) * fssIRModeMass μ₀ σ β k p)
        atTop (𝓝 (∫ q, f q ∂μ)))
    (f : (Fin d → Real.Angle) →ᵇ ℝ) (hNonneg : ∀ q, 0 ≤ f q)
    (hAway : 0 ∉ tsupport (fun q => f q))
    (hReference : Tendsto (fun n => ∑ p : Fin d → ZMod (fssIVSide (φ n)),
        (f (fssIRGridMomentum p) * (2 / β / fssIRDispersion (fssIRGridMomentum p))) /
          (Fintype.card (Fin d → ZMod (fssIVSide (φ n))) : ℝ))
      atTop (𝓝 (∫ q, f q * (2 / β / fssIRDispersion q) ∂ν))) :
    (∫ q, f q ∂μ) ≤ ∫ q, f q * (2 / β / fssIRDispersion q) ∂ν := by
  sorry

end Coelestis.CriticalPhenomena
