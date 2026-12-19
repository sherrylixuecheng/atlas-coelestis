import CoelestisStatements.Elasticity.PeierlsLorentzianPeriodization
import CoelestisStatements.Elasticity.PeierlsNabarroArctan
import CoelestisStatements.Elasticity.PeierlsSamplingStress

/-!
# EA-10 · Sampling the sinusoidal Peierls–Nabarro misfit energy

The energy of the sinusoidal misfit law on the arctangent core is exactly
a multiple of the Lorentzian. Poisson summation and two geometric sums
give its lattice-sampled energy. The derivative of the sampled energy has
the established exponential bound for every offset and positive widths for
which the Fourier ratio is at most one half. The model keeps the continuum
core shape fixed as it translates through the lattice.
-/

set_option autoImplicit false
open scoped ComplexConjugate

namespace Coelestis.Elasticity

/-- Sinusoidal misfit potential evaluated at the continuum arctangent core. -/
noncomputable def pnCoreMisfit (b w U y : ℝ) : ℝ :=
  U * (1 - Real.cos (2 * Real.pi * pnDisregistry b w y / b))

/-- The fixed continuum core, evaluated at lattice points with offset x. -/
noncomputable def pnSampledMisfit (b w U x : ℝ) : ℝ :=
  ∑' n : ℤ, pnCoreMisfit b w U (x + n * b)

/-- At an arctangent core the sinusoidal misfit is Lorentzian. -/
theorem pn_core_misfit_lorentzian (b w U y : ℝ) (hb : 0 < b) (hw : 0 < w) :
    (pnCoreMisfit b w U y : ℂ) =
      (2 * Real.pi * (w / b) * U : ℝ) * pnLorentzianSlope (w / b) (y / b) := by
  sorry

/-- The sampled sinusoidal misfit is the closed Poisson kernel, with its
amplitude fixed by the original potential. -/
theorem pn_sampled_misfit_profile (b w U x : ℝ) (hb : 0 < b) (hw : 0 < w) :
    pnSampledMisfit b w U x =
      (2 * Real.pi * (w / b) * U * (1 - pnSamplingRatio b w ^ 2)) /
        pnSamplingDenom (pnSamplingRatio b w) (2 * Real.pi / b) x := by
  sorry

/-- The stress bound applies to the derivative of the actual sampled misfit law. -/
theorem pn_sampled_misfit_stress (b w U x : ℝ) (hb : 0 < b) (hw : 0 < w)
    (hq : pnSamplingRatio b w ≤ 1 / 2) :
    ∃ σ : ℝ, HasDerivAt (pnSampledMisfit b w U) σ x ∧
      |σ| ≤ 32 * |2 * Real.pi * (w / b) * U| * (2 * Real.pi / b) * pnSamplingRatio b w := by
  sorry

end Coelestis.Elasticity
