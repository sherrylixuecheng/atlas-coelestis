import CoelestisStatements.Elasticity.PeierlsSampledMisfit

/-!
# EA-10 · Matched Peierls–Nabarro core and lattice stress

A sinusoidal misfit energy density of amplitude `K b² / (4πw)` has
traction amplitude `K b / (2w)`, which matches the principal-value
elastic traction on the arctangent core. Freezing that continuum core and
sampling the misfit at spacing `b` gives the lattice energy per unit
line length with quadrature weight `b`. Dividing its offset derivative by
the Burgers magnitude gives the holding stress. For `q = exp(-2πw/b) ≤ 1/2`,
the supremum of its magnitude lies between `π K q / 2` and `32π K q`.
The lower bound uses the stress at a quarter of the lattice period.

The elastic coefficient `K` multiplies `∫ (ρ(y) − ρ(x))/(x − y) dy` with no `1/(2π)`:
it absorbs the textbook factor, so `K = K_std/(2π)` (for an edge dislocation
`K = μ/(2π(1−ν))`, for a screw `K = μ/(2π)`). The width `w` is a free parameter, not
tied to the interplanar spacing. Read with `K_std`, the bounds are
`q K_std/4 ≤ σ_P ≤ 16 q K_std`.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Elasticity

/-- Amplitude of the sinusoidal potential of the matched continuum core. -/
noncomputable def pnMatchedAmplitude (b w K : ℝ) : ℝ :=
  K * b ^ 2 / (4 * Real.pi * w)

/-- The misfit potential before evaluation on a particular disregistry. -/
noncomputable def pnSinusoidalPotential (b U u : ℝ) : ℝ :=
  U * (1 - Real.cos (2 * Real.pi / b * u))

/-- Holding stress is the derivative of the weighted sampled energy divided
by the Burgers magnitude. -/
noncomputable def pnMatchedStress (b w K x : ℝ) : ℝ :=
  deriv (fun y => b * pnSampledMisfit b w (pnMatchedAmplitude b w K) y) x / b

/-- Maximum holding stress in the fixed-core sampling model. -/
noncomputable def pnPeierlsStress (b w K : ℝ) : ℝ :=
  sSup (Set.range fun x : ℝ => |pnMatchedStress b w K x|)

/-- The derivative of the same potential used for lattice sampling
balances the continuum elastic traction at the arctangent disregistry. -/
theorem pn_matched_continuum_balance (b w K x : ℝ) (hb : 0 < b) (hw : 0 < w) :
    Tendsto (fun R => K * pnCutoffTraction b w x R) atTop
      (𝓝 (-deriv (pnSinusoidalPotential b (pnMatchedAmplitude b w K))
        (pnDisregistry b w x))) := by
  sorry

/-- A nonzero stress of order `q` occurs already at quarter spacing,
and the stress at every offset is bounded by a multiple of `q`. -/
theorem pn_matched_stress_two_sided (b w K : ℝ) (hb : 0 < b) (hw : 0 < w)
    (hK : 0 < K) (hq : pnSamplingRatio b w ≤ 1 / 2) :
    Real.pi * K * pnSamplingRatio b w / 2 ≤ |pnMatchedStress b w K (b / 4)| ∧
      ∀ x : ℝ, |pnMatchedStress b w K x| ≤ 32 * Real.pi * K * pnSamplingRatio b w := by
  sorry

/-- The fixed-core Peierls stress has the exponential scale of the
first reciprocal-lattice harmonic. -/
theorem pn_peierls_stress_exponential (b w K : ℝ) (hb : 0 < b) (hw : 0 < w)
    (hK : 0 < K) (hq : pnSamplingRatio b w ≤ 1 / 2) :
    Real.pi * K * pnSamplingRatio b w / 2 ≤ pnPeierlsStress b w K ∧
      pnPeierlsStress b w K ≤ 32 * Real.pi * K * pnSamplingRatio b w := by
  sorry

end Coelestis.Elasticity
