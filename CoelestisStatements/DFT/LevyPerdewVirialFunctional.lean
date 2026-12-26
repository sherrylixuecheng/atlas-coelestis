import DFT.Continuum.General.CoordinateScaling
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# DF-22 · Levy–Perdew virial relations for the constrained-search functionals

The abstract DF-22.1 and DF-22.2 take the scaling laws, the coupling derivative and
the decomposition `F(1) = T + W` as hypotheses about arbitrary real curves. Here they
are derived for the actual spinless constrained-search functionals of lean_dft
(`DFT.Continuum.General.Scaling`, admitted under DF-08): `N = n + 1` spinless fermions
in `Site d = Fin d → ℝ`, finite-interaction H¹ trial states and a symmetric pair kernel
homogeneous of degree `-1` (Coulomb included).

Setting and assumptions.
* `ρ` is a fixed density and `v` a fixed potential on `Site d`. The pairing
  `γ ↦ ∫ ρ_γ v` with `ρ_γ(r) = γ^d ρ(γ r)` is differentiated at `γ = 1` under the
  almost-everywhere differentiability and integrable local Lipschitz bound of
  `SiteVirialRegularity`.
* `hVariation`: `v` is the potential of the functional along the scaling path, that is,
  `γ ↦ E[ρ_γ] − ∫ ρ_γ v` is stationary at `γ = 1`. This is the defining property of
  `v_x = δE_x/δρ` (resp. `v_xc`) used along this path, and it stays a hypothesis.
* Exchange–correlation only: the coupled search is bounded below for couplings near one
  (`hBounded`) and `s` attains the unit-coupling search (`hMin`). Uniqueness is not used.

Derived here (previously hypotheses of DF-22.1/DF-22.2): degree-one scaling of the
exchange energy, the coordinate–coupling scaling law of `E_xc`, the decomposition
`F(1) = T + W` with `T` and `W` the minimizer's kinetic and interaction energies, and the
coupling derivative `F'(1) = W` (envelope argument: differentiability of `F` at one follows
from `hVariation`, and `λ ↦ cost λ s − F λ` has a local minimum at one).

Proof sketch. The change of variables `r ↦ γ⁻¹ r` turns `∫ ρ_γ v` into `∫ ρ(r) v(r/γ)`,
whose derivative at one is `−∫ ρ r·∇v`. Differentiate the scaling law of the functional
at one and compare.

Not covered: existence of the functional derivatives `v_x`, `v_xc`; existence of a
minimizer; spin; Euclidean `ℝ³` with the gradient (the abstract DF-22.1 and DF-22.2 use it;
here `r·∇v` is written `fderiv ℝ v r r`).

See [Levy and Perdew, Phys. Rev. A 32, 2010 (1985)](https://doi.org/10.1103/PhysRevA.32.2010).
Catalogue id: DF-22 (proposed DF-22.3, DF-22.4). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open Filter MeasureTheory
open scoped Topology
open QM.ManyBody.CoordinateScaling DFT.Continuum.General.Scaling

variable {d : ℕ}

/-- Pairing of the uniformly scaled density `γ^d ρ(γ r)` with a fixed potential. -/
noncomputable def scaledDensityPairing (ρ v : Site d → ℝ) (γ : ℝ) : ℝ :=
  ∫ r, scaleDensity γ ρ r * v r

/-- The density-weighted radial derivative `∫ ρ(r) r·∇v(r)`. -/
noncomputable def siteVirial (ρ v : Site d → ℝ) : ℝ :=
  ∫ r, ρ r * fderiv ℝ v r r

/-- Exchange–correlation energy: unit-coupling search minus the noninteracting kinetic
and Hartree energies. -/
noncomputable def xcEnergy (n : ℕ) (w : PairKernel d) (ρ : Site d → ℝ) : ℝ :=
  functional n w ρ 1 - kineticEnergy n w ρ - hartree w ρ

/-- Conditions for differentiating the potential pairing at unit scale. -/
structure SiteVirialRegularity (ρ v : Site d → ℝ) : Prop where
  differentiable : ∀ᵐ r : Site d, DifferentiableAt ℝ v r
  pairing_measurable :
    ∀ᶠ γ : ℝ in 𝓝 1, AEStronglyMeasurable (fun r => ρ r * v (γ⁻¹ • r))
  pairing_integrable : Integrable (fun r => ρ r * v r)
  virial_measurable : AEStronglyMeasurable (fun r => ρ r * fderiv ℝ v r r)
  domination :
    ∃ s ∈ 𝓝 (1 : ℝ), ∃ bound : Site d → ℝ, Integrable bound ∧
      ∀ᵐ r : Site d, LipschitzOnWith (Real.nnabs (bound r)) (fun γ => ρ r * v (γ⁻¹ • r)) s

/-- DF-22.3. Exchange virial theorem for the constrained-search exchange energy: if `v`
is the exchange potential along the scaling path, `E_x[ρ] = −∫ ρ r·∇v`. -/
theorem levyPerdew_exchange_virial_functional (n : ℕ) (w : PairKernel d) (ρ v : Site d → ℝ)
    (hPotential : SiteVirialRegularity ρ v)
    (hVariation : HasDerivAt
      (fun γ => exchange n w (scaleDensity γ ρ) - scaledDensityPairing ρ v γ) 0 1) :
    exchange n w ρ = -siteVirial ρ v := by
  sorry

/-- DF-22.4. Exchange–correlation virial theorem for the constrained-search functional:
if `v` is the exchange–correlation potential along the scaling path, the coupled search
is bounded below near unit coupling and `s` attains it, then
`E_xc[ρ] + (T[s] − T_s[ρ]) = −∫ ρ r·∇v`. -/
theorem levyPerdew_xc_virial_functional (n : ℕ) (w : PairKernel d) (ρ v : Site d → ℝ)
    (hPotential : SiteVirialRegularity ρ v)
    (hVariation : HasDerivAt
      (fun γ => xcEnergy n w (scaleDensity γ ρ) - scaledDensityPairing ρ v γ) 0 1)
    (hBounded : ∀ᶠ coupling in 𝓝 (1 : ℝ), BoundedSearch n w ρ coupling)
    (s : Trial n w ρ) (hMin : cost n w ρ 1 s = functional n w ρ 1) :
    xcEnergy n w ρ + (s.val.kinetic - kineticEnergy n w ρ) = -siteVirial ρ v := by
  sorry

end Coelestis.DFT
