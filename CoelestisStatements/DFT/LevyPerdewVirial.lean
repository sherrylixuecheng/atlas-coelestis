import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# DF-22 · Levy–Perdew virial relations

Fix a density `n` on real Euclidean three-space. The scalar energy curve `E γ`
represents the functional evaluated at the scaled density `γ³ n(γ r)` for `γ`
near one. In the first variation, coordinates are changed to express the
potential pairing as `∫ n(r) v(r/γ) dr`. We assume its difference from the
energy curve has derivative zero at one, as holds for a functional derivative
with a valid chain rule along this path. The regularity hypotheses below allow
differentiation under this integral.

For exchange, the energy curve is locally homogeneous of degree one. For
exchange–correlation, `F λ` represents the universal constrained-search
energy at fixed density and coupling `λ`. We assume the DF-08 scaling law,
`F(1) = T + W`, and the coupling derivative `F'(1) = W`, where `T` and
`W` are the interacting kinetic and repulsion energies. The noninteracting
kinetic and Hartree energies are `Ts` and `U`. Differentiating the energy
curve by both routes gives the virial identities. The existence of the
functional derivative and justification of the coupling derivative for
specific densities are outside these hypotheses.

See [Levy and Perdew, Phys. Rev. A 32, 2010 (1985)](https://doi.org/10.1103/PhysRevA.32.2010).
-/

namespace Coelestis.DFT

open Filter MeasureTheory
open scoped Topology InnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Pair the fixed density with the potential evaluated at dilated coordinates. -/
noncomputable def scaledPotentialPairing (n v : ℝ³ → ℝ) (γ : ℝ) : ℝ :=
  ∫ r, n r * v (γ⁻¹ • r)

/-- The density-weighted radial derivative of the potential. -/
noncomputable def potentialVirial (n v : ℝ³ → ℝ) : ℝ :=
  ∫ r, n r * ⟪r, gradient v r⟫_ℝ

/-- Conditions for differentiating the potential pairing at unit scale. -/
structure VirialPotentialRegularity (n v : ℝ³ → ℝ) : Prop where
  gradient_exists : ∀ᵐ r : ℝ³, DifferentiableAt ℝ v r
  pairing_measurable :
    ∀ᶠ γ : ℝ in 𝓝 1, AEStronglyMeasurable (fun r => n r * v (γ⁻¹ • r))
  pairing_integrable : Integrable (fun r => n r * v r)
  virial_measurable : AEStronglyMeasurable (fun r => n r * ⟪r, gradient v r⟫_ℝ)
  domination :
    ∃ s ∈ 𝓝 (1 : ℝ), ∃ bound : ℝ³ → ℝ, Integrable bound ∧
      ∀ᵐ r : ℝ³, LipschitzOnWith (Real.nnabs (bound r)) (fun γ => n r * v (γ⁻¹ • r)) s

/-- DF-22.1. Degree-one exchange scaling and the exchange potential's first
variation give the Levy–Perdew exchange virial identity. -/
theorem levyPerdew_exchange_virial (n v : ℝ³ → ℝ) (E : ℝ → ℝ)
    (hPotential : VirialPotentialRegularity n v)
    (hVariation : HasDerivAt (fun γ => E γ - scaledPotentialPairing n v γ) 0 1)
    (hScale : E =ᶠ[𝓝 (1 : ℝ)] fun γ => γ * E 1) :
    E 1 = -potentialVirial n v := by
  sorry

/-- DF-22.2. The exchange–correlation scaling derivative includes the
correlation kinetic energy `T - Ts`. -/
theorem levyPerdew_xc_virial (n v : ℝ³ → ℝ) (E F : ℝ → ℝ) (T W Ts U : ℝ)
    (hPotential : VirialPotentialRegularity n v)
    (hVariation : HasDerivAt (fun γ => E γ - scaledPotentialPairing n v γ) 0 1)
    (hScale : E =ᶠ[𝓝 (1 : ℝ)] fun γ => γ ^ 2 * (F γ⁻¹ - Ts) - γ * U)
    (hCoupling : HasDerivAt F W 1) (hValue : F 1 = T + W) :
    E 1 + (T - Ts) = -potentialVirial n v := by
  sorry

end Coelestis.DFT
