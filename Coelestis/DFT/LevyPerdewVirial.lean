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

private theorem scaledPotentialPairing_hasDerivAt (n v : ℝ³ → ℝ)
    (hPotential : VirialPotentialRegularity n v) :
    HasDerivAt (scaledPotentialPairing n v) (-potentialVirial n v) 1 := by
  obtain ⟨s, hs, bound, hBoundInt, hLip⟩ := hPotential.domination
  have hInv : HasDerivAt (fun γ : ℝ => γ⁻¹) (-1) 1 := by
    simpa using hasDerivAt_inv (𝕜 := ℝ) (x := 1) one_ne_zero
  have hPoint : ∀ᵐ r : ℝ³, HasDerivAt (fun γ : ℝ => n r * v (γ⁻¹ • r))
      (-(n r * ⟪r, gradient v r⟫_ℝ)) 1 := by
    filter_upwards [hPotential.gradient_exists] with r hr
    have hRadial : HasDerivAt (fun γ : ℝ => γ⁻¹ • r) (-r) 1 := by
      simpa using hInv.smul_const r
    have hV := hr.hasGradientAt.hasFDerivAt
    have hV' : HasFDerivAt v (InnerProductSpace.toDual ℝ ℝ³ (gradient v r)) ((1 : ℝ)⁻¹ • r) := by
      simpa using hV
    simpa [real_inner_comm r, mul_neg] using (hV'.comp_hasDerivAt 1 hRadial).const_mul (n r)
  have hInt : Integrable (fun r : ℝ³ => n r * v ((1 : ℝ)⁻¹ • r)) := by
    simpa using hPotential.pairing_integrable
  have hDeriv := (hasDerivAt_integral_of_dominated_loc_of_lip hs hPotential.pairing_measurable
    hInt hPotential.virial_measurable.neg hLip hBoundInt hPoint).2
  change HasDerivAt (fun γ => ∫ r, n r * v (γ⁻¹ • r))
    (-∫ r, n r * ⟪r, gradient v r⟫_ℝ) 1
  rw [← integral_neg]
  exact hDeriv

/-- DF-22.1. Degree-one exchange scaling and the exchange potential's first
variation give the Levy–Perdew exchange virial identity. -/
theorem levyPerdew_exchange_virial (n v : ℝ³ → ℝ) (E : ℝ → ℝ)
    (hPotential : VirialPotentialRegularity n v)
    (hVariation : HasDerivAt (fun γ => E γ - scaledPotentialPairing n v γ) 0 1)
    (hScale : E =ᶠ[𝓝 (1 : ℝ)] fun γ => γ * E 1) :
    E 1 = -potentialVirial n v := by
  have hScaleDeriv : HasDerivAt E (E 1) 1 := by
    apply HasDerivAt.congr_of_eventuallyEq _ hScale
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (E 1)
  have hResidual := hScaleDeriv.sub (scaledPotentialPairing_hasDerivAt n v hPotential)
  exact sub_eq_zero.mp (hResidual.unique hVariation)

/-- DF-22.2. The exchange–correlation scaling derivative includes the
correlation kinetic energy `T - Ts`. -/
theorem levyPerdew_xc_virial (n v : ℝ³ → ℝ) (E F : ℝ → ℝ) (T W Ts U : ℝ)
    (hPotential : VirialPotentialRegularity n v)
    (hVariation : HasDerivAt (fun γ => E γ - scaledPotentialPairing n v γ) 0 1)
    (hScale : E =ᶠ[𝓝 (1 : ℝ)] fun γ => γ ^ 2 * (F γ⁻¹ - Ts) - γ * U)
    (hCoupling : HasDerivAt F W 1) (hValue : F 1 = T + W) :
    E 1 + (T - Ts) = -potentialVirial n v := by
  have hInv : HasDerivAt (fun γ : ℝ => γ⁻¹) (-1) 1 := by
    simpa using hasDerivAt_inv (𝕜 := ℝ) (x := 1) one_ne_zero
  have hFInv : HasDerivAt (fun γ : ℝ => F γ⁻¹) (-W) 1 := by
    have hF : HasDerivAt F W ((1 : ℝ)⁻¹) := by simpa using hCoupling
    simpa [Function.comp_def] using hF.comp 1 hInv
  have hSquare := (hasDerivAt_id (1 : ℝ)).pow 2
  have hScaleDeriv : HasDerivAt E (2 * (F 1 - Ts) - W - U) 1 := by
    apply HasDerivAt.congr_of_eventuallyEq _ hScale
    convert (hSquare.mul (hFInv.sub_const Ts)).sub
      ((hasDerivAt_id (1 : ℝ)).mul_const U) using 1
    · funext γ
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    · norm_num
      ring
  have hRes := hScaleDeriv.sub (scaledPotentialPairing_hasDerivAt n v hPotential)
  have hDeriv := hRes.unique hVariation
  have hEnergy : E 1 = F 1 - Ts - U := by simpa using hScale.eq_of_nhds
  linarith

end Coelestis.DFT
