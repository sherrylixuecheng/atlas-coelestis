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

/-- Change of variables: `∫ ρ_γ v = ∫ ρ(r) v(r/γ)` for `γ > 0`. -/
private theorem scaledDensityPairing_eq (ρ v : Site d → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    scaledDensityPairing ρ v γ = ∫ r, ρ r * v (γ⁻¹ • r) := by
  have hComp := Measure.integral_comp_smul_of_nonneg (volume : Measure (Site d))
    (fun r => ρ r * v (γ⁻¹ • r)) γ (hR := hγ.le)
  simp only [smul_smul, inv_mul_cancel₀ hγ.ne', one_smul, Module.finrank_fin_fun,
    smul_eq_mul] at hComp
  unfold scaledDensityPairing scaleDensity
  simp_rw [mul_assoc]
  rw [integral_const_mul, hComp]
  field_simp

/-- The pairing derivative at unit scale is minus the virial. -/
private theorem scaledDensityPairing_hasDerivAt (ρ v : Site d → ℝ)
    (hPotential : SiteVirialRegularity ρ v) :
    HasDerivAt (scaledDensityPairing ρ v) (-siteVirial ρ v) 1 := by
  obtain ⟨s, hs, bound, hBoundInt, hLip⟩ := hPotential.domination
  have hInv : HasDerivAt (fun γ : ℝ => γ⁻¹) (-1) 1 := by
    simpa using hasDerivAt_inv (𝕜 := ℝ) (x := 1) one_ne_zero
  have hPoint : ∀ᵐ r : Site d, HasDerivAt (fun γ : ℝ => ρ r * v (γ⁻¹ • r))
      (-(ρ r * fderiv ℝ v r r)) 1 := by
    filter_upwards [hPotential.differentiable] with r hr
    have hRadial : HasDerivAt (fun γ : ℝ => γ⁻¹ • r) (-r) 1 := by
      simpa using hInv.smul_const r
    have hV : HasFDerivAt v (fderiv ℝ v r) ((1 : ℝ)⁻¹ • r) := by
      simpa using hr.hasFDerivAt
    simpa [mul_neg] using (hV.comp_hasDerivAt 1 hRadial).const_mul (ρ r)
  have hInt : Integrable (fun r : Site d => ρ r * v ((1 : ℝ)⁻¹ • r)) := by
    simpa using hPotential.pairing_integrable
  have hDeriv := (hasDerivAt_integral_of_dominated_loc_of_lip hs hPotential.pairing_measurable
    hInt hPotential.virial_measurable.neg hLip hBoundInt hPoint).2
  have hEq : (fun γ => ∫ r, ρ r * v (γ⁻¹ • r)) =ᶠ[𝓝 (1 : ℝ)] scaledDensityPairing ρ v := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with γ hγ
    exact (scaledDensityPairing_eq ρ v hγ).symm
  simp only [Pi.neg_apply] at hDeriv
  rw [integral_neg] at hDeriv
  exact hDeriv.congr_of_eventuallyEq hEq.symm

/-- DF-22.3. Exchange virial theorem for the constrained-search exchange energy: if `v`
is the exchange potential along the scaling path, `E_x[ρ] = −∫ ρ r·∇v`. -/
theorem levyPerdew_exchange_virial_functional (n : ℕ) (w : PairKernel d) (ρ v : Site d → ℝ)
    (hPotential : SiteVirialRegularity ρ v)
    (hVariation : HasDerivAt
      (fun γ => exchange n w (scaleDensity γ ρ) - scaledDensityPairing ρ v γ) 0 1) :
    exchange n w ρ = -siteVirial ρ v := by
  have hScale : (fun γ => exchange n w (scaleDensity γ ρ)) =ᶠ[𝓝 (1 : ℝ)]
      fun γ => γ * exchange n w ρ := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with γ hγ
    exact exchange_scale n w ρ hγ
  have hScaleDeriv : HasDerivAt (fun γ => exchange n w (scaleDensity γ ρ))
      (exchange n w ρ) 1 := by
    apply HasDerivAt.congr_of_eventuallyEq _ hScale
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (exchange n w ρ)
  have hResidual := hScaleDeriv.sub (scaledDensityPairing_hasDerivAt ρ v hPotential)
  exact sub_eq_zero.mp (hResidual.unique hVariation)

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
  set F : ℝ → ℝ := functional n w ρ with hFdef
  set Ts := kineticEnergy n w ρ
  set U := hartree w ρ
  set W := s.val.interaction w
  set E : ℝ → ℝ := fun γ => xcEnergy n w (scaleDensity γ ρ) with hEdef
  -- The coordinate–coupling scaling law of `E_xc`.
  have hScale : E =ᶠ[𝓝 (1 : ℝ)] fun γ => γ ^ 2 * (F γ⁻¹ - Ts) - γ * U := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with γ hγ
    simp only [hEdef, xcEnergy, functional_scale n w ρ hγ, kinetic_scale n w ρ hγ,
      hartree_scale w ρ hγ, one_div, hFdef, Ts, U]
    ring
  -- `hVariation` makes `E` differentiable at one.
  have hE : HasDerivAt E (-siteVirial ρ v) 1 := by
    have h := hVariation.add (scaledDensityPairing_hasDerivAt ρ v hPotential)
    rw [zero_add] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun γ => ?_)
    simp only [hEdef, Pi.add_apply]
    ring
  -- Hence `γ ↦ F γ⁻¹` and then `F` are differentiable at one.
  have hG : DifferentiableAt ℝ (fun γ : ℝ => F γ⁻¹) 1 := by
    have hEq : (fun γ : ℝ => F γ⁻¹) =ᶠ[𝓝 (1 : ℝ)]
        fun γ => (E γ + γ ^ 2 * Ts + γ * U) / γ ^ 2 := by
      filter_upwards [hScale, lt_mem_nhds (zero_lt_one' ℝ)] with γ hγ hpos
      rw [hγ]
      field_simp
      ring
    have hR : DifferentiableAt ℝ (fun γ : ℝ => (E γ + γ ^ 2 * Ts + γ * U) / γ ^ 2) 1 := by
      exact ((hE.differentiableAt.add ((differentiableAt_id.pow 2).mul_const Ts)).add
        (differentiableAt_id.mul_const U)).div (differentiableAt_id.pow 2) (by norm_num)
    exact hR.congr_of_eventuallyEq hEq
  have hFdiff : DifferentiableAt ℝ F 1 := by
    have hInvD : DifferentiableAt ℝ (fun γ : ℝ => γ⁻¹) 1 :=
      differentiableAt_inv (one_ne_zero)
    have hG' : DifferentiableAt ℝ (fun γ : ℝ => F γ⁻¹) ((1 : ℝ)⁻¹) := by simpa using hG
    have hComp := hG'.comp 1 hInvD
    simpa [Function.comp_def, inv_inv] using hComp
  -- Envelope argument: `λ ↦ cost λ s − F λ` has a local minimum at one.
  have hCost : HasDerivAt (fun coupling => cost n w ρ coupling s) W 1 := by
    simpa [cost] using ((hasDerivAt_id (1 : ℝ)).mul_const W).const_add s.val.kinetic
  have hLocal : IsLocalMin (fun coupling => cost n w ρ coupling s - F coupling) 1 := by
    filter_upwards [hBounded] with coupling hb
    have hle : F coupling ≤ cost n w ρ coupling s := ciInf_le hb s
    simp only [hMin, sub_self, hFdef]
    linarith
  have hZero := hLocal.hasDerivAt_eq_zero (hCost.sub hFdiff.hasDerivAt)
  have hCoupling : HasDerivAt F W 1 := by
    have : deriv F 1 = W := by linarith
    simpa [this] using hFdiff.hasDerivAt
  -- Differentiate the scaling law at one.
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
  have hDeriv := hScaleDeriv.unique hE
  have hEnergy : xcEnergy n w ρ = F 1 - Ts - U := rfl
  have hValue : F 1 = s.val.kinetic + W := by
    rw [← hMin]
    simp [cost, W]
  rw [hEnergy]
  linarith

end Coelestis.DFT
