import CoelestisStatements.DFT.LevyPerdewVirialFunctional

/-!
# DF-22 · The XC virial from two local density-variation minima

For a fixed density, compare the interacting total density energy with
the total energy of a scaled interacting minimizing trial state. The
trial-state upper bound touches at unit scale. An interacting local
minimum therefore gives stationarity of the differentiable trial total,
without imposing differentiability of the interacting search energy.
The noninteracting local minimum and the exact kinetic scaling law give
the KS virial by the same one-variable argument.

The two virials yield the XC virial in the external-potential minus
KS-potential form, with the Hartree energy explicit. The fixed-potential
pairings are differentiated using regularity of the potentials along the
dilation. Existence of the supplied trial minimizer and of the two local
density minima, and a separate Hartree-potential virial identity, remain
outside this statement.

Catalogue parent: DF-22. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open Filter MeasureTheory
open scoped Topology
open QM.ManyBody.CoordinateScaling DFT.Continuum.General.Scaling

variable {d : ℕ}

/-- Contact of the interacting trial upper bound and exact kinetic
scaling turn the two local minima into virial identities. -/
theorem levyPerdew_virials_of_trial_contact
    (F Fs Pext Ps : ℝ → ℝ) (T W Ts Vext Vs : ℝ)
    (hUpper : ∀ᶠ γ : ℝ in 𝓝 1, F γ ≤ γ ^ 2 * T + γ * W)
    (hContact : F 1 = T + W)
    (hScale : Fs =ᶠ[𝓝 (1 : ℝ)] fun γ => γ ^ 2 * Ts)
    (hExt : HasDerivAt Pext (-Vext) 1) (hVs : HasDerivAt Ps (-Vs) 1)
    (hInteracting : IsLocalMin (fun γ => F γ + Pext γ) 1)
    (hNoninteracting : IsLocalMin (fun γ => Fs γ + Ps γ) 1) :
    2 * T + W = Vext ∧ 2 * Ts = Vs := by
  sorry

/-- A common density locally minimizing the interacting and KS energies
along dilation gives the XC virial with the Hartree energy explicit. -/
theorem levyPerdew_xc_virial_of_local_density_minima
    (n : ℕ) (w : PairKernel d) (ρ vExt vKS : Site d → ℝ)
    (hExt : SiteVirialRegularity ρ vExt) (hKS : SiteVirialRegularity ρ vKS)
    (s : Trial n w ρ) (hContact : cost n w ρ 1 s = functional n w ρ 1)
    (hBounded : ∀ᶠ γ : ℝ in 𝓝 1, BoundedSearch n w (scaleDensity γ ρ) 1)
    (hInteracting : IsLocalMin
      (fun γ => functional n w (scaleDensity γ ρ) 1 + scaledDensityPairing ρ vExt γ) 1)
    (hNoninteracting : IsLocalMin
      (fun γ => kineticEnergy n w (scaleDensity γ ρ) + scaledDensityPairing ρ vKS γ) 1) :
    xcEnergy n w ρ + (s.val.kinetic - kineticEnergy n w ρ) =
      siteVirial ρ vExt - siteVirial ρ vKS - hartree w ρ := by
  sorry

end Coelestis.DFT
