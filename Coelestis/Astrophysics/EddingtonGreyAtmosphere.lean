import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# AC-44 · Grey atmosphere in the Eddington approximation: T⁴ = (3/4) T_eff⁴ (τ + 2/3)

A plane-parallel, grey (frequency-independent opacity) stellar atmosphere, described by the
optical depth `τ ≥ 0` measured inward from the surface `τ = 0`. The radiation field enters only
through its first three angular moments: the mean intensity `J(τ)`, the Eddington flux `H(τ)`
(physical flux `F = 4πH`) and the second moment `K(τ)`. `S(τ)` is the source function and
`T(τ)` the temperature.

Setting and assumptions, each an explicit hypothesis below:
* `hFluxEq`, `hKEq`: the zeroth and first moment equations of the grey transfer equation,
  `dH/dτ = J − S` and `dK/dτ = H`, as right derivatives on `[0, ∞)` (one-sided at the surface).
  They are taken as given; this file does not derive them from the transfer equation.
* `hRadEq`: radiative equilibrium `S = J` (no net absorption of energy at any depth).
* `hEddington`: the **Eddington approximation** `K = J/3` at every depth (exact for an isotropic
  radiation field).
* `hSurface`: Eddington's surface condition `J(0) = 2H(0)` (no incoming radiation, the outward
  intensity at the surface taken as isotropic over the outward hemisphere).
* `hLTE`: local thermodynamic equilibrium with grey source function `S = σT⁴/π`, written as
  `π S = σ T⁴` with Stefan–Boltzmann constant `σ > 0` (`hσ`).
* `hFlux`: definition of the effective temperature through the emergent flux,
  `F = 4πH(0) = σ T_eff⁴`.

Results:
* `grey_flux_constant`: radiative equilibrium makes the flux constant, `H(τ) = H(0)`.
* `eddington_meanIntensity`: `J(τ) = 3H(0)(τ + 2/3)`.
* `eddington_temperature`: `T(τ)⁴ = (3/4) T_eff⁴ (τ + 2/3)`.
* `eddington_surface_temperature`: `T(0)⁴ = T_eff⁴/2`.
* `eddington_effective_depth`: for nonnegative temperatures, `T(2/3) = T_eff`.

Version: the Eddington-approximation grey atmosphere (closure `K = J/3` imposed at every depth,
Eddington's surface condition). This is the textbook form of the result; the exact (Hopf)
solution of the grey problem replaces the constant `2/3` by the Hopf function `q(τ)`, which is a
separate statement and is not covered.

Proof sketch. With `S = J`, `H` has zero right derivative, hence is constant on every `[0, τ]`
(Mathlib `constant_of_has_deriv_right_zero`). Then `K − H(0) τ` is constant, so
`K(τ) = K(0) + H(0) τ`; with `J = 3K` and `J(0) = 2H(0)` this gives `J = 3H(0)(τ + 2/3)`, and LTE
plus the definition of `T_eff` turn it into the temperature law.

Not covered: the derivation of the moment equations from the radiative transfer equation, the
exact Hopf function and the error of the Eddington approximation, non-grey (frequency-dependent)
opacity, scattering atmospheres, convection, sphericity.

Sources (pending verification): Eddington, *The Internal Constitution of the Stars* (1926);
Mihalas, *Stellar Atmospheres*, ch. 3; Rybicki & Lightman, *Radiative Processes in
Astrophysics*, §1.8 (grey atmosphere in the Eddington approximation).

Catalogue id: not yet assigned. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Real Set

/-- A function with constant right derivative `c` on `[0, ∞)` is affine there. -/
private lemma affine_of_hasDerivWithinAt_Ici {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ s, 0 ≤ s → HasDerivWithinAt f c (Ici 0) s) {τ : ℝ} (hτ : 0 ≤ τ) :
    f τ = f 0 + c * τ := by
  have hg : ∀ s, 0 ≤ s → HasDerivWithinAt (fun y => f y - c * y) 0 (Ici 0) s := by
    intro s hs
    exact ((hf s hs).fun_sub ((hasDerivAt_id' (x := s)).const_mul c).hasDerivWithinAt).congr_deriv
      (by ring)
  have hcont : ContinuousOn (fun y => f y - c * y) (Icc 0 τ) := fun s hs =>
    ((hg s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  have key := constant_of_has_deriv_right_zero hcont
    (fun s hs => (hg s hs.1).mono (Ici_subset_Ici.mpr hs.1)) τ ⟨hτ, le_rfl⟩
  simp only [mul_zero, sub_zero] at key
  linarith

/-- **Constant flux.** In radiative equilibrium (`S = J`) the zeroth moment equation
`dH/dτ = J − S` makes the Eddington flux constant with depth: `H(τ) = H(0)`. -/
theorem grey_flux_constant (J S H : ℝ → ℝ)
    (hFluxEq : ∀ τ, 0 ≤ τ → HasDerivWithinAt H (J τ - S τ) (Ici 0) τ)
    (hRadEq : ∀ τ, 0 ≤ τ → S τ = J τ) {τ : ℝ} (hτ : 0 ≤ τ) :
    H τ = H 0 := by
  have h := affine_of_hasDerivWithinAt_Ici (f := H) (c := 0)
    (fun s hs => by simpa [hRadEq s hs] using hFluxEq s hs) hτ
  simpa using h

/-- **Mean intensity of the Eddington grey atmosphere.** Under the moment equations, radiative
equilibrium, the Eddington closure `K = J/3` and Eddington's surface condition `J(0) = 2H(0)`,
`J(τ) = 3H(0)(τ + 2/3)` for every `τ ≥ 0`. -/
theorem eddington_meanIntensity (J S H K : ℝ → ℝ)
    (hFluxEq : ∀ τ, 0 ≤ τ → HasDerivWithinAt H (J τ - S τ) (Ici 0) τ)
    (hKEq : ∀ τ, 0 ≤ τ → HasDerivWithinAt K (H τ) (Ici 0) τ)
    (hRadEq : ∀ τ, 0 ≤ τ → S τ = J τ)
    (hEddington : ∀ τ, 0 ≤ τ → K τ = J τ / 3)
    (hSurface : J 0 = 2 * H 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    J τ = 3 * H 0 * (τ + 2 / 3) := by
  have hK' : ∀ s, 0 ≤ s → HasDerivWithinAt K (H 0) (Ici 0) s := by
    intro s hs
    have h := hKEq s hs
    rwa [grey_flux_constant J S H hFluxEq hRadEq hs] at h
  have hKaff := affine_of_hasDerivWithinAt_Ici hK' hτ
  have h0 := hEddington 0 le_rfl
  have hτ' := hEddington τ hτ
  linear_combination (-3) * hτ' + 3 * hKaff + 3 * h0 + hSurface

/-- **Temperature law of the Eddington grey atmosphere.** Adding LTE (`π S = σ T⁴`) and the
definition of the effective temperature (`4π H(0) = σ T_eff⁴`):
`T(τ)⁴ = (3/4) T_eff⁴ (τ + 2/3)` for every `τ ≥ 0`. -/
theorem eddington_temperature (J S H K T : ℝ → ℝ) (σ Teff : ℝ)
    (hFluxEq : ∀ τ, 0 ≤ τ → HasDerivWithinAt H (J τ - S τ) (Ici 0) τ)
    (hKEq : ∀ τ, 0 ≤ τ → HasDerivWithinAt K (H τ) (Ici 0) τ)
    (hRadEq : ∀ τ, 0 ≤ τ → S τ = J τ)
    (hEddington : ∀ τ, 0 ≤ τ → K τ = J τ / 3)
    (hSurface : J 0 = 2 * H 0)
    (hσ : 0 < σ)
    (hLTE : ∀ τ, 0 ≤ τ → π * S τ = σ * T τ ^ 4)
    (hFlux : 4 * π * H 0 = σ * Teff ^ 4) {τ : ℝ} (hτ : 0 ≤ τ) :
    T τ ^ 4 = 3 / 4 * Teff ^ 4 * (τ + 2 / 3) := by
  have hJ := eddington_meanIntensity J S H K hFluxEq hKEq hRadEq hEddington hSurface hτ
  have hS := hRadEq τ hτ
  have hL := hLTE τ hτ
  have h : σ * T τ ^ 4 = σ * (3 / 4 * Teff ^ 4 * (τ + 2 / 3)) := by
    rw [← hL, hS, hJ]
    linear_combination (3 / 4 * (τ + 2 / 3)) * hFlux
  exact mul_left_cancel₀ hσ.ne' h

/-- **Surface temperature.** In the Eddington grey atmosphere `T(0)⁴ = T_eff⁴ / 2`. -/
theorem eddington_surface_temperature (J S H K T : ℝ → ℝ) (σ Teff : ℝ)
    (hFluxEq : ∀ τ, 0 ≤ τ → HasDerivWithinAt H (J τ - S τ) (Ici 0) τ)
    (hKEq : ∀ τ, 0 ≤ τ → HasDerivWithinAt K (H τ) (Ici 0) τ)
    (hRadEq : ∀ τ, 0 ≤ τ → S τ = J τ)
    (hEddington : ∀ τ, 0 ≤ τ → K τ = J τ / 3)
    (hSurface : J 0 = 2 * H 0)
    (hσ : 0 < σ)
    (hLTE : ∀ τ, 0 ≤ τ → π * S τ = σ * T τ ^ 4)
    (hFlux : 4 * π * H 0 = σ * Teff ^ 4) :
    T 0 ^ 4 = Teff ^ 4 / 2 := by
  rw [eddington_temperature J S H K T σ Teff hFluxEq hKEq hRadEq hEddington hSurface hσ hLTE
    hFlux le_rfl]
  ring

/-- **The photosphere sits at τ = 2/3.** For nonnegative temperatures, the local temperature
equals the effective temperature at optical depth `2/3`. -/
theorem eddington_effective_depth (J S H K T : ℝ → ℝ) (σ Teff : ℝ)
    (hFluxEq : ∀ τ, 0 ≤ τ → HasDerivWithinAt H (J τ - S τ) (Ici 0) τ)
    (hKEq : ∀ τ, 0 ≤ τ → HasDerivWithinAt K (H τ) (Ici 0) τ)
    (hRadEq : ∀ τ, 0 ≤ τ → S τ = J τ)
    (hEddington : ∀ τ, 0 ≤ τ → K τ = J τ / 3)
    (hSurface : J 0 = 2 * H 0)
    (hσ : 0 < σ)
    (hLTE : ∀ τ, 0 ≤ τ → π * S τ = σ * T τ ^ 4)
    (hFlux : 4 * π * H 0 = σ * Teff ^ 4)
    (hT : 0 ≤ T (2 / 3)) (hTeff : 0 ≤ Teff) :
    T (2 / 3) = Teff := by
  have h := eddington_temperature J S H K T σ Teff hFluxEq hKEq hRadEq hEddington hSurface hσ
    hLTE hFlux (τ := 2 / 3) (by norm_num)
  have h4 : T (2 / 3) ^ 4 = Teff ^ 4 := by
    rw [h]
    ring
  exact (pow_left_inj₀ hT hTeff (by norm_num)).mp h4

end Coelestis.Astrophysics
