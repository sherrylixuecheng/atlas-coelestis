import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# AC-29 · CMB temperature scaling: the Planck spectrum is preserved by free expansion

Theory. A photon gas that streams freely through an FLRW universe keeps a Planck
spectrum, and its temperature falls as `T ∝ 1/a`. Each photon's frequency redshifts
as `ν ∝ 1/a`. Photon number in a fixed comoving volume is conserved. So the photons
in the band `[ν₁, ν₂]` at scale factor `a₀` occupy the band `[r ν₁, r ν₂]`, with
`r = a₀ / a`, at scale factor `a`. Their number in a comoving volume is unchanged:
`a³ ∫_{r ν₁}^{r ν₂} N = a₀³ ∫_{ν₁}^{ν₂} N₀`, where `N` is the spectral photon number
density per unit frequency and per unit proper volume. When `N₀` is the Planck form
`N_T(ν) = (8π ν² / c³) / (exp(h ν / (k_B T)) - 1)`, the later spectrum is exactly the
Planck form at temperature `T a₀ / a`. The total number density then scales as `a⁻³`
and the total energy density `∫ h ν N(ν) dν` as `a⁻⁴`.

Setting and assumptions (explicit hypotheses):
* `h > 0`, `k_B > 0`, initial temperature `T₀ > 0`, scale factors `a₀ > 0` and `a > 0`
  (no differentiability or dynamics of the scale factor is used; only the two values);
* the later spectrum `N` is continuous on `ν > 0`;
* band conservation `hBand` for every band `0 < ν₁ ≤ ν₂`. This hypothesis carries both
  physical inputs: frequency redshift `ν ↦ (a₀/a) ν` and photon-number conservation.

Proof sketch. Substituting `x = r y` turns the left band integral into
`a³ r ∫_{ν₁}^{ν₂} N(r y) dy`. Differentiating both sides in `ν₂` (fundamental theorem
of calculus, using continuity) gives the pointwise law `N(r ν) = r² N₀(ν)`, since
`a₀³ = r³ a³`. For the Planck form, `r² N_T(ν / r) = N_{T r}(ν)` because
`h (ν/r) / (k_B T) = h ν / (k_B T r)`. The `a⁻³` and `a⁻⁴` laws follow by the change of
variables `ν = r x` on `(0, ∞)`.

Not covered: the geodesic derivation of `ν ∝ 1/a` (see AC-07 and AC-30) and the
derivation of number conservation from the Boltzmann (Liouville) equation; both are
packaged in `hBand`. The Stefan–Boltzmann value of the integrals (their finiteness and
the `π⁴/15` constant) is not used: the scaling identities hold for the Lebesgue integrals
as defined, whatever their value. Physlib's `BlackBody.spectralRadiance` (AM-16) is not
imported; the energy density here is `4π/c` times that radiance, stated with `h`, `c`,
`k_B` as real parameters. Interactions, decoupling and spectral distortions are outside
scope.

Catalogue id: AC-29 (proposed).
-/

namespace Coelestis.Astrophysics

open MeasureTheory Filter Topology

/-- Bose–Einstein (Planck) occupation number `1 / (exp(h ν / (k_B T)) - 1)` of a photon
mode of frequency `ν` at temperature `T`. -/
noncomputable def planckOccupation (h kB ν T : ℝ) : ℝ :=
  1 / (Real.exp (h * ν / (kB * T)) - 1)

/-- Planck spectral photon number density per unit frequency:
`(8π ν² / c³) · planckOccupation`. -/
noncomputable def planckNumberDensity (h c kB T ν : ℝ) : ℝ :=
  8 * Real.pi * ν ^ 2 / c ^ 3 * planckOccupation h kB ν T

/-- Total photon number density `∫_{ν>0} N(ν) dν` of a spectrum `N`. -/
noncomputable def radiationNumberDensity (N : ℝ → ℝ) : ℝ :=
  ∫ ν in Set.Ioi (0 : ℝ), N ν

/-- Total radiation energy density `∫_{ν>0} h ν N(ν) dν` of a spectrum `N`. -/
noncomputable def radiationEnergyDensity (h : ℝ) (N : ℝ → ℝ) : ℝ :=
  ∫ ν in Set.Ioi (0 : ℝ), h * ν * N ν

/-- Redshifting a mode frequency by `1/r` at temperature `T` gives the same occupation
as the unshifted frequency at temperature `T r`. -/
theorem planckOccupation_redshift (h kB T r ν : ℝ) :
    planckOccupation h kB (ν / r) T = planckOccupation h kB ν (T * r) := by
  unfold planckOccupation
  have harg : h * (ν / r) / (kB * T) = h * ν / (kB * (T * r)) := by
    rw [mul_div_assoc', div_div]
    congr 1
    ring
  rw [harg]

/-- The redshifted Planck spectrum, rescaled by the band compression `r²`, is the Planck
spectrum at temperature `T r`. -/
theorem planckNumberDensity_redshift {h c kB T r : ℝ} (hr : r ≠ 0) (ν : ℝ) :
    r ^ 2 * planckNumberDensity h c kB T (ν / r) = planckNumberDensity h c kB (T * r) ν := by
  unfold planckNumberDensity
  rw [planckOccupation_redshift]
  have hrν : r * (ν / r) = ν := mul_div_cancel₀ ν hr
  calc r ^ 2 * (8 * Real.pi * (ν / r) ^ 2 / c ^ 3 * planckOccupation h kB ν (T * r))
      = 8 * Real.pi * (r * (ν / r)) ^ 2 / c ^ 3 * planckOccupation h kB ν (T * r) := by ring
    _ = 8 * Real.pi * ν ^ 2 / c ^ 3 * planckOccupation h kB ν (T * r) := by rw [hrν]

/-- The Planck spectral number density is continuous at positive frequencies. -/
theorem planckNumberDensity_continuousOn {h c kB T : ℝ} (hh : 0 < h) (hkB : 0 < kB)
    (hT : 0 < T) : ContinuousOn (planckNumberDensity h c kB T) (Set.Ioi 0) := by
  intro ν hν
  have hνpos : (0 : ℝ) < ν := hν
  have hden : Real.exp (h * ν / (kB * T)) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos hh hνpos) (mul_pos hkB hT)))).ne'
  have hexp : ContinuousAt (fun x : ℝ => Real.exp (h * x / (kB * T)) - 1) ν :=
    (by fun_prop : Continuous (fun x : ℝ => Real.exp (h * x / (kB * T)) - 1)).continuousAt
  have hnum : ContinuousAt (fun x : ℝ => 8 * Real.pi * x ^ 2 / c ^ 3) ν :=
    (by fun_prop : Continuous (fun x : ℝ => 8 * Real.pi * x ^ 2 / c ^ 3)).continuousAt
  have hcont : ContinuousAt (fun x : ℝ => 8 * Real.pi * x ^ 2 / c ^ 3 *
      (1 / (Real.exp (h * x / (kB * T)) - 1))) ν :=
    hnum.mul (continuousAt_const.div hexp hden)
  exact hcont.continuousWithinAt

/-- Free streaming with photon-number conservation. If every band `[ν₁, ν₂]` with
`0 < ν₁ ≤ ν₂` at scale factor `a₀` is carried to `[(a₀/a) ν₁, (a₀/a) ν₂]` at scale
factor `a` with the same photon number per comoving volume, and both spectra are
continuous at positive frequencies, then `N((a₀/a) ν) = (a₀/a)² N₀(ν)`. -/
theorem streamed_spectrum_of_band_conservation {a₀ a : ℝ} (N₀ N : ℝ → ℝ)
    (ha₀ : 0 < a₀) (ha : 0 < a)
    (hN₀cont : ContinuousOn N₀ (Set.Ioi 0)) (hNcont : ContinuousOn N (Set.Ioi 0))
    (hBand : ∀ ν₁ ν₂ : ℝ, 0 < ν₁ → ν₁ ≤ ν₂ →
      a ^ 3 * (∫ x in (a₀ / a) * ν₁..(a₀ / a) * ν₂, N x) = a₀ ^ 3 * ∫ x in ν₁..ν₂, N₀ x)
    {ν : ℝ} (hν : 0 < ν) :
    N ((a₀ / a) * ν) = (a₀ / a) ^ 2 * N₀ ν := by
  have hr : 0 < a₀ / a := div_pos ha₀ ha
  have ha₀r : a₀ = (a₀ / a) * a := (div_mul_cancel₀ a₀ ha.ne').symm
  set r := a₀ / a
  -- Change of variables `x = r y` in the later band integral.
  have hcomp : ∀ ν₁ ν₂ : ℝ,
      (∫ x in r * ν₁..r * ν₂, N x) = r * ∫ y in ν₁..ν₂, N (r * y) := by
    intro ν₁ ν₂
    rw [intervalIntegral.integral_comp_mul_left N hr.ne', smul_eq_mul,
      mul_inv_cancel_left₀ hr.ne']
  have hcontR : ContinuousOn (fun y => N (r * y)) (Set.Ioi 0) :=
    hNcont.comp (continuousOn_const.mul continuousOn_id)
      (fun y hy => Set.mem_Ioi.mpr (mul_pos hr hy))
  -- Fundamental theorem of calculus from the fixed lower edge `ν / 2`.
  have hFTC : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ioi 0) →
      HasDerivAt (fun u => ∫ x in ν / 2..u, f x) (f ν) ν := by
    intro f hf
    have hsub : Set.uIcc (ν / 2) ν ⊆ Set.Ioi 0 := by
      intro x hx
      rw [Set.uIcc_of_le (show ν / 2 ≤ ν by linarith)] at hx
      exact Set.mem_Ioi.mpr (lt_of_lt_of_le (by linarith) hx.1)
    exact intervalIntegral.integral_hasDerivAt_right ((hf.mono hsub).intervalIntegrable)
      (hf.stronglyMeasurableAtFilter isOpen_Ioi ν hν)
      (hf.continuousAt (Ioi_mem_nhds hν))
  have hL := (hFTC (fun y => N (r * y)) hcontR).const_mul (a ^ 3 * r)
  have hR := (hFTC N₀ hN₀cont).const_mul (a₀ ^ 3)
  have hEq : (fun u => a ^ 3 * r * ∫ y in ν / 2..u, N (r * y)) =ᶠ[𝓝 ν]
      (fun u => a₀ ^ 3 * ∫ x in ν / 2..u, N₀ x) := by
    filter_upwards [Ioi_mem_nhds (show ν / 2 < ν by linarith)] with u hu
    have hband := hBand (ν / 2) u (by linarith) (le_of_lt hu)
    rw [hcomp] at hband
    linear_combination hband
  have huniq := hL.unique (hR.congr_of_eventuallyEq hEq)
  have hne : a ^ 3 * r ≠ 0 := mul_ne_zero (pow_ne_zero 3 ha.ne') hr.ne'
  apply mul_left_cancel₀ hne
  linear_combination huniq + N₀ ν * (a₀ ^ 2 + a₀ * (r * a) + (r * a) ^ 2) * ha₀r

/-- **CMB temperature scaling.** If a Planck spectrum at temperature `T₀` and scale factor
`a₀` streams freely (frequency redshift `ν ∝ 1/a` and conserved photon number per comoving
volume, packaged as band conservation), the spectrum at scale factor `a` is the Planck
spectrum at temperature `T₀ a₀ / a` at every positive frequency. -/
theorem cmb_planck_spectrum_of_free_streaming {h c kB T₀ a₀ a : ℝ} (N : ℝ → ℝ)
    (hh : 0 < h) (hkB : 0 < kB) (hT₀ : 0 < T₀) (ha₀ : 0 < a₀) (ha : 0 < a)
    (hNcont : ContinuousOn N (Set.Ioi 0))
    (hBand : ∀ ν₁ ν₂ : ℝ, 0 < ν₁ → ν₁ ≤ ν₂ →
      a ^ 3 * (∫ x in (a₀ / a) * ν₁..(a₀ / a) * ν₂, N x) =
        a₀ ^ 3 * ∫ x in ν₁..ν₂, planckNumberDensity h c kB T₀ x) :
    ∀ ν : ℝ, 0 < ν → N ν = planckNumberDensity h c kB (T₀ * (a₀ / a)) ν := by
  intro ν hν
  have hr : 0 < a₀ / a := div_pos ha₀ ha
  have hpt := streamed_spectrum_of_band_conservation (planckNumberDensity h c kB T₀) N
    ha₀ ha (planckNumberDensity_continuousOn hh hkB hT₀) hNcont hBand (div_pos hν hr)
  have hrν : a₀ / a * (ν / (a₀ / a)) = ν := mul_div_cancel₀ ν hr.ne'
  rw [hrν, planckNumberDensity_redshift hr.ne'] at hpt
  exact hpt

/-- The CMB temperature times the scale factor is constant: `(T₀ a₀ / a) · a = T₀ a₀`. -/
theorem cmb_temperature_mul_scaleFactor {T₀ a₀ a : ℝ} (ha : a ≠ 0) :
    T₀ * (a₀ / a) * a = T₀ * a₀ := by
  rw [mul_assoc, div_mul_cancel₀ a₀ ha]

/-- The total photon number density of a Planck spectrum scales as `T³`. -/
theorem planck_numberDensity_scaling {h c kB T r : ℝ} (hr : 0 < r) :
    radiationNumberDensity (planckNumberDensity h c kB (T * r)) =
      r ^ 3 * radiationNumberDensity (planckNumberDensity h c kB T) := by
  have hpt : ∀ ν : ℝ, planckNumberDensity h c kB (T * r) ν =
      r ^ 2 * planckNumberDensity h c kB T (r⁻¹ * ν) := by
    intro ν
    rw [← div_eq_inv_mul, planckNumberDensity_redshift hr.ne']
  have hsub := integral_comp_mul_left_Ioi
    (fun x => planckNumberDensity h c kB T x) 0 (inv_pos.mpr hr)
  simp only [mul_zero, inv_inv, smul_eq_mul] at hsub
  unfold radiationNumberDensity
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, hsub]
  ring

/-- The total energy density of a Planck spectrum scales as `T⁴`. -/
theorem planck_energyDensity_scaling {h c kB T r : ℝ} (hr : 0 < r) :
    radiationEnergyDensity h (planckNumberDensity h c kB (T * r)) =
      r ^ 4 * radiationEnergyDensity h (planckNumberDensity h c kB T) := by
  have hpt : ∀ ν : ℝ, h * ν * planckNumberDensity h c kB (T * r) ν =
      r ^ 3 * (h * (r⁻¹ * ν) * planckNumberDensity h c kB T (r⁻¹ * ν)) := by
    intro ν
    rw [← div_eq_inv_mul, ← planckNumberDensity_redshift hr.ne' ν]
    have hrν : r * (ν / r) = ν := mul_div_cancel₀ ν hr.ne'
    calc h * ν * (r ^ 2 * planckNumberDensity h c kB T (ν / r))
        = h * (r * (ν / r)) * (r ^ 2 * planckNumberDensity h c kB T (ν / r)) := by
          rw [hrν]
      _ = r ^ 3 * (h * (ν / r) * planckNumberDensity h c kB T (ν / r)) := by ring
  have hsub := integral_comp_mul_left_Ioi
    (fun x => h * x * planckNumberDensity h c kB T x) 0 (inv_pos.mpr hr)
  simp only [mul_zero, inv_inv, smul_eq_mul] at hsub
  unfold radiationEnergyDensity
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, hsub]
  ring

/-- Under free streaming the photon number density of the CMB scales as `a⁻³`:
`n(a) = (a₀/a)³ n(a₀)`. -/
theorem cmb_numberDensity_scaling {h c kB T₀ a₀ a : ℝ} (N : ℝ → ℝ)
    (hh : 0 < h) (hkB : 0 < kB) (hT₀ : 0 < T₀) (ha₀ : 0 < a₀) (ha : 0 < a)
    (hNcont : ContinuousOn N (Set.Ioi 0))
    (hBand : ∀ ν₁ ν₂ : ℝ, 0 < ν₁ → ν₁ ≤ ν₂ →
      a ^ 3 * (∫ x in (a₀ / a) * ν₁..(a₀ / a) * ν₂, N x) =
        a₀ ^ 3 * ∫ x in ν₁..ν₂, planckNumberDensity h c kB T₀ x) :
    radiationNumberDensity N =
      (a₀ / a) ^ 3 * radiationNumberDensity (planckNumberDensity h c kB T₀) := by
  have hpl := cmb_planck_spectrum_of_free_streaming N hh hkB hT₀ ha₀ ha hNcont hBand
  have hcongr : radiationNumberDensity N =
      radiationNumberDensity (planckNumberDensity h c kB (T₀ * (a₀ / a))) :=
    setIntegral_congr_fun measurableSet_Ioi
      (by intro ν hν; simp only [hpl ν (Set.mem_Ioi.mp hν)])
  rw [hcongr]
  exact planck_numberDensity_scaling (h := h) (c := c) (kB := kB) (T := T₀) (div_pos ha₀ ha)

/-- Under free streaming the radiation energy density of the CMB scales as `a⁻⁴`:
`ρ(a) = (a₀/a)⁴ ρ(a₀)`. -/
theorem cmb_energyDensity_scaling {h c kB T₀ a₀ a : ℝ} (N : ℝ → ℝ)
    (hh : 0 < h) (hkB : 0 < kB) (hT₀ : 0 < T₀) (ha₀ : 0 < a₀) (ha : 0 < a)
    (hNcont : ContinuousOn N (Set.Ioi 0))
    (hBand : ∀ ν₁ ν₂ : ℝ, 0 < ν₁ → ν₁ ≤ ν₂ →
      a ^ 3 * (∫ x in (a₀ / a) * ν₁..(a₀ / a) * ν₂, N x) =
        a₀ ^ 3 * ∫ x in ν₁..ν₂, planckNumberDensity h c kB T₀ x) :
    radiationEnergyDensity h N =
      (a₀ / a) ^ 4 * radiationEnergyDensity h (planckNumberDensity h c kB T₀) := by
  have hpl := cmb_planck_spectrum_of_free_streaming N hh hkB hT₀ ha₀ ha hNcont hBand
  have hcongr : radiationEnergyDensity h N =
      radiationEnergyDensity h (planckNumberDensity h c kB (T₀ * (a₀ / a))) :=
    setIntegral_congr_fun measurableSet_Ioi
      (by intro ν hν; simp only [hpl ν (Set.mem_Ioi.mp hν)])
  rw [hcongr]
  exact planck_energyDensity_scaling (c := c) (kB := kB) (T := T₀) (div_pos ha₀ ha)

end Coelestis.Astrophysics
