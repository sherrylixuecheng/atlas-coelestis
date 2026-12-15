import CoelestisStatements.Spectroscopy.EinsteinCoefficients
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# SP-09 · Strickler–Berg relation between absorption intensity and radiative lifetime (statement)

**Theory (Strickler and Berg, 1962).** For a single electronic transition `l ↔ u` of a solute
in a medium of refractive index `n`, the radiative rate `k_r = 1/τ_r` of the upper state follows
from the integrated absorption band and the fluorescence spectrum:

  `k_r = (8π c n² ln 10 · V / N_A) · (g_l / g_u) · ⟨ν̃_f⁻³⟩⁻¹ · ∫ ε(ν̃) d ln ν̃`,

where `ν̃` is the wavenumber, `ε` the molar decadic absorption coefficient, `V` the volume of one
litre in the length unit used (`V = 1000` in cgs), `⟨ν̃_f⁻³⟩⁻¹ = ∫ F / ∫ ν̃⁻³ F` the inverse
mean of `ν̃⁻³` over the fluorescence (photon-number) spectrum `F`, and `g_l`, `g_u` the
degeneracies. In cgs units (`c` in cm/s, `ν̃` in cm⁻¹, `ε` in L mol⁻¹ cm⁻¹, `k_r` in s⁻¹) the
prefactor `8π c ln 10 · 1000 / N_A` is `2.8809 × 10⁻⁹`, quoted as `2.880 × 10⁻⁹` by Strickler
and Berg with 1962 constants (`stricklerBergConstant_cgs_bounds` proves
`2.880e-9 < K < 2.881e-9` with the exact SI values of `c` and `N_A`).

**Setting.** All spectra are real functions of the wavenumber `ν̃`, and only positive
wavenumbers enter: every integral is over `ν̃ ∈ (0, ∞)` (`Set.Ioi 0`), Lebesgue measure.
`h`, `c`, `n`, `N_A`, `V`, `g_l`, `g_u` are positive reals in one consistent unit system
(for example cgs). Einstein `B` coefficients refer to the spectral energy density per unit
frequency (Hz) in the medium, as in SP-04; the photon frequency of wavenumber `ν̃` is `c ν̃`.

**Assumptions, all explicit hypotheses of `strickler_berg`.**
* *Single transition, Condon approximation, little geometry change* (the modelling
  assumptions of Strickler and Berg): the absorption and emission bands carry one common
  electronic factor (`|μ|²`), the frequency-independent electronic Einstein coefficients
  `B_lu` (absorption) and `B_ul` (emission), spread over the band by Franck–Condon densities
  `a` and `f` per unit wavenumber that are normalized, `∫ a = ∫ f = 1` (`ha`, `hf`). The
  transition is allowed, `B_lu > 0`.
* *Absorption coefficient–B relation* (`hσ`): the absorption cross-section per molecule at `ν̃`
  is `σ(ν̃) = (h n ν̃ / c) · B_lu a(ν̃)`; for one sharp line this is `∫ σ dν̃ = h n ν̃ B / c`.
* *Beer–Lambert, decadic molar units* (`hε`): `ln 10 · V · ε(ν̃) = N_A σ(ν̃)`.
* *Einstein relations of SP-04* in the medium, where light travels at `c / n`:
  `g_l B_lu = g_u B_ul` for the common electronic factor (`hDeg`), and for the emission into
  the band `[ν̃, ν̃ + dν̃]`, whose stimulated coefficient is `B_ul f(ν̃) dν̃`, the spontaneous
  rate density `A(ν̃) = (8π h (c ν̃)³ / (c/n)³) · B_ul f(ν̃)` (`hA`), the second relation of
  `einstein_relations` with `c ↦ c/n`.
* *Fluorescence spectrum* (`hF`): the measured fluorescence photon spectrum is proportional to
  the spontaneous rate density, `F = κ A` with `κ > 0`; its normalization is irrelevant.
* `k_r` is the total spontaneous rate `∫ A`.

`strickler_berg_of_detailedBalance` derives the two Einstein hypotheses `hDeg` and `hA` from
SP-04's own hypotheses (Boltzmann populations, Planck radiation in the medium, detailed balance at
every temperature) through `einstein_relations`.

No integrability or nonnegativity of the spectra is assumed: the identity holds as stated
(in Lean an integral of a non-integrable function is `0`, and then both sides vanish).

**Not covered.** Herzberg–Teller (vibronic) intensity borrowing and any frequency dependence of
the transition moment; strongly displaced states (large geometry change, where the absorption
and emission electronic factors differ); dispersion of `n` across the band and local-field
corrections; several overlapping electronic transitions; the derivation of the Condon
factorization itself and of the Franck–Condon densities.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Spectroscopy/StricklerBerg.lean` under the same names.
-/

namespace Coelestis.Spectroscopy

open MeasureTheory

/-- Inverse mean `⟨ν̃⁻³⟩⁻¹ = ∫ F / ∫ ν̃⁻³ F` of the inverse cubed wavenumber over a spectrum
`F`, both integrals over positive wavenumbers; independent of the normalization of `F`. -/
noncomputable def invCubeMeanInv (F : ℝ → ℝ) : ℝ :=
  (∫ ν in Set.Ioi (0 : ℝ), F ν) / ∫ ν in Set.Ioi (0 : ℝ), F ν / ν ^ 3

/-- The Strickler–Berg prefactor `8π c ln 10 · V / N_A` (to be multiplied by `n²`), with `c` the
speed of light, `N_A` Avogadro's number and `V` the volume of one litre in the length unit. -/
noncomputable def stricklerBergConstant (c NA V : ℝ) : ℝ :=
  8 * Real.pi * c * Real.log 10 * V / NA

/-- **Strickler–Berg relation.** Under the single-transition, Condon and Einstein hypotheses
listed in the module docstring, the radiative rate `k_r = ∫ A` equals
`(8π c ln 10 · V / N_A) n² (g_l/g_u) ⟨ν̃_f⁻³⟩⁻¹ ∫ ε(ν̃)/ν̃ dν̃`. -/
theorem strickler_berg {h c n NA V gl gu Blu Bul κ : ℝ} {a f σ ε A F : ℝ → ℝ}
    (hh : 0 < h) (hc : 0 < c) (hn : 0 < n) (hNA : 0 < NA) (hV : 0 < V)
    (hgl : 0 < gl) (hgu : 0 < gu) (hBlu : 0 < Blu) (hκ : 0 < κ)
    (ha : ∫ ν in Set.Ioi (0 : ℝ), a ν = 1) (hf : ∫ ν in Set.Ioi (0 : ℝ), f ν = 1)
    (hσ : ∀ ν, 0 < ν → σ ν = h * n * ν / c * (Blu * a ν))
    (hε : ∀ ν, 0 < ν → Real.log 10 * V * ε ν = NA * σ ν)
    (hDeg : gl * Blu = gu * Bul)
    (hA : ∀ ν, 0 < ν → A ν = 8 * Real.pi * h * (c * ν) ^ 3 / (c / n) ^ 3 * (Bul * f ν))
    (hF : ∀ ν, 0 < ν → F ν = κ * A ν) :
    ∫ ν in Set.Ioi (0 : ℝ), A ν =
      stricklerBergConstant c NA V * n ^ 2 * (gl / gu) * invCubeMeanInv F *
        ∫ ν in Set.Ioi (0 : ℝ), ε ν / ν := by
  sorry

/-- **The numerical constant.** With the exact SI values `c = 2.99792458 × 10¹⁰ cm/s` and
`N_A = 6.02214076 × 10²³ mol⁻¹`, and `V = 1000 cm³` per litre, the prefactor
`8π c ln 10 · 1000 / N_A` lies strictly between `2.880 × 10⁻⁹` and `2.881 × 10⁻⁹`
(its value is `2.88088… × 10⁻⁹`). -/
theorem stricklerBergConstant_cgs_bounds :
    2.880e-9 < stricklerBergConstant 2.99792458e10 6.02214076e23 1000 ∧
      stricklerBergConstant 2.99792458e10 6.02214076e23 1000 < 2.881e-9 := by
  sorry

/-- **Strickler–Berg relation in cgs units.** With `c = 2.99792458 × 10¹⁰ cm/s`,
`N_A = 6.02214076 × 10²³ mol⁻¹`, wavenumbers in cm⁻¹ and `ε` in L mol⁻¹ cm⁻¹, the radiative rate
in s⁻¹ is `K n² (g_l/g_u) ⟨ν̃_f⁻³⟩⁻¹ ∫ ε d ln ν̃` with `2.880 × 10⁻⁹ < K < 2.881 × 10⁻⁹`. -/
theorem strickler_berg_cgs {h n NA gl gu Blu Bul κ : ℝ} {a f σ ε A F : ℝ → ℝ}
    (hh : 0 < h) (hn : 0 < n) (hNA : NA = 6.02214076e23)
    (hgl : 0 < gl) (hgu : 0 < gu) (hBlu : 0 < Blu) (hκ : 0 < κ)
    (ha : ∫ ν in Set.Ioi (0 : ℝ), a ν = 1) (hf : ∫ ν in Set.Ioi (0 : ℝ), f ν = 1)
    (hσ : ∀ ν, 0 < ν → σ ν = h * n * ν / 2.99792458e10 * (Blu * a ν))
    (hε : ∀ ν, 0 < ν → Real.log 10 * 1000 * ε ν = NA * σ ν)
    (hDeg : gl * Blu = gu * Bul)
    (hA : ∀ ν, 0 < ν → A ν =
      8 * Real.pi * h * (2.99792458e10 * ν) ^ 3 / (2.99792458e10 / n) ^ 3 * (Bul * f ν))
    (hF : ∀ ν, 0 < ν → F ν = κ * A ν) :
    ∃ K : ℝ, 2.880e-9 < K ∧ K < 2.881e-9 ∧
      ∫ ν in Set.Ioi (0 : ℝ), A ν =
        K * n ^ 2 * (gl / gu) * invCubeMeanInv F * ∫ ν in Set.Ioi (0 : ℝ), ε ν / ν := by
  sorry

/-- **Strickler–Berg from Einstein's detailed balance (SP-04).** The same conclusion as
`strickler_berg`, with the two Einstein hypotheses replaced by SP-04's: (i) the electronic
two-level system `l ↔ u` (coefficients `A_e`, `B_lu`, `B_ul` at some frequency `ν_e > 0`) is in
detailed balance with Planck radiation in the medium (speed of light `c/n`) and Boltzmann
populations at every temperature, which gives `g_l B_lu = g_u B_ul`; (ii) for every emission
wavenumber `ν̃ > 0` the band `u → l` at frequency `c ν̃` (spontaneous density `A(ν̃)`,
stimulated density `B_ul f(ν̃)`, reverse absorption density `Brev(ν̃)`) is likewise in detailed
balance, which gives `A(ν̃) = (8π h (c ν̃)³/(c/n)³) B_ul f(ν̃)`. -/
theorem strickler_berg_of_detailedBalance {h c k n NA V gl gu Blu Bul κ νe Ae : ℝ}
    {a f σ ε A F Brev : ℝ → ℝ} (Nl Nu : ℝ → ℝ) (Ml Mu : ℝ → ℝ → ℝ)
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hn : 0 < n) (hNA : 0 < NA) (hV : 0 < V)
    (hgl : 0 < gl) (hgu : 0 < gu) (hBlu : 0 < Blu) (hκ : 0 < κ) (hνe : 0 < νe)
    (ha : ∫ ν in Set.Ioi (0 : ℝ), a ν = 1) (hf : ∫ ν in Set.Ioi (0 : ℝ), f ν = 1)
    (hσ : ∀ ν, 0 < ν → σ ν = h * n * ν / c * (Blu * a ν))
    (hε : ∀ ν, 0 < ν → Real.log 10 * V * ε ν = NA * σ ν)
    (hNl : ∀ T, 0 < T → 0 < Nl T)
    (hBoltz : ∀ T, 0 < T → Nu T = gu / gl * Real.exp (-(h * νe / (k * T))) * Nl T)
    (hBal : ∀ T, 0 < T →
      detailedBalance Ae Blu Bul (planckDensity h (c / n) k νe T) (Nl T) (Nu T))
    (hMl : ∀ ν, 0 < ν → ∀ T, 0 < T → 0 < Ml ν T)
    (hMBoltz : ∀ ν, 0 < ν → ∀ T, 0 < T →
      Mu ν T = gu / gl * Real.exp (-(h * (c * ν) / (k * T))) * Ml ν T)
    (hMBal : ∀ ν, 0 < ν → ∀ T, 0 < T →
      detailedBalance (A ν) (Brev ν) (Bul * f ν) (planckDensity h (c / n) k (c * ν) T)
        (Ml ν T) (Mu ν T))
    (hF : ∀ ν, 0 < ν → F ν = κ * A ν) :
    ∫ ν in Set.Ioi (0 : ℝ), A ν =
      stricklerBergConstant c NA V * n ^ 2 * (gl / gu) * invCubeMeanInv F *
        ∫ ν in Set.Ioi (0 : ℝ), ε ν / ν := by
  sorry

end Coelestis.Spectroscopy
