import Coelestis.Intermolecular.OnsagerReactionField

/-!
# Lippert–Mataga solvatochromic Stokes shift (SP-11)

Lippert (1957) and Mataga, Kaifu and Koizumi (1956) explained why the fluorescence of a polar
molecule moves to the red, relative to its absorption, as the solvent becomes more polar. The
solute is a point dipole at the centre of a spherical Onsager cavity of radius `a` in a continuum
solvent of relative permittivity `ε` and refractive index `n` (IM-09). The solvent polarization
has two parts:

* a **fast** (electronic) part, which follows the solute dipole instantly; its reaction field is
  the Onsager field of a medium of permittivity `n²`,
  `R_fast(μ) = 2(n² − 1) μ / ((2n² + 1) 4π ε₀ a³)`;
* a **slow** (orientational) part, the rest of the static Onsager field,
  `R_slow(μ) = R_ε(μ) − R_{n²}(μ) = 2 Δf μ / (4π ε₀ a³)`, with the orientation polarizability

  `Δf = (ε − 1)/(2ε + 1) − (n² − 1)/(2n² + 1)`.

Modelling assumptions (each enters as an explicit hypothesis, not hidden in a definition):

1. *Nonequilibrium solvation energy.* With solute dipole `μ`, electronic polarization in
   equilibrium with `μ`, and orientational polarization frozen at the value created by a dipole
   `μ'`, the solvation free energy is
   `G(μ; μ') = −½ R_fast(μ) μ − R_slow(μ') μ + ½ R_slow(μ') μ'`
   (`noneqSolvationEnergy`): the IM-09 energy `−½ R μ` of the fast part, the interaction of `μ`
   with the frozen slow field, and the work stored in that field. For `μ' = μ` it reduces to the
   IM-09 equilibrium energy `−½ R_ε(μ) μ` (`noneqSolvationEnergy_self`).
2. *Absorption (Franck–Condon).* The ground state `μ_g` is fully relaxed; at absorption the
   orientational field stays that of `μ_g` while the electronic part follows `μ_e`:
   `E_abs = E⁰_abs + G(μ_e; μ_g) − G(μ_g; μ_g)`.
3. *Emission after full relaxation.* Before emission the solvent has relaxed to `μ_e`; at
   emission the orientational field stays that of `μ_e`:
   `E_em = E⁰_em + G(μ_e; μ_e) − G(μ_g; μ_e)`.

Here `E⁰_abs`, `E⁰_em` are the gas-phase vertical transition energies; their difference is the
"constant" of the Lippert–Mataga equation (the intramolecular, vibrational Stokes shift).

Results (SI units, energies in joules, wavenumber `ν̃ = E / (h c)`):

* `Δf = 3(ε − n²) / ((2ε + 1)(2n² + 1))`, so `Δf ≥ 0` when `ε ≥ n² ≥ 1`;
* explicit absorption and emission energies;
* **Lippert–Mataga equation**
  `ν̃_abs − ν̃_em = (E⁰_abs − E⁰_em)/(h c) + 2 Δf (μ_e − μ_g)² / (4π ε₀ h c a³)`,
  and in Gaussian-cgs units (`4π ε₀ = 1`) the textbook form
  `ν̃_abs − ν̃_em = (2 / (h c a³)) Δf (μ_e − μ_g)² + const`;
* the solvent contribution is nonnegative, so the Stokes shift is nonnegative whenever the
  gas-phase shift is.

The fast part of the reaction field cancels from the Stokes shift: the shift formula holds for
any fast field, only the slow (orientational) part is fixed by hypothesis.

Setting: `ε₀, a, h, c > 0`, `ε > 0`, real `n`; dipoles are real numbers (collinear `μ_g`, `μ_e`
along the cavity axis, as in IM-09 and in Lippert's derivation).

Not covered: polarizability of the solute (the Onsager `1/(1 − fα)` factors and the
`α ≈ a³/2` variants of the equation), non-collinear dipoles, non-spherical cavities, specific
solvation and hydrogen bonding, incomplete solvent relaxation (dynamic Stokes shift), and any
derivation of assumption 1 from dielectric continuum theory with a frequency-dependent
permittivity.

Catalogue id: SP-11 (depends on IM-09).
-/

open Real Coelestis.Intermolecular

namespace Coelestis.Spectroscopy

/-- Orientation polarizability `Δf = (ε − 1)/(2ε + 1) − (n² − 1)/(2n² + 1)`. -/
noncomputable def orientationPolarizability (ε n : ℝ) : ℝ :=
  (ε - 1) / (2 * ε + 1) - (n ^ 2 - 1) / (2 * n ^ 2 + 1)

/-- Nonequilibrium solvation free energy `G(μ; μ') = −½ R_fast(μ) μ − R_slow(μ') μ + ½ R_slow(μ') μ'`
of a solute dipole `μ` whose electronic (fast) polarization is in equilibrium with `μ` while the
orientational (slow) polarization is the one created by `μ'`. Built from the IM-09
`reactionFieldEnergy`. -/
noncomputable def noneqSolvationEnergy (Rfast Rslow : ℝ → ℝ) (μ μ' : ℝ) : ℝ :=
  reactionFieldEnergy μ (Rfast μ) - Rslow μ' * μ - reactionFieldEnergy μ' (Rslow μ')

/-- **Equilibrium limit.** If the fast and slow parts add up to the static Onsager field, then
for a fully relaxed solvent (`μ' = μ`) the nonequilibrium energy is the IM-09 reaction-field
energy `−½ R_ε(μ) μ`. -/
theorem noneqSolvationEnergy_self (Rfast Rslow : ℝ → ℝ) {ε₀ ε a : ℝ}
    (hSplit : ∀ μ, Rfast μ + Rslow μ = onsagerReactionCoeff μ ε₀ ε a) (μ : ℝ) :
    noneqSolvationEnergy Rfast Rslow μ μ
      = reactionFieldEnergy μ (onsagerReactionCoeff μ ε₀ ε a) := by
  rw [← hSplit μ]
  simp only [noneqSolvationEnergy, reactionFieldEnergy]
  ring

/-- Closed form of the orientation polarizability: `Δf = 3(ε − n²) / ((2ε + 1)(2n² + 1))`. -/
theorem orientationPolarizability_eq {ε : ℝ} (n : ℝ) (hε : 0 < ε) :
    orientationPolarizability ε n = 3 * (ε - n ^ 2) / ((2 * ε + 1) * (2 * n ^ 2 + 1)) := by
  have h1 : 2 * ε + 1 ≠ 0 := by linarith
  have h2 : 2 * n ^ 2 + 1 ≠ 0 := by positivity
  simp only [orientationPolarizability]
  field_simp
  ring

/-- **`Δf ≥ 0`** when `ε ≥ n² ≥ 1`: the static medium is at least as polarizable as its
electronic part. -/
theorem orientationPolarizability_nonneg {ε n : ℝ} (hn : 1 ≤ n ^ 2) (hεn : n ^ 2 ≤ ε) :
    0 ≤ orientationPolarizability ε n := by
  rw [orientationPolarizability_eq n (by linarith)]
  have h1 : 0 < 2 * ε + 1 := by linarith
  have h2 : 0 < 2 * n ^ 2 + 1 := by positivity
  have h3 : 0 ≤ ε - n ^ 2 := by linarith
  positivity

/-- **Absorption and emission energies.** Under the Franck–Condon (absorption) and
full-relaxation (emission) hypotheses, with the fast field the Onsager field of permittivity `n²`
and the slow field the remainder of the static Onsager field,
`E_abs = E⁰_abs − (n² − 1)(μ_e² − μ_g²)/((2n² + 1) 4π ε₀ a³) − 2 Δf μ_g (μ_e − μ_g)/(4π ε₀ a³)`
and the same for `E_em` with `μ_e (μ_e − μ_g)` in the last term. -/
theorem lippertMataga_transitionEnergies (Rfast Rslow : ℝ → ℝ)
    {ε₀ ε n a μg μe Eabs Eem Eabs0 Eem0 : ℝ} (hε₀ : 0 < ε₀) (hε : 0 < ε) (ha : 0 < a)
    (hFast : ∀ μ, Rfast μ = onsagerReactionCoeff μ ε₀ (n ^ 2) a)
    (hSlow : ∀ μ, Rslow μ = onsagerReactionCoeff μ ε₀ ε a - onsagerReactionCoeff μ ε₀ (n ^ 2) a)
    (hAbs : Eabs = Eabs0 + noneqSolvationEnergy Rfast Rslow μe μg
      - noneqSolvationEnergy Rfast Rslow μg μg)
    (hEm : Eem = Eem0 + noneqSolvationEnergy Rfast Rslow μe μe
      - noneqSolvationEnergy Rfast Rslow μg μe) :
    Eabs = Eabs0 - (n ^ 2 - 1) * (μe ^ 2 - μg ^ 2) / ((2 * n ^ 2 + 1) * (4 * π * ε₀ * a ^ 3))
        - 2 * orientationPolarizability ε n * μg * (μe - μg) / (4 * π * ε₀ * a ^ 3) ∧
      Eem = Eem0 - (n ^ 2 - 1) * (μe ^ 2 - μg ^ 2) / ((2 * n ^ 2 + 1) * (4 * π * ε₀ * a ^ 3))
        - 2 * orientationPolarizability ε n * μe * (μe - μg) / (4 * π * ε₀ * a ^ 3) := by
  have hpi := pi_pos
  have h1 : 2 * ε + 1 ≠ 0 := by linarith
  have h2 : 2 * n ^ 2 + 1 ≠ 0 := by positivity
  have h3 : 4 * π * ε₀ * a ^ 3 ≠ 0 := by positivity
  subst hAbs hEm
  simp only [noneqSolvationEnergy, reactionFieldEnergy, hFast, hSlow, onsagerReactionCoeff,
    orientationPolarizability]
  constructor
  · field_simp; ring
  · field_simp; ring

/-- **Lippert–Mataga equation (SI units).** Under the Franck–Condon (absorption) and
full-relaxation (emission) hypotheses, with the slow reaction field the orientational part
`R_ε − R_{n²}` of the static Onsager field (the fast part is arbitrary and cancels), the Stokes
shift in wavenumbers is
`ν̃_abs − ν̃_em = (E⁰_abs − E⁰_em)/(h c) + 2 Δf (μ_e − μ_g)² / (4π ε₀ h c a³)`. -/
theorem lippertMataga_stokesShift (Rfast Rslow : ℝ → ℝ)
    {ε₀ ε n a h c μg μe Eabs Eem Eabs0 Eem0 : ℝ} (hε₀ : 0 < ε₀) (hε : 0 < ε) (ha : 0 < a)
    (hh : 0 < h) (hc : 0 < c)
    (hSlow : ∀ μ, Rslow μ = onsagerReactionCoeff μ ε₀ ε a - onsagerReactionCoeff μ ε₀ (n ^ 2) a)
    (hAbs : Eabs = Eabs0 + noneqSolvationEnergy Rfast Rslow μe μg
      - noneqSolvationEnergy Rfast Rslow μg μg)
    (hEm : Eem = Eem0 + noneqSolvationEnergy Rfast Rslow μe μe
      - noneqSolvationEnergy Rfast Rslow μg μe) :
    (Eabs - Eem) / (h * c) = (Eabs0 - Eem0) / (h * c)
      + 2 * orientationPolarizability ε n * (μe - μg) ^ 2 / (4 * π * ε₀ * h * c * a ^ 3) := by
  have hpi := pi_pos
  have h1 : 2 * ε + 1 ≠ 0 := by linarith
  have h2 : 2 * n ^ 2 + 1 ≠ 0 := by positivity
  have h3 : 4 * π * ε₀ * a ^ 3 ≠ 0 := by positivity
  have h4 : h * c ≠ 0 := by positivity
  have h5 : 4 * π * ε₀ * h * c * a ^ 3 ≠ 0 := by positivity
  subst hAbs hEm
  simp only [noneqSolvationEnergy, reactionFieldEnergy, hSlow, onsagerReactionCoeff,
    orientationPolarizability]
  field_simp
  ring

/-- **Lippert–Mataga equation (Gaussian-cgs units, `4π ε₀ = 1`).**
`ν̃_abs − ν̃_em = (2 / (h c a³)) Δf (μ_e − μ_g)² + (E⁰_abs − E⁰_em)/(h c)`. -/
theorem lippertMataga_stokesShift_gaussian (Rfast Rslow : ℝ → ℝ)
    {ε n a h c μg μe Eabs Eem Eabs0 Eem0 : ℝ} (hε : 0 < ε) (ha : 0 < a) (hh : 0 < h)
    (hc : 0 < c)
    (hSlow : ∀ μ, Rslow μ = onsagerReactionCoeff μ (1 / (4 * π)) ε a
      - onsagerReactionCoeff μ (1 / (4 * π)) (n ^ 2) a)
    (hAbs : Eabs = Eabs0 + noneqSolvationEnergy Rfast Rslow μe μg
      - noneqSolvationEnergy Rfast Rslow μg μg)
    (hEm : Eem = Eem0 + noneqSolvationEnergy Rfast Rslow μe μe
      - noneqSolvationEnergy Rfast Rslow μg μe) :
    (Eabs - Eem) / (h * c) = 2 / (h * c * a ^ 3) * orientationPolarizability ε n * (μe - μg) ^ 2
      + (Eabs0 - Eem0) / (h * c) := by
  have hpi := pi_pos
  rw [lippertMataga_stokesShift Rfast Rslow (by positivity) hε ha hh hc hSlow hAbs hEm]
  have hpi' : π ≠ 0 := pi_ne_zero
  have : 4 * π * (1 / (4 * π)) * h * c * a ^ 3 = h * c * a ^ 3 := by field_simp
  rw [this]
  ring

/-- **The solvent contribution to the Stokes shift is nonnegative** for `ε ≥ n² ≥ 1`: the
Stokes shift in solution is at least the gas-phase one. -/
theorem lippertMataga_solventShift_nonneg (Rfast Rslow : ℝ → ℝ)
    {ε₀ ε n a h c μg μe Eabs Eem Eabs0 Eem0 : ℝ} (hε₀ : 0 < ε₀) (hn : 1 ≤ n ^ 2)
    (hεn : n ^ 2 ≤ ε) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c)
    (hSlow : ∀ μ, Rslow μ = onsagerReactionCoeff μ ε₀ ε a - onsagerReactionCoeff μ ε₀ (n ^ 2) a)
    (hAbs : Eabs = Eabs0 + noneqSolvationEnergy Rfast Rslow μe μg
      - noneqSolvationEnergy Rfast Rslow μg μg)
    (hEm : Eem = Eem0 + noneqSolvationEnergy Rfast Rslow μe μe
      - noneqSolvationEnergy Rfast Rslow μg μe) :
    (Eabs0 - Eem0) / (h * c) ≤ (Eabs - Eem) / (h * c) := by
  rw [lippertMataga_stokesShift Rfast Rslow hε₀ (by linarith) ha hh hc hSlow hAbs hEm]
  have hΔ := orientationPolarizability_nonneg hn hεn
  have hpi := pi_pos
  have : 0 ≤ 2 * orientationPolarizability ε n * (μe - μg) ^ 2 / (4 * π * ε₀ * h * c * a ^ 3) := by
    positivity
  linarith

/-- **The Stokes shift is nonnegative** for `ε ≥ n² ≥ 1` whenever the gas-phase shift
`E⁰_abs − E⁰_em` is. -/
theorem lippertMataga_stokesShift_nonneg (Rfast Rslow : ℝ → ℝ)
    {ε₀ ε n a h c μg μe Eabs Eem Eabs0 Eem0 : ℝ} (hε₀ : 0 < ε₀) (hn : 1 ≤ n ^ 2)
    (hεn : n ^ 2 ≤ ε) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) (hVac : Eem0 ≤ Eabs0)
    (hSlow : ∀ μ, Rslow μ = onsagerReactionCoeff μ ε₀ ε a - onsagerReactionCoeff μ ε₀ (n ^ 2) a)
    (hAbs : Eabs = Eabs0 + noneqSolvationEnergy Rfast Rslow μe μg
      - noneqSolvationEnergy Rfast Rslow μg μg)
    (hEm : Eem = Eem0 + noneqSolvationEnergy Rfast Rslow μe μe
      - noneqSolvationEnergy Rfast Rslow μg μe) :
    0 ≤ (Eabs - Eem) / (h * c) := by
  have h0 : 0 ≤ (Eabs0 - Eem0) / (h * c) := div_nonneg (by linarith) (by positivity)
  exact h0.trans
    (lippertMataga_solventShift_nonneg Rfast Rslow hε₀ hn hεn ha hh hc hSlow hAbs hEm)

end Coelestis.Spectroscopy
