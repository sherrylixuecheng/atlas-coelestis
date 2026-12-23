import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# OR-11 · Primary kinetic isotope effect from the loss of stretching zero-point energy

The textbook zero-point-energy model of the primary H/D kinetic isotope effect. In the reactant,
the bond to the transferred atom is a harmonic stretch with force constant `k > 0` and reduced
mass `μ > 0`, so its angular frequency is `ω = √(k/μ)` and its zero-point energy is `ħ ω / 2`.
At the transition state this stretch has become the reaction coordinate and carries no zero-point
energy. Hence the activation energy is `E_b − ħ ω / 2`, where `E_b` is the classical barrier on
the Born–Oppenheimer surface, and the rate is `k_rate = A exp(−(E_b − ħ ω / 2)/(k_B T))`.

Isotopic substitution H → D changes only the reduced mass `μ_H < μ_D`; the force constant
(Born–Oppenheimer), the barrier `E_b` and the pre-exponential factor `A` are the same for both.
Then

  `k_H / k_D = exp((ZPE_H − ZPE_D)/(k_B T)) = exp(ħ (ω_H − ω_D)/(2 k_B T)) > 1`,

with `ω_H / ω_D = √(μ_D / μ_H)`.

**Results.**
* `stretchFrequency_ratio`: `ω_H / ω_D = √(μ_D / μ_H)` at a common force constant.
* `stretchFrequency_lt`: the heavier isotope has the lower stretching frequency.
* `zpeRate_ratio`: `k_H / k_D = exp((ZPE_H − ZPE_D)/(k_B T))`.
* `one_lt_zpeRate_ratio`: `k_H / k_D > 1` when `μ_H < μ_D`.

**Version.** Only the zero-point energy of the one reactant stretch that becomes the reaction
coordinate enters (all other reactant and transition-state modes are taken isotope-insensitive,
so their contributions cancel); Arrhenius form with a common, isotope-independent
pre-exponential factor; no thermal vibrational excitation, no tunnelling. `ħ`, `k_B`, `T`, `A`,
`k`, `μ_H`, `μ_D` are positive parameters given as explicit hypotheses.

**Related entry.** The FormalChem result imported as NR-01.4 (`ChemPaperLib.NuclearAndRadiochemistry.
IsotopeAndStability.kieRatio`) uses the full single-mode harmonic partition function,
`k_H/k_D = sinh(ħω_H/(2k_BT)) / sinh(ħω_D/(2k_BT))`, which includes thermal excitation; the
zero-point form here is its low-temperature approximation, not the same statement.

**Not covered:** the full partition-function (Bigeleisen) expression, secondary isotope effects,
residual zero-point energy in transition-state bending or symmetric stretching modes
(Westheimer's dependence on transition-state symmetry), tunnelling corrections (Wigner, Bell),
mass dependence of the imaginary frequency and the Swain–Schaad relation for tritium.

Proof sketch: the common factors `A exp(−E_b/(k_B T))` cancel in the ratio, leaving
`exp((ZPE_H − ZPE_D)/(k_B T))`. With `k = μ ω²` and `μ_H < μ_D`, `ω_D < ω_H`, so the exponent is
positive and the exponential exceeds one.

Catalogue id: not yet assigned (direction 26, Organic). Statement drafted by Claude Opus 5.5 medium; proof by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Organic

/-- Harmonic stretching angular frequency `ω = √(k/μ)` for force constant `k` and reduced mass
`μ`. -/
noncomputable def stretchFrequency (k μ : ℝ) : ℝ :=
  Real.sqrt (k / μ)

/-- Zero-point energy `ħ ω / 2` of a harmonic mode with angular frequency `ω`. -/
noncomputable def zeroPointEnergy (hbar ω : ℝ) : ℝ :=
  hbar * ω / 2

/-- Rate constant `A exp(−(E_b − ħω/2)/(k_B T))` when the reactant stretch of reduced mass `μ`
and force constant `k` loses its zero-point energy at the transition state; `E_b` is the classical
barrier height and `A` the pre-exponential factor. -/
noncomputable def zpeRate (A Eb hbar kB T k μ : ℝ) : ℝ :=
  A * Real.exp (-(Eb - zeroPointEnergy hbar (stretchFrequency k μ)) / (kB * T))

/-- At a common force constant the frequency ratio is `ω_H / ω_D = √(μ_D / μ_H)`. -/
theorem stretchFrequency_ratio {k μH μD : ℝ} (hk : 0 < k) (hμH : 0 < μH) (hμD : 0 < μD) :
    stretchFrequency k μH / stretchFrequency k μD = Real.sqrt (μD / μH) := by
  unfold stretchFrequency
  rw [← Real.sqrt_div (div_nonneg hk.le hμH.le), div_div_div_cancel_left₀ _ _ hk.ne']

/-- At a common force constant the heavier isotope has the lower stretching frequency. -/
theorem stretchFrequency_lt {k μH μD : ℝ} (hk : 0 < k) (hμH : 0 < μH) (hHeavier : μH < μD) :
    stretchFrequency k μD < stretchFrequency k μH := by
  unfold stretchFrequency
  exact Real.sqrt_lt_sqrt (div_nonneg hk.le (hμH.trans hHeavier).le)
    (div_lt_div_of_pos_left hk hμH hHeavier)

/-- Zero-point-energy kinetic isotope effect:
`k_H / k_D = exp((ZPE_H − ZPE_D)/(k_B T))` for a common barrier, force constant and
pre-exponential factor. -/
theorem zpeRate_ratio {A Eb hbar kB T k μH μD : ℝ} (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T) :
    zpeRate A Eb hbar kB T k μH / zpeRate A Eb hbar kB T k μD =
      Real.exp ((zeroPointEnergy hbar (stretchFrequency k μH) -
        zeroPointEnergy hbar (stretchFrequency k μD)) / (kB * T)) := by
  unfold zpeRate
  rw [mul_div_mul_left _ _ hA.ne', ← Real.exp_sub]
  congr 1
  ring

/-- The lighter isotope reacts faster: `k_H / k_D > 1` when `μ_H < μ_D`. -/
theorem one_lt_zpeRate_ratio {A Eb hbar kB T k μH μD : ℝ} (hA : 0 < A) (hhbar : 0 < hbar)
    (hkB : 0 < kB) (hT : 0 < T) (hk : 0 < k) (hμH : 0 < μH) (hHeavier : μH < μD) :
    1 < zpeRate A Eb hbar kB T k μH / zpeRate A Eb hbar kB T k μD := by
  rw [zpeRate_ratio hA hkB hT, Real.one_lt_exp_iff]
  have hω : stretchFrequency k μH - stretchFrequency k μD > 0 :=
    sub_pos.mpr (stretchFrequency_lt hk hμH hHeavier)
  unfold zeroPointEnergy
  refine div_pos ?_ (mul_pos hkB hT)
  have : hbar * stretchFrequency k μH / 2 - hbar * stretchFrequency k μD / 2 =
      hbar * (stretchFrequency k μH - stretchFrequency k μD) / 2 := by ring
  rw [this]
  exact div_pos (mul_pos hhbar hω) two_pos

end Coelestis.Organic
