import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# MK-54 · Rayleigh–Plateau energy criterion for a perturbed liquid cylinder

**Theory.** Plateau's statics and Rayleigh (1878): a cylinder of radius `R` whose surface energy
is proportional to its area is unstable to axisymmetric perturbations of wavenumber `k` with
`k R < 1` (wavelength `λ = 2π/k > 2πR`) and stable to those with `k R > 1`. At fixed enclosed
volume the lateral area decreases for long waves and increases for short ones. The same area
criterion underlies the Nichols–Mullins analysis of a crystalline rod.

**Setting.** One period `0 ≤ z ≤ λ = 2π/k` (`wavePeriod k`) of the surface of revolution with
radius `r_ε(z) = a (1 + ε cos k z)` (`perturbedRadius R k ε z`), where
`a = R / √(1 + ε²/2)` (`perturbationAmplitude R ε`). The enclosed volume is
`V(ε) = π ∫₀^λ r_ε² dz` (`enclosedVolume`) and the lateral area is
`A(ε) = 2π ∫₀^λ r_ε √(1 + r_ε'²) dz` (`lateralArea`), with `r_ε'` the Mathlib `deriv`.

**Assumptions** (explicit hypotheses): the radius `R > 0` and the wavenumber `k > 0`
(`hRadius`, `hWavenumber`); the amplitude obeys `|ε| ≤ 1`, so `r_ε ≥ 0` (`hSmall`); and either
`k R < 1` (`hLongWave`) or `k R > 1` (`hShortWave`). The critical case `k R = 1`, a fourth-order
question, is excluded.

**Version.** The one-parameter family above (finite-dimensional, no PDE, no kinetics):
* `enclosedVolume_eq`: `V(ε) = π R² λ` for every `ε` (volume is preserved exactly);
* `lateralArea_unperturbed`: `A(0) = 2π R λ`;
* `lateralArea_second_order`: for `|ε| ≤ 1`,
  `|A(ε) − A(0) − (π R λ / 2) ((k R)² − 1) ε²| ≤ 2π λ (R + R³k² + R⁵k⁴) ε⁴`;
* `lateralArea_decreases_of_long_wave` (`k R < 1`) and `lateralArea_increases_of_short_wave`
  (`k R > 1`): there is `ε₀ > 0` with `A(ε) < A(0)`, respectively `A(ε) > A(0)`,
  for `0 < |ε| < ε₀`.

**Proof sketch.** `r_ε' = −a ε k sin k z`. Pointwise, `1 + x/2 − x²/2 ≤ √(1 + x) ≤ 1 + x/2` for
`x ≥ 0`, so the area integrand lies between `r (1 + r'²/2) − a (a ε k)⁴` and `r (1 + r'²/2)`.
After `u = k z`, the integrals `∫ cos = ∫ sin² cos = 0` and `∫ sin² = π` over one period give
`∫₀^λ r (1 + r'²/2) dz = λ (a + a³ ε² k² / 4)`. With `a² (1 + ε²/2) = R²`, `a ≤ R` and
`R − a ≤ R ε²/4`, the remainder is bounded by a multiple of `ε⁴`. The sign statements follow
because `(π R λ / 2) ((k R)² − 1)` is negative for `k R < 1` and positive for `k R > 1`.

**Not covered.** General volume-preserving perturbations (only the single cosine mode with the
stated amplitude normalization), non-axisymmetric modes, the critical case `k R = 1`, the
inviscid-jet growth rate of Rayleigh and the surface-diffusion kinetics of Nichols and Mullins.

Catalogue id: MK-?? (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open MeasureTheory intervalIntegral

/-- Amplitude `a = R / √(1 + ε²/2)` that keeps the enclosed volume of the perturbed cylinder
equal to `π R² λ`. -/
noncomputable def perturbationAmplitude (R ε : ℝ) : ℝ :=
  R / Real.sqrt (1 + ε ^ 2 / 2)

/-- One wavelength `λ = 2π / k`. -/
noncomputable def wavePeriod (k : ℝ) : ℝ :=
  2 * Real.pi / k

/-- Radius `r_ε(z) = a (1 + ε cos k z)` of the axisymmetrically perturbed cylinder. -/
noncomputable def perturbedRadius (R k ε z : ℝ) : ℝ :=
  perturbationAmplitude R ε * (1 + ε * Real.cos (k * z))

/-- Volume `π ∫₀^λ r_ε(z)² dz` enclosed by one period of the perturbed cylinder. -/
noncomputable def enclosedVolume (R k ε : ℝ) : ℝ :=
  Real.pi * ∫ z in (0 : ℝ)..wavePeriod k, perturbedRadius R k ε z ^ 2

/-- Lateral area `2π ∫₀^λ r_ε(z) √(1 + r_ε'(z)²) dz` of one period of the perturbed cylinder. -/
noncomputable def lateralArea (R k ε : ℝ) : ℝ :=
  2 * Real.pi * ∫ z in (0 : ℝ)..wavePeriod k,
    perturbedRadius R k ε z * Real.sqrt (1 + deriv (perturbedRadius R k ε) z ^ 2)

/-! ### Main results -/

/-- The amplitude normalization preserves the enclosed volume exactly:
`π ∫₀^λ r_ε² dz = π R² λ` for every `ε`. -/
theorem enclosedVolume_eq (R k ε : ℝ) (hWavenumber : 0 < k) :
    enclosedVolume R k ε = Real.pi * R ^ 2 * wavePeriod k := by
  sorry

/-- The unperturbed cylinder: `A(0) = 2π R λ`. -/
theorem lateralArea_unperturbed (R k : ℝ) (hRadius : 0 < R) (hWavenumber : 0 < k) :
    lateralArea R k 0 = 2 * Real.pi * R * wavePeriod k := by
  sorry

/-- Second-order area change with an explicit quartic remainder: for `|ε| ≤ 1`,
`|A(ε) − A(0) − (π R λ / 2) ((k R)² − 1) ε²| ≤ 2π λ (R + R³k² + R⁵k⁴) ε⁴`. -/
theorem lateralArea_second_order (R k : ℝ) (hRadius : 0 < R) (hWavenumber : 0 < k) (ε : ℝ)
    (hSmall : |ε| ≤ 1) :
    |lateralArea R k ε - lateralArea R k 0 -
        Real.pi * R * wavePeriod k / 2 * ((k * R) ^ 2 - 1) * ε ^ 2| ≤
      2 * Real.pi * wavePeriod k * (R + R ^ 3 * k ^ 2 + R ^ 5 * k ^ 4) * ε ^ 4 := by
  sorry

/-- Rayleigh–Plateau instability: for long waves `k R < 1`, small volume-preserving perturbations
decrease the lateral area. -/
theorem lateralArea_decreases_of_long_wave (R k : ℝ) (hRadius : 0 < R) (hWavenumber : 0 < k)
    (hLongWave : k * R < 1) :
    ∃ ε₀ > 0, ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ → lateralArea R k ε < lateralArea R k 0 := by
  sorry

/-- Rayleigh–Plateau stability: for short waves `k R > 1`, small volume-preserving perturbations
increase the lateral area. -/
theorem lateralArea_increases_of_short_wave (R k : ℝ) (hRadius : 0 < R) (hWavenumber : 0 < k)
    (hShortWave : 1 < k * R) :
    ∃ ε₀ > 0, ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ → lateralArea R k 0 < lateralArea R k ε := by
  sorry

end Coelestis.Microstructure
