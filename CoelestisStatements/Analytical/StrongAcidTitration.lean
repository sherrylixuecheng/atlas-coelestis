import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# AN-10 · Strong acid–strong base titration: the equivalence point is the point of maximum slope

**Theory.** A strong monoprotic acid HA of analytical concentration `C_a` is titrated with a
strong base MOH. Both are fully dissociated, so the only equilibrium is water autoionization
`[H⁺][OH⁻] = K_w`. With `h = [H⁺] = 10^{-pH}` and `C_b` the analytical concentration of added
base, electroneutrality `h + C_b = C_a + K_w/h` gives the titration curve in inverse form

  `C_b(pH) = C_a + K_w/h − h`,   `h = 10^{-pH}`.

Its derivative is the buffer capacity (Van Slyke) `β(pH) = dC_b/dpH = ln 10 · (h + K_w/h) > 0`,
so the curve is strictly increasing and pH is a function of `C_b`. The equivalence point
`C_b = C_a` is reached exactly at `pH_eq = pK_w/2` (`h = √K_w`). There `β` attains its strict
global minimum `2 ln 10 √K_w`, i.e. the slope `dpH/dC_b = 1/β` of the titration curve is
strictly maximal; and `d²C_b/dpH² = (ln 10)² (K_w/h − h)` changes sign from negative to positive
there, so the equivalence point is the inflection point of the curve.

**Setting and assumptions (explicit hypotheses or stated model choices).**
* Ideal dilute solution: concentrations stand for activities on a fixed standard scale.
* `0 < K_w` (hypothesis `hKw`); `0 < C_a` (hypothesis `hCa`, physically an acid is present; the
  algebra does not use it).
* No dilution: the total volume is held fixed while titrant is added, so `C_a` is constant and
  `C_b` is the only variable. At a fixed total volume `V` and titrant concentration `c_T`,
  `C_b = c_T v / V` is proportional to the added titrant volume `v`, so the maximum of
  `dpH/dv = (c_T/V) dpH/dC_b` is at the same point.
* The titration curve `pH(C_b)` is represented by any function `f` with `C_b(f c) = c` for every
  `c`; such an `f` is necessarily the inverse of the strictly increasing bijection `C_b`.
* Negative `C_b` (base deficit, equivalently added strong acid) is allowed by the algebra; the
  maximum-slope statement holds on the whole line and so in particular for `C_b ≥ 0`.

**Version.** Strong acid with strong base, constant volume, exact charge balance including
`[OH⁻]` and `[H⁺]`.

**Not covered.**
* Titrant dilution. If the volume grows as `V_0 + v`, the maximum of `dpH/dv` is no longer exactly
  at `v_eq`: with `D = h − K_w/h`, `dv/dpH ∝ (h + K_w/h)/(c_b + D)²`, whose `h`-derivative at
  `h = √K_w` is `−8 √K_w / c_b³ ≠ 0` (`c_b` the titrant concentration). The small shift between
  inflection and equivalence point is a separate result (Lund 1976).
* Weak acid with strong base. Even without dilution the minimum of
  `β = ln 10 (h + K_w/h + C_a K_a h/(h + K_a)²)` does not in general coincide with the equivalence
  point `C_b = C_a`; only an approximate statement (titration error bound) holds.
* Polyprotic acids, activity corrections, end-point indicators and the titration error.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
Catalogue id: not yet assigned. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.Analytical

/-- Hydrogen-ion concentration at pH `p`: `h = 10^{-p}`. -/
def titrationHydrogen (p : ℝ) : ℝ := (10 : ℝ) ^ (-p)

/-- Inverse titration curve of a strong acid with a strong base at constant volume: the added
base concentration `C_b = C_a + K_w/h − h` that brings the solution to pH `p`
(electroneutrality `h + C_b = C_a + K_w/h`). -/
def strongTitrationBase (Ca Kw p : ℝ) : ℝ :=
  Ca + Kw / titrationHydrogen p - titrationHydrogen p

/-- Buffer capacity `β = ln 10 · (h + K_w/h)` of the strong acid–strong base mixture at pH `p`. -/
def strongTitrationCapacity (Kw p : ℝ) : ℝ :=
  Real.log 10 * (titrationHydrogen p + Kw / titrationHydrogen p)

/-- pH of the equivalence point, `pK_w/2 = −log₁₀ K_w / 2`. -/
def titrationEquivalencePH (Kw : ℝ) : ℝ := -Real.logb 10 Kw / 2

/-- **Equivalence point.** The added base equals the acid, `C_b = C_a`, exactly at
`pH = pK_w/2`. -/
theorem strongTitrationBase_eq_iff {Ca Kw : ℝ} (hKw : 0 < Kw) (p : ℝ) :
    strongTitrationBase Ca Kw p = Ca ↔ p = titrationEquivalencePH Kw := by
  sorry

/-- **Buffer capacity as slope.** `dC_b/dpH = ln 10 · (h + K_w/h)`. -/
theorem hasDerivAt_strongTitrationBase (Ca Kw p : ℝ) :
    HasDerivAt (strongTitrationBase Ca Kw) (strongTitrationCapacity Kw p) p := by
  sorry

/-- **Curvature.** `d²C_b/dpH² = (ln 10)² (K_w/h − h)`. -/
theorem hasDerivAt_strongTitrationCapacity (Kw p : ℝ) :
    HasDerivAt (strongTitrationCapacity Kw)
      (Real.log 10 ^ 2 * (Kw / titrationHydrogen p - titrationHydrogen p)) p := by
  sorry

/-- **Inflection.** The curvature `K_w/h − h` of the titration curve is negative before the
equivalence pH and positive after it. -/
theorem strongTitration_curvature_sign {Kw : ℝ} (hKw : 0 < Kw) (p : ℝ) :
    (Kw / titrationHydrogen p - titrationHydrogen p < 0 ↔ p < titrationEquivalencePH Kw) ∧
      (0 < Kw / titrationHydrogen p - titrationHydrogen p ↔ titrationEquivalencePH Kw < p) := by
  sorry

/-- **Minimum buffer capacity.** At the equivalence pH the buffer capacity takes the value
`2 ln 10 √K_w`, and this is its strict global minimum. -/
theorem strongTitrationCapacity_min {Kw : ℝ} (hKw : 0 < Kw) :
    strongTitrationCapacity Kw (titrationEquivalencePH Kw) = 2 * Real.log 10 * Real.sqrt Kw ∧
      ∀ p, p ≠ titrationEquivalencePH Kw →
        strongTitrationCapacity Kw (titrationEquivalencePH Kw) < strongTitrationCapacity Kw p := by
  sorry

/-- **Headline: maximum slope at the equivalence point.** Let `f` be the titration curve
`C_b ↦ pH`, i.e. `C_b(f c) = c` for all `c`. Then `f` passes through the equivalence pH at
`c = C_a`, is differentiable everywhere with slope `1/β(f c)`, and its slope at the equivalence
point `C_a` is strictly larger than at every other added-base concentration. -/
theorem strongTitration_max_slope_at_equivalence {Ca Kw : ℝ} (hCa : 0 < Ca) (hKw : 0 < Kw)
    (f : ℝ → ℝ) (hInv : ∀ c, strongTitrationBase Ca Kw (f c) = c) :
    f Ca = titrationEquivalencePH Kw ∧
      (∀ c, HasDerivAt f (strongTitrationCapacity Kw (f c))⁻¹ c) ∧
      ∀ c, c ≠ Ca →
        (strongTitrationCapacity Kw (f c))⁻¹ < (strongTitrationCapacity Kw (f Ca))⁻¹ := by
  sorry

end Coelestis.Analytical
