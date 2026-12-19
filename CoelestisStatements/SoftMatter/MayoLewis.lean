import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# PS-18 · Mayo–Lewis copolymer composition equation (terminal model) (statement)

**Theory.** In a free-radical copolymerization of two monomers `M₁`, `M₂`, the *terminal model*
(Mayo and Lewis, 1944) assumes that the rate of adding a monomer to a growing chain depends only on
the monomer and on the last unit of the chain (a first-order Markov chain). With `R₁ = [~M₁•]`,
`R₂ = [~M₂•]` the concentrations of the two kinds of chain end and the four propagation steps

  `~M₁• + M₁ → ~M₁•` (`k₁₁`),  `~M₁• + M₂ → ~M₂•` (`k₁₂`),
  `~M₂• + M₁ → ~M₁•` (`k₂₁`),  `~M₂• + M₂ → ~M₂•` (`k₂₂`),

the monomers are consumed at the rates

  `−d[M₁]/dt = k₁₁ R₁ [M₁] + k₂₁ R₂ [M₁]`,  `−d[M₂]/dt = k₁₂ R₁ [M₂] + k₂₂ R₂ [M₂]`.

The steady-state assumption on the radicals is that the two cross-propagation steps balance,
`k₁₂ R₁ [M₂] = k₂₁ R₂ [M₁]`. With the reactivity ratios `r₁ = k₁₁/k₁₂`, `r₂ = k₂₂/k₂₁` this gives
the copolymer composition equation

  `d[M₁]/d[M₂] = [M₁] (r₁[M₁] + [M₂]) / ([M₂] ([M₁] + r₂[M₂]))`,

and, with feed mole fractions `f₁ = [M₁]/([M₁]+[M₂])`, `f₂ = 1 − f₁`, the instantaneous copolymer
mole fraction

  `F₁ = (r₁ f₁² + f₁ f₂) / (r₁ f₁² + 2 f₁ f₂ + r₂ f₂²)`.

The row's formula was checked and is correct.

**Setting.** Concentrations and rate constants are real numbers. `d[M₁]/d[M₂]` is read as the ratio
of the two instantaneous consumption rates (`monomer1ConsumptionRate / monomer2ConsumptionRate`),
which is how the composition equation is used; no differential equation in time is solved.
Assumptions, all explicit hypotheses: positive rate constants `k₁₁, k₁₂, k₂₁, k₂₂`, positive radical
concentrations `R₁, R₂`, positive monomer concentrations `[M₁], [M₂]`, and the cross-propagation
steady state `hSteady : k₁₂ R₁ [M₂] = k₂₁ R₂ [M₁]`. The reactivity ratios are written out as
`k₁₁ / k₁₂` and `k₂₂ / k₂₁` in the main theorems; the corollaries take `r₁, r₂ > 0` directly.

The statements are:

* `mayoLewis_composition` (PS-18.1): the consumption-rate ratio equals
  `mayoLewisRatio r₁ r₂ [M₁] [M₂]`.
* `mayoLewis_copolymerFraction` (PS-18.2): `rate₁/(rate₁ + rate₂) = F₁(f₁, f₂)` with
  `f₁ = [M₁]/([M₁]+[M₂])`, `f₂ = [M₂]/([M₁]+[M₂])`.
* `copolymerFraction_eq_self_iff` (PS-18.3): for `0 < f₁ < 1`, `F₁(f₁, 1 − f₁) = f₁` (azeotropic
  feed) iff `f₁ (2 − r₁ − r₂) = 1 − r₂`. No condition on `r₁, r₂` beyond positivity is needed.
* `copolymerFraction_eq_self_iff_azeotrope` (PS-18.4): if moreover `r₁ + r₂ ≠ 2`, the azeotropic
  feed is unique: `F₁ = f₁ ↔ f₁ = (1 − r₂)/(2 − r₁ − r₂)`.
* `azeotropeFraction_spec` (PS-18.5): if `r₁, r₂ < 1` or `r₁, r₂ > 1`, then
  `(1 − r₂)/(2 − r₁ − r₂)` lies in `(0, 1)` and is an azeotropic feed.
* `mayoLewisRatio_ideal` (PS-18.6): ideal copolymerization `r₁ r₂ = 1` gives
  `d[M₁]/d[M₂] = r₁ [M₁]/[M₂]` (equivalently `F₁/F₂ = r₁ f₁/f₂`).

**Not covered here.** Penultimate (second-order Markov) and depropagation effects; composition drift
with conversion (integration of the composition equation, Skeist/Meyer–Lowry); the kinetic
justification of the steady state itself (it is a hypothesis); sequence-length statistics; the
degenerate case `r₁ + r₂ = 2` beyond what PS-18.3 says (for `r₁ = r₂ = 1` every feed is
azeotropic, for `r₁ ≠ r₂` none is); the existence statement when exactly one ratio exceeds 1 (then
no azeotrope lies in `(0, 1)`, not proved here).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SoftMatter/MayoLewis.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id PS-18
(propositions PS-18.1–PS-18.6).
-/

namespace Coelestis.SoftMatter

/-- Terminal model: rate of consumption of monomer 1, `−d[M₁]/dt = k₁₁ R₁ [M₁] + k₂₁ R₂ [M₁]`. -/
noncomputable def monomer1ConsumptionRate (k11 k21 R1 R2 M1 : ℝ) : ℝ :=
  k11 * R1 * M1 + k21 * R2 * M1

/-- Terminal model: rate of consumption of monomer 2, `−d[M₂]/dt = k₁₂ R₁ [M₂] + k₂₂ R₂ [M₂]`. -/
noncomputable def monomer2ConsumptionRate (k12 k22 R1 R2 M2 : ℝ) : ℝ :=
  k12 * R1 * M2 + k22 * R2 * M2

/-- The Mayo–Lewis right-hand side `[M₁] (r₁[M₁] + [M₂]) / ([M₂] ([M₁] + r₂[M₂]))`. -/
noncomputable def mayoLewisRatio (r1 r2 M1 M2 : ℝ) : ℝ :=
  M1 * (r1 * M1 + M2) / (M2 * (M1 + r2 * M2))

/-- Instantaneous copolymer mole fraction of monomer 1,
`F₁ = (r₁ f₁² + f₁ f₂) / (r₁ f₁² + 2 f₁ f₂ + r₂ f₂²)`. -/
noncomputable def copolymerFraction (r1 r2 f1 f2 : ℝ) : ℝ :=
  (r1 * f1 ^ 2 + f1 * f2) / (r1 * f1 ^ 2 + 2 * f1 * f2 + r2 * f2 ^ 2)

/-- The azeotropic feed fraction `(1 − r₂) / (2 − r₁ − r₂)`. -/
noncomputable def azeotropeFraction (r1 r2 : ℝ) : ℝ :=
  (1 - r2) / (2 - r1 - r2)

/-- **Mayo–Lewis copolymer composition equation** (terminal model, PS-18.1). At the
cross-propagation steady state, the ratio of the monomer consumption rates is
`[M₁] (r₁[M₁] + [M₂]) / ([M₂] ([M₁] + r₂[M₂]))` with `r₁ = k₁₁/k₁₂`, `r₂ = k₂₂/k₂₁`. -/
theorem mayoLewis_composition {k11 k12 k21 k22 R1 R2 M1 M2 : ℝ}
    (hk11 : 0 < k11) (hk12 : 0 < k12) (hk21 : 0 < k21) (hk22 : 0 < k22)
    (hR1 : 0 < R1) (hR2 : 0 < R2) (hM1 : 0 < M1) (hM2 : 0 < M2)
    (hSteady : k12 * R1 * M2 = k21 * R2 * M1) :
    monomer1ConsumptionRate k11 k21 R1 R2 M1 / monomer2ConsumptionRate k12 k22 R1 R2 M2 =
      mayoLewisRatio (k11 / k12) (k22 / k21) M1 M2 := by
  sorry

/-- **Copolymer composition in mole fractions** (PS-18.2). The mole fraction of monomer 1 in the
copolymer being formed, `rate₁/(rate₁ + rate₂)`, equals
`F₁ = (r₁ f₁² + f₁ f₂) / (r₁ f₁² + 2 f₁ f₂ + r₂ f₂²)` at the feed mole fractions
`f₁ = [M₁]/([M₁]+[M₂])`, `f₂ = [M₂]/([M₁]+[M₂])`. -/
theorem mayoLewis_copolymerFraction {k11 k12 k21 k22 R1 R2 M1 M2 : ℝ}
    (hk11 : 0 < k11) (hk12 : 0 < k12) (hk21 : 0 < k21) (hk22 : 0 < k22)
    (hR1 : 0 < R1) (hR2 : 0 < R2) (hM1 : 0 < M1) (hM2 : 0 < M2)
    (hSteady : k12 * R1 * M2 = k21 * R2 * M1) :
    monomer1ConsumptionRate k11 k21 R1 R2 M1 /
        (monomer1ConsumptionRate k11 k21 R1 R2 M1 + monomer2ConsumptionRate k12 k22 R1 R2 M2) =
      copolymerFraction (k11 / k12) (k22 / k21) (M1 / (M1 + M2)) (M2 / (M1 + M2)) := by
  sorry

/-- **Azeotropic feed condition** (PS-18.3). For positive reactivity ratios and a feed fraction
`0 < f₁ < 1`, the copolymer has the feed composition, `F₁ = f₁`, iff `f₁ (2 − r₁ − r₂) = 1 − r₂`. -/
theorem copolymerFraction_eq_self_iff {r1 r2 f1 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hf1 : 0 < f1) (hf1' : f1 < 1) :
    copolymerFraction r1 r2 f1 (1 - f1) = f1 ↔ f1 * (2 - r1 - r2) = 1 - r2 := by
  sorry

/-- **Azeotropic composition** (PS-18.4). If `r₁ + r₂ ≠ 2`, the only feed fraction in `(0, 1)` with
`F₁ = f₁` is `f₁ = (1 − r₂)/(2 − r₁ − r₂)`. -/
theorem copolymerFraction_eq_self_iff_azeotrope {r1 r2 f1 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hSum : r1 + r2 ≠ 2) (hf1 : 0 < f1) (hf1' : f1 < 1) :
    copolymerFraction r1 r2 f1 (1 - f1) = f1 ↔ f1 = azeotropeFraction r1 r2 := by
  sorry

/-- **Existence of the azeotrope** (PS-18.5). If both reactivity ratios are below 1, or both are
above 1, the azeotropic fraction `(1 − r₂)/(2 − r₁ − r₂)` lies in `(0, 1)` and the copolymer formed
from that feed has the feed composition. -/
theorem azeotropeFraction_spec {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hBoth : (r1 < 1 ∧ r2 < 1) ∨ (1 < r1 ∧ 1 < r2)) :
    0 < azeotropeFraction r1 r2 ∧ azeotropeFraction r1 r2 < 1 ∧
      copolymerFraction r1 r2 (azeotropeFraction r1 r2) (1 - azeotropeFraction r1 r2) =
        azeotropeFraction r1 r2 := by
  sorry

/-- **Ideal copolymerization** (PS-18.6). If `r₁ r₂ = 1`, the composition equation reduces to
`d[M₁]/d[M₂] = r₁ [M₁]/[M₂]`. -/
theorem mayoLewisRatio_ideal {r1 r2 M1 M2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hIdeal : r1 * r2 = 1) (hM1 : 0 < M1) (hM2 : 0 < M2) :
    mayoLewisRatio r1 r2 M1 M2 = r1 * M1 / M2 := by
  sorry

end Coelestis.SoftMatter
