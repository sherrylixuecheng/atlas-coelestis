import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# OR-10 · Kinetic resolution: conversion, selectivity factor and enantiomeric excess (statement)

**Theory (Kagan–Fiaud).** In a kinetic resolution, a racemic substrate is treated with a chiral
reagent or catalyst under which its two enantiomers react at different rates: the fast enantiomer
`F` with rate constant `k_F`, the slow enantiomer `S` with `k_S`. The selectivity factor is
`s = k_F / k_S > 1`. As the reaction proceeds, the unreacted (recovered) substrate becomes enriched
in the slow enantiomer. With conversion `C` (fraction of substrate consumed) and `ee` the
enantiomeric excess of the recovered substrate, Kagan and Fiaud's relation is
`s = ln[(1 − C)(1 − ee)] / ln[(1 − C)(1 + ee)]`. Two consequences: for every `s > 1` the recovered
substrate can be made as enantiopure as desired by pushing the conversion towards `1`, and the
enantiomeric excess of the product is `ee_P = ee_S (1 − C)/C`.

**Setting.** Amounts (or concentrations in a constant volume) are real functions of time
`x_F x_S p_F p_S : ℝ → ℝ`, defined on all of `ℝ` for convenience (only `t ≥ 0` is meaningful).
All assumptions are explicit hypotheses:
* `hF`, `hS` (irreversible first-order consumption, no racemization, no coupling between the
  enantiomers): `dx_F/dt = −k_F x_F`, `dx_S/dt = −k_S x_S`. These are the mass-action rate laws
  (KN-01) of the two unimolecular (pseudo-first-order) reactions `F → P_F`, `S → P_S`, written
  out directly rather than through a reaction-network object;
* `hRac`, `hpos` (racemic start): `x_F 0 = x_S 0 > 0`;
* `hkS`, `hsel`: `0 < k_S < k_F`, i.e. `s > 1`;
* `hpF`, `hpS`, `hpF0`, `hpS0` (product formation, product theorem only): `dp_F/dt = k_F x_F`,
  `dp_S/dt = k_S x_S`, with no product at `t = 0`.
`conversion x₀ a b = 1 − (a + b)/(2 x₀)` and `enantiomericExcess major minor =
(major − minor)/(major + minor)`; the recovered substrate's `ee` is taken with the slow enantiomer
as major, the product's with the product of the fast enantiomer as major (both positive when
`s > 1`). The Kagan–Fiaud relation is stated under `0 < k_S < k_F` and `t > 0`, so the rate
constants and fast/slow labels agree with the kinetic-resolution convention.

**Not covered.** Dynamic kinetic resolution (in-situ racemization of the substrate), reversible
reactions, non-first-order kinetics (e.g. saturation or catalyst-order effects, nonlinear effects),
parallel kinetic resolution, and the expressions in terms of the product's `ee` alone
(`s = ln[1 − C(1 + ee_P)] / ln[1 − C(1 − ee_P)]`, which follows from the two results here but is
not stated). Selectivity is constant in time (no catalyst deactivation or changing conditions).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Organic/KineticResolution.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id OR-10
(propositions OR-10.1 to OR-10.3; `firstOrder_solution` is a supporting lemma).
-/

namespace Coelestis.Organic

open Filter Topology

/-- Conversion of a racemic substrate of initial total amount `2 x₀`, when `a` and `b` remain of
the two enantiomers: `C = 1 − (a + b)/(2 x₀)`. -/
noncomputable def conversion (x0 a b : ℝ) : ℝ := 1 - (a + b) / (2 * x0)

/-- Enantiomeric excess `(major − minor)/(major + minor)` of a mixture of two enantiomers. -/
noncomputable def enantiomericExcess (major minor : ℝ) : ℝ := (major - minor) / (major + minor)

/-- **Integrated first-order rate law.** If `x' = −k x` at every time, then
`x t = x 0 · e^{−k t}`. -/
theorem firstOrder_solution {x : ℝ → ℝ} {k : ℝ} (hx : ∀ t, HasDerivAt x (-(k * x t)) t) (t : ℝ) :
    x t = x 0 * Real.exp (-(k * t)) := by
  sorry

/-- **Kagan–Fiaud equation.** A racemic substrate (`x_F 0 = x_S 0 > 0`) whose fast- and
slow-reacting enantiomers are consumed by independent irreversible first-order reactions with
rate constants `0 < k_S < k_F` (no racemization). At every time `t > 0`, with conversion `C`
and enantiomeric excess `ee` of the recovered substrate (enriched in the slow enantiomer),
`s = k_F / k_S = ln[(1 − C)(1 − ee)] / ln[(1 − C)(1 + ee)]`. -/
theorem kineticResolution_selectivity {xF xS : ℝ → ℝ} {kF kS : ℝ} (hkS : 0 < kS)
    (hsel : kS < kF)
    (hF : ∀ t, HasDerivAt xF (-(kF * xF t)) t) (hS : ∀ t, HasDerivAt xS (-(kS * xS t)) t)
    (hRac : xF 0 = xS 0) (hpos : 0 < xF 0) {t : ℝ} (ht : 0 < t) :
    kF / kS =
      Real.log ((1 - conversion (xF 0) (xF t) (xS t)) *
          (1 - enantiomericExcess (xS t) (xF t))) /
        Real.log ((1 - conversion (xF 0) (xF t) (xS t)) *
          (1 + enantiomericExcess (xS t) (xF t))) := by
  sorry

/-- **High enantiopurity at high conversion.** Under the same model with selectivity
`s = k_F / k_S > 1` (`0 < k_S < k_F`), the conversion tends to `1` as `t → ∞`, and the
enantiomeric excess of the recovered substrate tends to `1` as the conversion tends to `1`:
for every `ε > 0` there is `δ > 0` such that conversion above `1 − δ` gives `ee > 1 − ε`. -/
theorem kineticResolution_ee_tendsto_one {xF xS : ℝ → ℝ} {kF kS : ℝ} (hkS : 0 < kS)
    (hsel : kS < kF)
    (hF : ∀ t, HasDerivAt xF (-(kF * xF t)) t) (hS : ∀ t, HasDerivAt xS (-(kS * xS t)) t)
    (hRac : xF 0 = xS 0) (hpos : 0 < xF 0) :
    Tendsto (fun t => conversion (xF 0) (xF t) (xS t)) atTop (𝓝 1) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ t, 1 - δ < conversion (xF 0) (xF t) (xS t) →
        1 - ε < enantiomericExcess (xS t) (xF t) := by
  sorry

/-- **Enantiomeric excess of the product.** Under the same model, let `p_F` and `p_S` be the
products formed from zero by the two enantiomers, at rates `k_F x_F` and `k_S x_S`. At every time
`t > 0`, the product's enantiomeric excess (enriched in the product of the fast enantiomer) is
`ee_P = ee_S (1 − C) / C`, where `ee_S` is that of the recovered substrate. -/
theorem kineticResolution_product_ee {xF xS pF pS : ℝ → ℝ} {kF kS : ℝ} (hkS : 0 < kS)
    (hsel : kS < kF)
    (hF : ∀ t, HasDerivAt xF (-(kF * xF t)) t) (hS : ∀ t, HasDerivAt xS (-(kS * xS t)) t)
    (hpF : ∀ t, HasDerivAt pF (kF * xF t) t) (hpS : ∀ t, HasDerivAt pS (kS * xS t) t)
    (hpF0 : pF 0 = 0) (hpS0 : pS 0 = 0)
    (hRac : xF 0 = xS 0) (hpos : 0 < xF 0) {t : ℝ} (ht : 0 < t) :
    enantiomericExcess (pF t) (pS t) =
      enantiomericExcess (xS t) (xF t) * (1 - conversion (xF 0) (xF t) (xS t)) /
        conversion (xF 0) (xF t) (xS t) := by
  sorry

end Coelestis.Organic
