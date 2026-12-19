import LandauDamping.Limit.EpsilonLimit.HkmClass.SolutionOnLimit
import LandauDamping.Limit.EquilibriumBridge.SchwartzHigherMoments

/-!
# The per-moment equation at a **Schwartz-class** equilibrium — `hf0bd`/`hf0line` discharged

`Limit.EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep`
(`HkmClass/MomentEquation.lean`) and its consumer
`Limit.EpsilonLimitEquationSetup.unregProfileSolutionOn_limit` (`HkmClass/SolutionOnLimit.lean`)
carry two hypotheses on the equilibrium's higher velocity moments — the sup bound `hf0bd` and the
one-step naming identity `hf0line` — because `Limit.EquilibriumClass` controls `f̂⁰` and its first
derivative only. That is register entry `MATH-R9-equilibrium-higher-moments`.

This module removes them, at the equilibrium the public assembly actually uses. Locked semantic
decision 10 already commits `f⁰` to being Schwartz-class, and
`Limit.exists_publicVlasovSolution` (`Book/PublicAssembly/Existence.lean`) already builds its
`Limit.EpsilonLimitEquationSetup` at `Limit.analyticMomentFamilyOfSchwartz f⁰` — the equality
`D.f0 = analyticMomentFamilyOfSchwartz f⁰` is proved there, internally, as `hf0eq`. So the two
hypotheses are replaced here by exactly that equality, and discharged from
`EquilibriumBridge/SchwartzHigherMoments.lean`.

## What lands here

* `Limit.EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_of_schwartz` — item (c)'s equation
  with `hf0bd`/`hf0line` gone.
* `Limit.EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_on_of_schwartz` — the same over the
  retained `Finset` the truncated energy argument reads.
* `Limit.EpsilonLimitEquationSetup.unregProfileSolutionOn_limit_of_schwartz` — items (b1)/(b2)'s
  inhabitation of `Limit.UnregProfileSolutionOn`, unconditionally on the equilibrium side.

## What is *not* claimed

Nothing is weakened and nothing new is proved about an arbitrary `Limit.EquilibriumClass`
equilibrium: `EquilibriumClass` still does not control the higher moments, and the two hypotheses
still stand on the general statements in `HkmClass/MomentEquation.lean`. What changes is that a
Schwartz-class equilibrium — the only kind the public assembly ever produces — discharges them.
The remaining restrictions of item (c) are untouched: the **open** horizon `(0, T)`
(`MATH-P15E-pointwise-equation-endpoints`) and the truncated moment range (item (b) of
`MATH-R9-limit-class-membership`).

## Interval and regime

`t ∈ (0, T)` for the equation, `|γ| + 1 ≤ N` with `N + q ≤ ⌊P.m⌋` and `d < 2q`; for the solution
statement additionally `n + 1 + q ≤ ⌊P.m⌋` and `d/2 < n`.

## Source

Register entry `_formalization/deferrals.yaml#MATH-R9-equilibrium-higher-moments`, Stage 2 of
`_formalization/r9_equilibrium_moments_wire.blueprint.md`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
  Set

open scoped ContDiff Topology

noncomputable section

variable {d : ℕ}

/-! ## The two equilibrium hypotheses, at the Schwartz-class equilibrium -/

/-- **`hf0bd` at a setup whose equilibrium is the Schwartz-class one.** -/
theorem EpsilonLimitSetup.norm_f0_le_of_schwartz {P : LDParameters d} (D : EpsilonLimitSetup P)
    (N : ℕ) (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hf0 : D.f0 = analyticMomentFamilyOfSchwartz g) (gam : Fin d → ℕ) (hgam : (∑ x, gam x) ≤ N)
    (zeta : EuclideanSpace ℝ (Fin d)) :
    ‖D.f0 gam 0 zeta‖ ≤ schwartzMomentSupConst N g := by
  rw [hf0]
  exact norm_analyticMomentFamilyOfSchwartz_le N g gam hgam zeta

/-- **`hf0line` at a setup whose equilibrium is the Schwartz-class one.** -/
theorem EpsilonLimitSetup.hasDerivAt_f0_line_of_schwartz {P : LDParameters d}
    (D : EpsilonLimitSetup P) (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hf0 : D.f0 = analyticMomentFamilyOfSchwartz g) (gam : Fin d → ℕ) (i : Fin d)
    (mm : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) (tau : ℝ) :
    HasDerivAt (fun r : ℝ => D.f0 gam mm (xi + r • EuclideanSpace.single i (1 : ℝ)))
      (Complex.I * D.f0 (gam + Pi.single i 1) mm
        (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau := by
  simp only [hf0]
  exact hasDerivAt_analyticMomentFamilyOfSchwartz_line g gam i mm xi tau

/-! ## R9 item (c), with the equilibrium hypotheses gone -/

/-- **R9 item (c) at a Schwartz-class equilibrium.**

`Limit.EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep` with `hf0bd` and `hf0line` discharged
from `EquilibriumBridge/SchwartzHigherMoments.lean`, at the cost of the single hypothesis that the
setup's equilibrium is the family R3 builds from a Schwartz `f⁰` — locked decision 10's own
commitment, and what `Limit.exists_publicVlasovSolution` already supplies.

faithfulness: **weaker** — the equation is obtained on the open horizon interval `t ∈ (0,T)` rather
than at every `0 ≤ t`, and at the truncated moment range `|γ| + 1 ≤ N` with `N + q ≤ ⌊P.m⌋` rather
than at every multi-index. The two equilibrium hypotheses of
`MATH-R9-equilibrium-higher-moments` are gone. -/
theorem EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_of_schwartz {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q N : ℕ} (hq : d < 2 * q)
    (hbudget : N + q ≤ Nat.floor P.m) (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hf0 : D.toEpsilonLimitSetup.f0 = analyticMomentFamilyOfSchwartz g)
    {gamma : Fin d → ℕ} (hgamma : (∑ x, gamma x) + 1 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r : ℝ => D.toEpsilonLimitSetup.limitMomentRep gamma r k eta)
      (unregProfileRhs D.toEpsilonLimitSetup.W D.toEpsilonLimitSetup.f0 t
        (fun beta => D.toEpsilonLimitSetup.limitMomentRep beta t) gamma k eta) t :=
  D.hasDerivAt_limitMomentRep (Cf0 := schwartzMomentSupConst N g) hq hbudget
    (fun gam hgam zeta =>
      D.toEpsilonLimitSetup.norm_f0_le_of_schwartz N g hf0 gam hgam zeta)
    (fun gam _ i mm xi tau =>
      D.toEpsilonLimitSetup.hasDerivAt_f0_line_of_schwartz g hf0 gam i mm xi tau)
    hgamma ht k eta

/-- **R9 item (c) at a Schwartz-class equilibrium, over the retained `Finset`.**

`Limit.EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_on` with the same two hypotheses gone;
`mtr = Limit.momentTraceOrder d` is the intended reading.

faithfulness: **weaker** — as `hasDerivAt_limitMomentRep_of_schwartz`, with the retained set
truncated to `multiIndexLeDeg d mtr` and the parameter budget `mtr + 1 + q ≤ ⌊P.m⌋`. -/
theorem EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_on_of_schwartz {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q mtr : ℕ} (hq : d < 2 * q)
    (hbudget : mtr + 1 + q ≤ Nat.floor P.m) (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hf0 : D.toEpsilonLimitSetup.f0 = analyticMomentFamilyOfSchwartz g)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) :
    ∀ gamma ∈ multiIndexLeDeg d mtr, ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun r : ℝ => D.toEpsilonLimitSetup.limitMomentRep gamma r k eta)
        (unregProfileRhs D.toEpsilonLimitSetup.W D.toEpsilonLimitSetup.f0 t
          (fun beta => D.toEpsilonLimitSetup.limitMomentRep beta t) gamma k eta) t :=
  D.hasDerivAt_limitMomentRep_on (Cf0 := schwartzMomentSupConst (mtr + 1) g) hq hbudget
    (fun gam hgam zeta =>
      D.toEpsilonLimitSetup.norm_f0_le_of_schwartz (mtr + 1) g hf0 gam hgam zeta)
    (fun gam _ i mm xi tau =>
      D.toEpsilonLimitSetup.hasDerivAt_f0_line_of_schwartz g hf0 gam i mm xi tau)
    ht

/-! ## The horizon-indexed solution concept, unconditionally on the equilibrium side -/

/-- **The `ε`-limit family is an `Limit.UnregProfileSolutionOn` at a Schwartz-class equilibrium.**

`Limit.EpsilonLimitEquationSetup.unregProfileSolutionOn_limit` with its two equilibrium hypotheses
discharged. This is the outermost statement `MATH-R9-equilibrium-higher-moments` was attached to.

faithfulness: **weaker** — inhabitation of the horizon-indexed sibling
`Limit.UnregProfileSolutionOn` at the **reduced** bundle `momentOrderParameters P n hn` with
`n + 1 + q ≤ ⌊P.m⌋`, not of the landed `Limit.UnregProfileSolution` at `P`. -/
theorem EpsilonLimitEquationSetup.unregProfileSolutionOn_limit_of_schwartz {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q n : ℕ} (hq : d < 2 * q)
    (hn : (d : ℝ) / 2 < (n : ℝ)) (hbudget : n + 1 + q ≤ Nat.floor P.m)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hf0 : D.toEpsilonLimitSetup.f0 = analyticMomentFamilyOfSchwartz g) :
    ∃ U : UnregProfileSolutionOn (momentOrderParameters P n hn) D.toEpsilonLimitSetup.W
        D.toEpsilonLimitSetup.T,
      U.a = (fun t beta => D.toEpsilonLimitSetup.limitMomentRep beta t)
        ∧ U.f0 = D.toEpsilonLimitSetup.f0 :=
  D.unregProfileSolutionOn_limit (Cf0 := schwartzMomentSupConst (n + 1) g) hq hn (by omega)
    (fun gam hgam zeta =>
      D.toEpsilonLimitSetup.norm_f0_le_of_schwartz (n + 1) g hf0 gam hgam zeta)
    (fun gam _ i mm xi tau =>
      D.toEpsilonLimitSetup.hasDerivAt_f0_line_of_schwartz g hf0 gam i mm xi tau)

end

end Limit

end LandauDamping
