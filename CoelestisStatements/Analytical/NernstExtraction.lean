import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# AN-07 · Nernst distribution law and multi-stage liquid-liquid extraction (statement)

**Theory.** Nernst (1891): a solute that dissolves in two immiscible solvents distributes itself
between them so that, at equilibrium, the ratio of its concentrations is a constant independent
of how much solute there is, `K_D = c_org / c_aq`. Repeated extraction of an aqueous solution
with `n` fresh portions of organic solvent, each of volume `V_org / n`, leaves the fraction
`(1 + K_D V_org / (n V_aq))^(-n)` of the solute in the aqueous phase. With the dimensionless
extraction capacity `x = K_D V_org / V_aq > 0` this fraction strictly decreases with `n` (several
small portions beat one large portion of the same total volume) and tends to `exp(-x)`, the best
that any number of portions of total volume `V_org` can achieve.

**Setting and assumptions.** One solute species in two immiscible liquid phases (organic `org`,
aqueous `aq`) at fixed temperature `T` and pressure; both phases ideal-dilute, so the chemical
potential is `μ = μ° + R T ln c` with `c` the concentration divided by the standard concentration
(a positive pure number); the standard potentials `μ°_org`, `μ°_aq` are given constants at that
`T`, `p`. No association, dissociation or complexation of the solute in either phase (a single
species), no mutual solubility of the solvents (the phase volumes do not change), equilibrium in
every stage, no loss of solute. Each stage starts with fresh organic solvent free of solute. The
mass balance is stated for amounts: amount in the aqueous phase before the stage equals
`c_aq V_aq + c_org V_org'` after it. The distribution constant `K_D ≥ 0` and the volumes
`V_aq > 0`, `V_org ≥ 0` are inputs; physical assumptions appear as explicit hypotheses.

**Proof sketch.** Equal potentials give `R T (ln c_org − ln c_aq) = −(μ°_org − μ°_aq)`; divide by
`R T` and exponentiate. The one-stage mass balance with `c_org = K_D c_aq` is linear in `c_aq`.
The `n`-stage formula follows by induction on the stage, each stage multiplying the aqueous amount
by `V_aq / (V_aq + K_D V_org / n) = (1 + x / n)⁻¹`. Strict decrease: with `a = 1 + x/n`,
`b = 1 + x/(n+1)` and `b = a (1 + h)`, Bernoulli's inequality `(1 + h)ⁿ ≥ 1 + n h` gives
`bⁿ⁺¹ ≥ aⁿ · b (1 + n h)`, and `b (1 + n h) − 1 = x² / ((n+1)² (n+x)) > 0`. The limit is Mathlib's
`Real.tendsto_one_add_div_pow_exp` with the inverse taken.

**Not covered here.** Activity coefficients (non-ideal phases), association or dissociation and
the resulting concentration-dependent distribution ratio `D`, pH-dependent extraction of acids
and bases, mutual solubility of the solvents and volume changes, unequal portions, countercurrent
(Craig) distribution, extraction kinetics.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Analytical/NernstExtraction.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
Catalogue id AN-07 (propositions AN-07.1 to AN-07.6).
-/

namespace Coelestis.Analytical

open Real Filter Topology

/-- **Nernst distribution constant** `K_D = exp(−(μ°_org − μ°_aq) / (R T))` from the standard
chemical potentials of the solute in the organic and aqueous phases. -/
noncomputable def distributionConstant (μorg μaq R T : ℝ) : ℝ :=
  exp (-(μorg - μaq) / (R * T))

/-- **Fraction left in the aqueous phase** after `n` successive extractions with equal fresh
portions, as a function of the extraction capacity `x = K_D V_org / V_aq`:
`(1 + x / n)^(-n)`. (For `n = 0`, no extraction, Lean's `x / 0 = 0` gives `1`.) -/
noncomputable def extractionRemaining (x : ℝ) (n : ℕ) : ℝ :=
  ((1 + x / n) ^ n)⁻¹

/-- **AN-07.1 · Nernst distribution law.** If the solute has equal chemical potentials
`μ°_org + R T ln c_org = μ°_aq + R T ln c_aq` in two ideal-dilute phases, the concentration
ratio is the distribution constant `exp(−(μ°_org − μ°_aq) / (R T))`. -/
theorem nernst_distribution_law (μorg μaq R T corg caq : ℝ) (hR : 0 < R) (hT : 0 < T)
    (hcorg : 0 < corg) (hcaq : 0 < caq)
    (hEqPot : μorg + R * T * log corg = μaq + R * T * log caq) :
    corg / caq = distributionConstant μorg μaq R T := by
  sorry

/-- **AN-07.2 · The distribution ratio does not depend on concentration.** Any two equilibrium
pairs of concentrations of the same solute between the same two phases at the same `T` have the
same ratio `c_org / c_aq`. -/
theorem distribution_ratio_indep (μorg μaq R T corg caq corg' caq' : ℝ) (hR : 0 < R)
    (hT : 0 < T) (hcorg : 0 < corg) (hcaq : 0 < caq) (hcorg' : 0 < corg') (hcaq' : 0 < caq')
    (hEqPot : μorg + R * T * log corg = μaq + R * T * log caq)
    (hEqPot' : μorg + R * T * log corg' = μaq + R * T * log caq') :
    corg / caq = corg' / caq' := by
  sorry

/-- **AN-07.3 · One-stage extraction.** An amount `m` of solute in aqueous volume `V_aq`,
equilibrated with fresh organic volume `V_org` (`c_org = K_D c_aq`, amount conserved
`c_aq V_aq + c_org V_org = m`), leaves the amount `m · V_aq / (V_aq + K_D V_org)` in the aqueous
phase. -/
theorem oneStage_remaining (K V_aq V_org m caq corg : ℝ) (hK : 0 ≤ K) (hVaq : 0 < V_aq)
    (hVorg : 0 ≤ V_org) (hDist : corg = K * caq) (hBal : caq * V_aq + corg * V_org = m) :
    caq * V_aq = m * (V_aq / (V_aq + K * V_org)) := by
  sorry

/-- **AN-07.4 · `n`-stage extraction.** Extract `n ≥ 1` times, each time with a fresh organic
portion of volume `V_org / n`. Stage `k + 1` (`k < n`) starts with the aqueous amount `a k`,
reaches the distribution equilibrium `c_org k = K_D c_aq k`, conserves the amount
`c_aq k V_aq + c_org k (V_org / n) = a k`, and leaves `a (k + 1) = c_aq k V_aq`. Then the
amount left after the last stage is `a n = a 0 · (1 + K_D V_org / (n V_aq))^(-n)`. -/
theorem multiStage_remaining (K V_aq V_org : ℝ) (n : ℕ) (a caq corg : ℕ → ℝ) (hn : 0 < n)
    (hK : 0 ≤ K) (hVaq : 0 < V_aq) (hVorg : 0 ≤ V_org)
    (hDist : ∀ k < n, corg k = K * caq k)
    (hBal : ∀ k < n, caq k * V_aq + corg k * (V_org / n) = a k)
    (hLeft : ∀ k < n, a (k + 1) = caq k * V_aq) :
    a n = a 0 * extractionRemaining (K * V_org / V_aq) n := by
  sorry

/-- **AN-07.5 · More portions extract more.** For a positive extraction capacity
`x = K_D V_org / V_aq > 0` the remaining fraction `(1 + x / n)^(-n)` strictly decreases with the
number `n` of equal portions (starting from `1` at `n = 0`, no extraction). -/
theorem extractionRemaining_strictAnti (x : ℝ) (hx : 0 < x) :
    StrictAnti (extractionRemaining x) := by
  sorry

/-- **AN-07.6 · Limit of infinitely many portions.** As the number of equal portions grows,
the remaining fraction `(1 + x / n)^(-n)` tends to `exp(−x)`, `x = K_D V_org / V_aq`. -/
theorem extractionRemaining_tendsto (x : ℝ) :
    Tendsto (extractionRemaining x) atTop (𝓝 (exp (-x))) := by
  sorry

end Coelestis.Analytical
