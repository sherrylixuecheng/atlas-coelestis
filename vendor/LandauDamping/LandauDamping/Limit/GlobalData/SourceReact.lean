import LandauDamping.Limit.GlobalData.VoltEqn

/-!
# P23 Layer I item I4 — `GlobalData13.hTHLmeas` and `hTnlmeas`

Blueprint item I4 of `_formalization/p23_globaldata_assembly.blueprint.md` §4. One idea: the two
reaction terms

    T_HL(t,k), T_nl(t,k) = −∫_{(0,t]} ∫_{ℝ^d} Θ_ε(tk − ξ)·r(k,ξ)·∑_{ℓ≠0} 1_R·(ℓ-summand) dξ dτ

are **measurable, not continuous**, in `t`, and the proof is joint measurability of the integrand
plus two Fubini-flavoured measurability steps — no dominated convergence anywhere.

## ⚠ Why measurability and not continuity

The region indicator `Density.indHL` is the indicator of the *open* set `Density.HLregion`, so it
is measurable in `(τ, ξ)` and **not continuous**: as `τ` crosses the region boundary the integrand
jumps. Continuity of `T_HL` in `t` would therefore have to come from a dominated-convergence
argument through the jump, and the natural majorant does not see the boundary at all. Since
`GlobalData13.hTHLmeas` (P13 H18) and `hTnlmeas` (P13 H19) ask only for measurability, this module
proves exactly that — item I2's generalization of
`Limit.integrable_thetaepsHeat_shift_mul`/`Limit.integrable_prod_thetaepsHeat_mul` from
`Continuous` to `Measurable` was made for the same reason and on the same integrand.

## The three steps

Both `t`-slots move — the heat kernel's centre `t·k` **and** the upper limit of the `τ`-window — so
the argument is run on the product and never fixes one of them:

1. `Limit.measurable_flatNlSum` (P23 item I2) makes `(τ, ξ) ↦ r(k,ξ)·∑_{ℓ≠0} c(τ,ξ,ℓ)·(ℓ-summand)`
   jointly measurable at any jointly measurable contraction `c`, by turning the lattice `tsum` into
   a `Finset.sum` over `Limit.regModes`;
2. multiplying by the jointly continuous `Θ_ε(t·k − ξ)` and integrating out `ξ` keeps joint
   measurability in `(t, τ)` — `MeasureTheory.StronglyMeasurable.integral_prod_right'`;
3. `Limit.measurable_setIntegral_Ioc_zero` turns the moving window `(0,t]` into a fixed integral
   against an indicator of the measurable set `{(t,τ) | 0 < τ ≤ t}` and applies step 2's lemma
   once more.

Step 3 is stated separately because items I5 and I6 use it at two other integrands.

## Interval and regime

Every real `t`, every mode `k`; `0 < ε`, `q₀ > d`, at a coefficient family carrying the pointwise
envelope `Limit.EnvBound q₀ (Sb s) (b s)` with a window-bounded budget (`hSloc`, P23 item G2′) and
jointly continuous fibres (`hcont`, P23 item H1). No positivity of `t` is used, and no bound on the
potential: this module estimates nothing.

## Source

`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, `thm:P13-main` H18/H19 — the
per-mode time-measurability of the two reaction terms. The terms themselves are `eq:P13-THL` and
`eq:P13-Hnl`'s complementary region, landed as `Density.THL` and `Density.Tnl`.

## Main theorems

* `measurable_setIntegral_Ioc_zero` — a jointly measurable integrand over the moving window `(0,t]`
  is measurable in `t`.
* `measurable_reactionTerm` — the shared engine, at any jointly measurable coefficient family.
* `measurable_THL_Tnl_of_solution` — **I4**, `GlobalData13.hTHLmeas` and `hTnlmeas`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The moving window -/

/-- **A jointly measurable integrand, integrated over the moving window `(0, t]`, is measurable in
`t`.**

The window is folded into the integrand as the indicator of
`{(t,τ) | 0 < τ ∧ τ ≤ t}` — a measurable subset of `ℝ × ℝ`, being an intersection of a strict and a
non-strict inequality between two coordinate projections — after which
`MeasureTheory.StronglyMeasurable.integral_prod_right'` applies to a *fixed* measure.

⚠ No integrability is assumed and none is needed: the Bochner integral of a non-integrable function
is `0`, and the cited lemma is stated without any integrability hypothesis.

Faithfulness: exact (a measure-theoretic engine; no source label). It is general-purpose — see the
register entry `PROM-P23-window-measurability`. -/
theorem measurable_setIntegral_Ioc_zero {F : ℝ × ℝ → ℂ} (hF : Measurable F) :
    Measurable fun t : ℝ => ∫ tau in Set.Ioc (0 : ℝ) t, F (t, tau) := by
  classical
  have hset : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) q.1} := by
    have h1 : MeasurableSet {q : ℝ × ℝ | (0 : ℝ) < q.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h2 : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hinter : {q : ℝ × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) q.1}
        = {q : ℝ × ℝ | (0 : ℝ) < q.2} ∩ {q : ℝ × ℝ | q.2 ≤ q.1} := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_Ioc, Set.mem_inter_iff]
    rw [hinter]
    exact h1.inter h2
  have hG : Measurable
      (Set.indicator {q : ℝ × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) q.1} F) := hF.indicator hset
  have heq : (fun t : ℝ => ∫ tau in Set.Ioc (0 : ℝ) t, F (t, tau))
      = fun t : ℝ => ∫ tau : ℝ,
          Set.indicator {q : ℝ × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) q.1} F (t, tau) := by
    funext t
    rw [← integral_indicator (measurableSet_Ioc (a := (0 : ℝ)) (b := t))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun tau => ?_)
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  rw [heq]
  exact (hG.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

/-! ## The shared reaction engine -/

/-- **The flat reaction integrand, integrated in `ξ` and over the moving `τ`-window, is measurable
in `t`** — at **any** jointly measurable coefficient family `c`.

Item I4 instantiates it twice, at `Density.indHL` and at `Density.indNotHL`; nothing about the `HL`
geometry is used here, exactly as in `Limit.split_integrability_of_solution`.

Faithfulness: exact (an engine; no source label). -/
theorem measurable_reactionTerm {ε q0 : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (W : LatticeVec d → ℂ) {b : ℝ → MixedCoeffField d d} {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (b s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 m p.2)
    (k : LatticeVec d)
    (c : ℝ → EuclideanSpace ℝ (Fin d) → {l : LatticeVec d // l ≠ 0} → ℂ)
    (hcmeas : ∀ l : {l : LatticeVec d // l ≠ 0},
      Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) => c p.1 p.2 l) :
    Measurable fun t : ℝ => ∫ tau in Set.Ioc (0 : ℝ) t,
      ∫ xi : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε (t • latticeToEuclidean k - xi) : ℂ)
          * ((Pieps ε k * sepsSymbol ε k xi : ℝ) : ℂ)
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              c tau xi l
                * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b tau k xi l := by
  classical
  -- step 1: the `Θ`-free part, jointly measurable in `(τ, ξ)`
  have hflat := measurable_flatNlSum hε hd W henv hSloc hcont k c hcmeas
  -- step 2: multiply by the heat kernel and integrate out `ξ`
  have hpair : Measurable fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) =>
      ((z.1.2, z.2) : ℝ × EuclideanSpace ℝ (Fin d)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hker : Measurable fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) =>
      ((thetaepsHeat ε (z.1.1 • latticeToEuclidean (d := d) k - z.2) : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_thetaepsHeat_comp ε
      (((continuous_fst.comp continuous_fst).smul continuous_const).sub
        continuous_snd))).measurable
  -- ⚠ no type ascription from here on: `Limit.split_integrability_of_solution`'s measured warning
  -- is that unifying an ascribed `Measurable` statement against these terms unfolds
  -- `Density.nlSummand` through its `tsum` and does not terminate.
  have hprod := hker.mul (hflat.comp hpair)
  have hinner := (hprod.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).measurable
  -- step 3: the moving window, after reassociating the integrand
  have hwin := measurable_setIntegral_Ioc_zero hinner
  simp only [mul_assoc]
  exact hwin

/-! ## I4 -/

/-- **P23 item I4 — `GlobalData13.hTHLmeas` (P13 H18) and `hTnlmeas` (P13 H19)** at the flat
pinning `r(k,ξ) = Π_ε(k)·σ_ε(k,ξ)`, the density at the solution's own trace and the moment family
at the solution's order-`0` field.

Both conjuncts are one instance of `Limit.measurable_reactionTerm`, at the two complementary region
indicators; their measurability in `(τ, ξ)` is `Limit.measurable_indHL_prod` and
`Limit.measurable_indNotHL_prod` (P23 item I2), which is where the openness of `Density.HLregion`
is spent.

Interval and regime: every real `t`, every mode; `0 < ε`, `q₀ > d`, the solution-shaped envelope
package. Faithfulness: exact — the two statements are the `GlobalData13` fields verbatim at the
§3 pinnings. -/
theorem measurable_THL_Tnl_of_solution (P : LDParameters d) {ε q0 : ℝ} (hε : 0 < ε)
    (hd : (d : ℝ) < q0) (W : LatticeVec d → ℂ) {b : ℝ → MixedCoeffField d d} {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (b s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 m p.2)
    (k : LatticeVec d) :
    (Measurable fun t : ℝ => Density.THL P ε W
        (fun tau k' => densityTrace ε (b tau) tau k') b
        (fun k' xi => ((Pieps ε k' * sepsSymbol ε k' xi : ℝ) : ℂ)) t k)
      ∧ (Measurable fun t : ℝ => Density.Tnl P ε W
        (fun tau k' => densityTrace ε (b tau) tau k') b
        (fun k' xi => ((Pieps ε k' * sepsSymbol ε k' xi : ℝ) : ℂ)) t k) := by
  classical
  refine ⟨?_, ?_⟩
  · have hHL := measurable_reactionTerm hε hd W henv hSloc hcont k
      (fun tau xi l => Density.indHL k l.1 tau xi)
      (fun l => measurable_indHL_prod k l.1)
    simp only [Density.THL_eq_indHL]
    exact hHL.neg
  · have hNL := measurable_reactionTerm hε hd W henv hSloc hcont k
      (fun tau xi l => Density.indNotHL k l.1 tau xi)
      (fun l => measurable_indNotHL_prod k l.1)
    simp only [Density.Tnl]
    exact hNL.neg

end

end Limit

end LandauDamping
