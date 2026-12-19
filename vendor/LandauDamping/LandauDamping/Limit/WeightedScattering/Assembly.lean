import LandauDamping.Limit.WeightedScattering.Rate
import LandauDamping.Limit.WeightedScattering.Inherit

/-!
# R6 — the weighted scattering statement at a `ScatteringData` bundle

This module composes the four stages into one theorem:

1. `Limit.scattering` — the landed unweighted convergence, plus the two `Lp` clauses R6 added to
   it (`MemLp (f_∞ α) 2` and the `ℝ≥0∞` reading of the convergence);
2. `Limit.gevreyNormBAt_le_of_tendsto_eLpNorm` (`Inherit.lean`) — the scattering profile
   **inherits** the uniform Gevrey bound at the fixed radius `λ_∞`, by lower semicontinuity of
   `weightedCoeffSq` along an a.e.-convergent subsequence;
3. `Limit.xscatGevNorm_le_interp` (`Interp.lean`) — the radius-gap split at that bundle;
4. `Limit.xscatGevNorm_tendsto_zero` / `Limit.xscatGevNorm_le_rate_of_decay` (`Rate.lean`) — the
   split spent against `⟨t⟩^s`.

## What is unconditional and what is not

The **topology upgrade is unconditional**: `weighted_scattering` exhibits a profile `f_∞` and
proves convergence to it in `cleanLD.tex`'s Gevrey-weighted norm `xscatGevNorm P.lam2 P.s`, from
the `ScatteringData` bundle alone. That is a strict strengthening of `Limit.scattering`, whose
conclusion is in the unweighted `X_scat`.

The **printed rate is conditional here**, and its one missing input is isolated in the final
clause as the explicit hypothesis `hdecay`: the *unweighted* difference must already decay like
`e^{−g⟨t⟩^s}` at `g = scatDecayRate P`. `Rate.lean`'s docstring explains why no choice of split
radius can manufacture that decay (`⟨t⟩` does not occur in the mixed bracket `⟨k,η⟩`).

**`hdecay` was discharged on 2026-09-05**, in `WeightedScattering/PuncturedField.lean` and
`WeightedScattering/Decay.lean`, and `WeightedScattering/Close.lean` assembles the result:
`Limit.weighted_scattering_stretched` is unconditional at the exponent `λ_∞ − λ₂`, and
`Limit.weighted_scattering_rate` is the source's printed exponent `(λ₁−λ₂)/10` under the
radius-budget inequality `λ₁ + 9λ₂ ≤ 10λ_∞`. This module is kept as the bundle-level statement
with `hdecay` explicit — it is the one place the *shape* of that input is visible — and its
statement is unchanged. Register entry
`_formalization/deferrals.yaml#MATH-R6-unweighted-decay` is narrowed to the radius budget.

## Faithfulness

`weighted_scattering`'s third clause is **weaker** than `cleanLD.tex`'s scattering display: the
source asserts the rate `Ce^{−(λ₁−λ₂)⟨t⟩^s/10}` unconditionally, and this clause asserts only
convergence. The fourth clause is the source's display *verbatim in its exponent*, under the added
hypothesis `hdecay`. Both departures are disclosed here and in the module pages.

## Interval and regime

Every `t ≥ 0`, at any `ScatteringData` bundle. Cutoff `N_scat` with the bundle's standing
`hNscat : N_scat + 1 ≤ ⌊m⌋`; radius hierarchy `0 < λ₂ < λ_∞ < λ₁` from `ass:P01-params`, and
nothing more.

## Source

`cleanLD.tex` `thm:MV` (`:142-153`), scattering clause;
`_formalization/main_theorem_repairs_handoff.md` §R6; `_formalization/r6_scoping.md`.

## Main theorem

* `Limit.weighted_scattering` — the four clauses above, at a `ScatteringData` bundle.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open PeriodicBox

open scoped ENNReal

variable {d : ℕ} {P : LDParameters d} {W : LatticeVec d → ℂ}
variable {C_W gamma : ℝ} {Nscat mrange qtr : ℕ} {KRho KEner eps0 CDuh : ℝ}

/-- **The scattering profile inherits the uniform Gevrey bound at the fixed radius `λ_∞`.**

`Inherit.lean`'s lower semicontinuity, run along the integer times `t = n`. Two outputs: the
`ℝ≥0∞` finiteness that every downstream split needs, and the real bound itself. -/
theorem gevreyNormBAt_lamInf_le_of_scattering
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {finf : (Fin d → ℕ) → CoeffIndex d d → ℂ}
    (hmemInf : ∀ α, MemLp (finf α) 2 (coeffMeasure d d))
    (hconvE : ∀ α ∈ multiIndexLeDeg d Nscat,
      Filter.Tendsto
        (fun t => eLpNorm (mixedCoeffUncurry (SD.f t α) - finf α) 2 (coeffMeasure d d))
        Filter.atTop (nhds 0))
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d Nscat) :
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s) (finf α)
        ≤ ENNReal.ofReal ((2 * KEner * eps0) ^ 2)
      ∧ gevreyNormBAt P P.lamInf (finf α) ≤ 2 * KEner * eps0 := by
  have hM : (0 : ℝ) ≤ 2 * KEner * eps0 := by
    have h1 : (0 : ℝ) ≤ KEner := SD.hKEner
    have h2 : (0 : ℝ) ≤ eps0 := SD.heps0
    positivity
  -- restrict the continuous-time convergence to the integers
  have hnat : Filter.Tendsto
      (fun n : ℕ => eLpNorm (mixedCoeffUncurry (SD.f (n : ℝ) α) - finf α) 2 (coeffMeasure d d))
      Filter.atTop (nhds 0) :=
    (hconvE α hα).comp tendsto_natCast_atTop_atTop
  refine gevreyNormBAt_le_of_tendsto_eLpNorm P P.lamInf hM
    (fun n => SD.hmeas (n : ℝ) α) (hmemInf α).aestronglyMeasurable hnat
    (fun n => scatteringData_gev_lamInf_ne_top SD (n : ℝ) α) (fun n => ?_)
  exact gevreyNormBAt_lamInf_le SD (Nat.cast_nonneg n) hα

/-- **R6 at a `ScatteringData` bundle.**

There is a scattering profile `f_∞` such that

* every moment of `f_∞` is in `L²`;
* `f_∞` inherits the uniform Gevrey bound of `eq:P15-limit-bounds` at the fixed radius `λ_∞`;
* `f(t) → f_∞` in `cleanLD.tex`'s **Gevrey-weighted** scattering norm `xscatGevNorm λ₂ s`
  — unconditionally; and
* if the *unweighted* difference decays at rate `scatDecayRate P`, then the weighted difference
  obeys the source's printed display with the exact exponent `(λ₁−λ₂)/10`.

Faithfulness: **weaker** — the source states the printed rate unconditionally, whereas the rate
clause here carries the hypothesis `hdecay` on the unweighted difference; the unconditional
clause gives convergence only. See the module docstring. -/
theorem weighted_scattering (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh) :
    ∃ finf : (Fin d → ℕ) → CoeffIndex d d → ℂ,
      (∀ α, MemLp (finf α) 2 (coeffMeasure d d))
      ∧ (∀ α ∈ multiIndexLeDeg d Nscat,
          gevreyNormBAt P P.lamInf (finf α) ≤ 2 * KEner * eps0)
      ∧ Filter.Tendsto
          (fun t =>
            xscatGevNorm P.lam2 P.s Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α))
          Filter.atTop (nhds 0)
      ∧ ∀ Cd : ℝ,
          (∀ t : ℝ, 0 ≤ t →
            xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
              ≤ Cd * eps0 * Real.exp (-(scatDecayRate P * jbr t ^ P.s))) →
          ∀ t : ℝ, 0 ≤ t →
            xscatGevNorm P.lam2 P.s Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
              ≤ (Cd + (multiIndexLeDeg d Nscat).card * (4 * KEner)) * eps0
                  * Real.exp (-(scatRate P * jbr t ^ P.s)) := by
  classical
  obtain ⟨Cscat, finf, hC0, hquant, htend, hmemInf, hconvE⟩ := scattering SD
  have hinherit := fun (α : Fin d → ℕ) (hα : α ∈ multiIndexLeDeg d Nscat) =>
    gevreyNormBAt_lamInf_le_of_scattering SD hmemInf hconvE hα
  have hgevInfFin : ∀ α ∈ multiIndexLeDeg d Nscat,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s) (finf α) ≠ ⊤ := by
    intro α hα
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hinherit α hα).1
  have hgevInf : ∀ α ∈ multiIndexLeDeg d Nscat,
      gevreyNormBAt P P.lamInf (finf α) ≤ 2 * KEner * eps0 :=
    fun α hα => (hinherit α hα).2
  refine ⟨finf, hmemInf, hgevInf, ?_, ?_⟩
  · exact xscatGevNorm_tendsto_zero SD hmemInf hgevInfFin hgevInf htend
  · intro Cd hdecay
    exact xscatGevNorm_le_rate_of_decay SD hmemInf hgevInfFin hgevInf hdecay

end Limit

end LandauDamping
