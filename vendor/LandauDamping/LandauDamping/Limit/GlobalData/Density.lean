import LandauDamping.Limit.GlobalData.QuadEnvelope

/-!
# P23 Layer G item G4 — `ass:P08-R` is free at the regularized density

(Blueprint `_formalization/p23_globaldata_assembly.blueprint.md` §4, Layer G.)

Every declaration of `LandauDamping/Limit/Forcing/` and `LandauDamping/Limit/GlobalData/` that
touches the field carries

    hρ : Summable fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P b t l.1 ^ 2

as a hypothesis — `ass:P08-R`'s square-summability of the weighted density off the zero mode — and
until this module **no declaration in either repository produced one**. It is a binder in thirteen
places and a conclusion in none.

## Why it is free, at the density the consumers actually use

After GATE P22-B the consumers state it at the **regularized** density `b := Jeps ε a`, and

    Jeps ε a k η = (Π_ε(k) : ℂ) · ∫ θ_ε(η − ξ)·â(k, ξ) dξ

(`FieldTrace.Jeps_apply`) carries the cutoff `Π_ε` as an **outer** factor. `Π_ε(k) = 0` as soon as
`‖k‖ > ε⁻¹`, so `Limit.bareTrace (Jeps ε a) t l = 0` off the finite set `Limit.regModes`, hence so
does `Limit.densityWeighted P (Jeps ε a) t l`. A family supported in a `Finset` is summable, with
**no** hypothesis on the datum, on the potential, on the time or on `P`.

This is the mechanism `Limit/Existence/FiniteMode.lean` already exploits for `ShearSummable` and
`Limit/GlobalData/QuadEnvelope.lean` for the two shear objects, applied one layer up — to the
density rather than to the field row.

## What this does **not** say

`ass:P08-R` at the **bare** density `b` is not free and is not proved here: `Limit.bareTrace b t l`
has no finite mode support, and the summability is then a genuine hypothesis on the datum. The
statement below is deliberately narrow — it is about `Limit.Jeps ε b` and nothing else — and the
`alignment:` row records that narrowing.

## Interval and regime

Every `d`, every `ε > 0`, every datum, every real `t` — **no sign condition**, no potential, no
solution, no multi-index.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `ass:P08-R`.

## Main theorems

* `bareTrace_Jeps_eq_zero_of_not_mem_regModes` -- the regularized trace's finite mode support.
* `summable_densityWeighted_Jeps` -- `ass:P08-R`, unconditionally, at the regularized density.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-- **The regularized density trace has finite mode support.**

`Limit.Jeps` carries the cutoff `Π_ε` as an outer factor (`FieldTrace.Jeps_apply`), so the bare
trace of the regularized datum vanishes at every mode outside `Limit.regModes`.

Regime: every `d`, every `ε > 0`, every datum, every real `t`, every mode off the support.
Faithfulness: exact (helper; no source label). -/
theorem bareTrace_Jeps_eq_zero_of_not_mem_regModes {ε : ℝ} (hε : 0 < ε)
    (b : MixedCoeffField d d) (t : ℝ) {l : LatticeVec d}
    (hl : l ∉ regModes (d := d) hε) : bareTrace (Jeps ε b) t l = 0 := by
  have hz : Pieps ε l = 0 := by
    by_contra hne
    exact hl ((mem_regModes_iff hε l).mpr hne)
  have hfun : bareTrace (Jeps ε b) t l
      = Jeps ε b l (t • latticeToEuclidean l) := rfl
  rw [hfun, Jeps_apply, hz]
  simp

/-- **`ass:P08-R` at the regularized density, with no hypothesis at all.**

    ∑_{ℓ ≠ 0} (Ψ_{σ,λ(t),s}(ℓ, tℓ)·‖ρ̂_ε(t, ℓ)‖)² < ∞ .

The summand vanishes off the finite set `Limit.regModes`, by
`bareTrace_Jeps_eq_zero_of_not_mem_regModes`, so `summable_of_ne_finset_zero` applies at the
`Finset.subtype` of that set. **Nothing is assumed about the datum**: the whole content is
`Π_ε`'s finite support, which `FieldTrace.finite_support_Pieps` proves unconditionally.

Regime: every `d`, every `P`, every `ε > 0`, every datum, every real `t` — no sign condition.

Faithfulness: **weaker** — this is `ass:P08-R` at the `J_ε`-regularized density only. At the bare
density the mode support is infinite and the summability is a genuine assumption on the datum,
which this theorem does not supply and does not claim to. -/
theorem summable_densityWeighted_Jeps (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    (b : MixedCoeffField d d) (t : ℝ) :
    Summable fun l : {l : LatticeVec d // l ≠ 0} =>
      densityWeighted P (Jeps ε b) t l.1 ^ 2 := by
  classical
  refine summable_of_ne_finset_zero
    (s := Finset.subtype (fun l : LatticeVec d => l ≠ 0) (regModes (d := d) hε)) ?_
  intro i hi
  have hnot : (i : LatticeVec d) ∉ regModes (d := d) hε := fun hmem =>
    hi (Finset.mem_subtype.mpr hmem)
  rw [densityWeighted, bareTrace_Jeps_eq_zero_of_not_mem_regModes hε b t hnot]
  simp

end

end Limit

end LandauDamping
