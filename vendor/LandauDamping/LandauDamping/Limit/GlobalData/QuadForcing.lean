import LandauDamping.Limit.GlobalData.QuadGevrey
import LandauDamping.Limit.GlobalData.QuadPairingSameExponent

/-!
# P22 moment-cancellation Layer E, part 5 — `Limit.RegQuadLicence` discharged

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §7, item E5; the register entry
`MATH-P22-quad-pairing-licences`.)

`Limit.re_coeffPairing_regQuadMoment_decomp` — `eq:P08-decomp` on the coefficient carrier, the
declaration that closed `MATH-P22-moment-cancellation` by exit (a) — is proved under the five-field
bundle `Limit.RegQuadLicence`, whose only inhabitant was a **vanishing field coefficient**
(`Limit.regQuadLicence_of_field_eq_zero`). This module inhabits it at a genuinely nonzero field.

## What the discharge costs

Three inputs, and no more:

1. a **polynomial order-`0`** envelope on the whole data family, `EnvBound 0 (Sb β) (a β)` —
   which is what gives every `Limit.sepsMoment ε a β` a Gevrey envelope at *every* radius, by the
   landed `Limit.gevBound_sepsMoment`;
2. fibrewise measurability of the data family;
3. `ass:P08-R`'s square-summability of the weighted density off the zero mode, and
   `MATH-P08-Wreal`'s conjugate symmetry of the field row.

Items 2 and 3 are standing hypotheses of the whole `Limit/Forcing/` chain, not new debt; item 3's
`hconj` is discharged by `Limit.fieldCoeff_conj` from the source-level facts.

⚠ **No Gevrey envelope on the raw family `a α` appears.** It used to (register entry
`MATH-MAIN-same-exponent`), and it was the last hypothesis on this path that reached the pinned
`Limit.exists_sobolevGevreyWeight_gevBound_exp_le` — the lemma that is false once the Gevrey
exponents agree. `hSplitO` pairs `a α` against an `S_ε`-regularized second slot, so by
`Limit.pairingSplit_gevreyMul_of_everyRadius` the entire decay can be charged to that slot and the
raw one needs only the sup bound item 1 already supplies.

## The radius bookkeeping, stated once

Everything derived from the data family is taken at Gevrey radius **`1`**, and the objects that
carry `Nonlinear.dtSymbol` are taken at radius `1` from an input at radius `2`
(`Limit.gevBound_bracket_mul`). No radius is optimized and none needs to be: `Limit.PairingSplit`
is a qualitative statement, and `Limit.gevBound_sepsMoment` makes every radius available for free.
The first slot `a α` keeps whatever radius its own envelope has, which is why
`pairingSplit_gevreyMul_of_gevBound` takes the two radii separately.

## Interval and regime

Every `d`, every `P`, every `ε > 0`, every real `t` — **no sign condition**, the shear horizon
being `T := |t|` — every potential with `ass:P00-potential` at `γ_W ≥ 1`, and the truncated
multi-index range `MultiIndex.multiIndexLeDeg d ⌊P.m⌋` that `Limit.RegQuadLicence` itself uses.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `prop:P08-decomp` — the analytic side
conditions of its five rewriting steps. No displayed equation corresponds to a declaration here.

## Main declarations

* `regQuadLicence_of_gevBound` -- all five fields of `Limit.RegQuadLicence`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The five fields -/

/-- **`Limit.RegQuadLicence` at a Gevrey-bounded moment family** — the licence bundle of
`eq:P08-decomp`, inhabited at a nonzero field.

The five fields split three ways. `hLeib` is `Π_ε`'s finite mode support alone. `hSplitO` is
`Limit.pairingSplit_gevreyMul_of_everyRadius` at the same Gevrey exponent `P.s`, charging all decay
to the regularized slot; `hSplitI` and `hSplitV` are `Limit.pairingSplit_gevreyMul_of_gevBound` at
the Gevrey envelopes of `Limit/GlobalData/QuadGevrey.lean`, both of whose slots are already
regularized. `hCancel` is `Limit.shearCancelLicence_of_gevBound`, i.e. P21's Bβ5 made usable.

Interval and regime: every `d`, `P`, `ε > 0`, real `t` — no sign condition — `ass:P00-potential`
with `0 < C_W` and `γ_W ≥ 1`, a polynomial order-`0` envelope on the whole family, fibrewise
measurability, `ass:P08-R` and `MATH-P08-Wreal`. **No Gevrey hypothesis on the raw family.**

Faithfulness: exact — the five fields are `Limit.re_coeffPairing_regQuadMoment_decomp`'s own
hypotheses, discharged rather than assumed. -/
theorem regQuadLicence_of_gevBound (P : LDParameters d) {ε C_W gamma : ℝ} (hε : 0 < ε)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    {Sb : (Fin d → ℕ) → ℝ} (henv : ∀ β : Fin d → ℕ, EnvBound 0 (Sb β) (a β))
    (hmeas : ∀ (β : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (a β k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hρ : Summable fun l : {l : LatticeVec d // l ≠ 0} =>
      densityWeighted P (Jeps ε (a 0)) t l.1 ^ 2)
    (hconj : ∀ (l : LatticeVec d) (j : Fin d),
      fieldCoeff ε W (a 0) t (-l) j = (starRingEnd ℂ) (fieldCoeff ε W (a 0) t l j)) :
    RegQuadLicence P ε W t a := by
  classical
  have hEsupp : ∀ l ∉ regModes (d := d) hε, ∀ j : Fin d, fieldCoeff ε W (a 0) t l j = 0 :=
    fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W (a 0) t hl j
  set w : (Fin d → ℕ) → MixedCoeffField d d := sepsMoment ε a with hwdef
  -- the smoothed family, at radius `1` and at radius `2`
  have hw1 : ∀ β : Fin d → ℕ,
      GevBound 1 P.sstar (gevSepsMomentEnv d ε 1 P.sstar β Sb) (w β) := fun β =>
    gevBound_sepsMoment_of_envZero P hε zero_le_one henv β
  have hw2 : ∀ β : Fin d → ℕ,
      GevBound (2 * 1) P.sstar (gevSepsMomentEnv d ε (2 * 1) P.sstar β Sb) (w β) := fun β =>
    gevBound_sepsMoment_of_envZero P hε (by norm_num) henv β
  have hwm : ∀ (β : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (w β k) (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun β k =>
    aestronglyMeasurable_sepsMoment_fibre ε a β k fun α' => hmeas α' k
  -- the smoothed family at **every** radius, at the single exponent `P.s`: what `hCancel` reads
  have hwEvery : ∀ β : Fin d → ℕ, GevBoundEveryRadius P.s (w β) := fun β =>
    gevBoundEveryRadius_sepsMoment P hε henv β
  -- the sheared Leibniz bracket, at radius `1`
  have hSD : ∀ β : Fin d → ℕ, GevBound 1 P.sstar
      (shearEnvGevConst d hε 1 P.sstar |t|
        * ((C_W * Sb 0)
          * ((1 + |t|) * polyGevAbsorbConst 1 1 P.sstar
              * gevSepsMomentEnv d ε (2 * 1) P.sstar β Sb
            + ∑ i : Fin d, (β i : ℝ)
                * gevSepsMomentEnv d ε 1 P.sstar (β - Pi.single i 1) Sb)))
      (shearDot t (fieldCoeff ε W (a 0) t) (dtMoment t w β)) := fun β =>
    gevBound_shearDot_dtMoment P hε zero_lt_one hCW hgam W hW t (henv 0) β (hw2 β)
      (fun i => hw1 (β - Pi.single i 1))
  have hSDm : ∀ (β : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (shearDot t (fieldCoeff ε W (a 0) t) (dtMoment t w β) k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun β k =>
    aestronglyMeasurable_shearDot_of_support t (regModes (d := d) hε)
      (fieldCoeff ε W (a 0) t) hEsupp (dtMoment t w β)
      (fun j k' => aestronglyMeasurable_dtMoment_fibre t w β j k'
        (hwm β k') (hwm (β - Pi.single j 1) k')) k
  refine
    { hLeib := ?_
      hSplitO := ?_
      hSplitI := ?_
      hSplitV := ?_
      hCancel := ?_ }
  · -- `hLeib`: finite mode support, both slots
    intro β _ k η
    refine ⟨?_, ?_⟩
    · refine summable_of_support_subset (regModes (d := d) hε) fun l hl => ?_
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hEsupp l hl j, zero_mul, zero_mul]
    · intro j
      refine summable_of_support_subset (regModes (d := d) hε) fun l hl => ?_
      rw [hEsupp l hl j, zero_mul, zero_mul]
  · -- `hSplitO`: the outer `S_ε` split, second slot.
    -- The raw slot `a α` contributes only its sup bound: all of the decay is charged to the
    -- `S_ε`-regularized second slot, which has an envelope at every radius at `P.s`.
    intro α _ γ _
    refine pairingSplit_gevreyMul_of_everyRadius P t (P.sigma + 1)
      (fun k η => (henv α).norm_le le_rfl k η)
      (gevBoundEveryRadius_sepsMomentTerm P hε α γ
        (envBound_zero_of_gevBound zero_le_one (hSD (α - γ))))
      (hmeas α) fun k => ?_
    exact aestronglyMeasurable_sepsMomentTerm_fibre ε α γ
      (shearDot t (fieldCoeff ε W (a 0) t) (dtMoment t w (α - γ))) k (hSDm (α - γ) k)
  · -- `hSplitI`: the inner `S_ε` split, first slot
    intro α _ γ _
    refine pairingSplit_gevreyMul_of_gevBound P t (P.sigma + 1) zero_lt_one zero_lt_one
      (gevBound_sepsMomentTerm_of_gevBound P hε zero_le_one le_rfl α γ
        (gevBound_zero_of_envBound_zero (s := P.sstar) (henv (α - γ))))
      (hSD α) (fun k => ?_) (hSDm α)
    exact aestronglyMeasurable_sepsMomentTerm_fibre ε α γ (a (α - γ)) k (hmeas (α - γ) k)
  · -- `hSplitV`: the `1 + d` Leibniz split, second slot
    intro α _
    refine ⟨?_, ?_⟩
    · refine pairingSplit_gevreyMul_of_gevBound P t (P.sigma + 1) zero_lt_one zero_lt_one
        (hw1 α)
        (gevBound_shearMulCoeff_dtSymbol P hε zero_lt_one hCW hgam W hW t (henv 0) (hw2 α))
        (hwm α) fun k => ?_
      refine aestronglyMeasurable_shearMulCoeff_of_support t (regModes (d := d) hε)
        (fieldCoeff ε W (a 0) t) hEsupp
        (fun k' η' j => Nonlinear.dtSymbol t k' η' j)
        (fun k' j => (measurable_dtSymbol_fibre t k' j).aestronglyMeasurable) (w α)
        (hwm α) k
    · intro j
      refine pairingSplit_gevreyMul_of_gevBound P t (P.sigma + 1) zero_lt_one zero_lt_one
        (hw1 α)
        (gevBound_momentDropTerm P hε zero_le_one hCW hgam W hW t (henv 0) α j
          (hw1 (α - Pi.single j 1)))
        (hwm α) fun k => ?_
      rw [momentDropTerm]
      exact aestronglyMeasurable_shearMulCoeff_of_support t (regModes (d := d) hε)
        (fieldCoeff ε W (a 0) t) hEsupp
        (fun _ _ j' => if j' = j then ((α j : ℕ) : ℂ) else 0)
        (fun _ _ => aestronglyMeasurable_const) (w (α - Pi.single j 1))
        (hwm (α - Pi.single j 1)) k
  · -- `hCancel`: P21's Bβ5
    intro α _
    exact shearCancelLicence_of_gevBound P hε hCW.le (le_trans zero_le_one hgam) W hW t (a 0)
      hρ hconj (hwEvery α) (hwm α)

end

end Limit

end LandauDamping
