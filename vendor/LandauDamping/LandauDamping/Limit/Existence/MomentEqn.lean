import LandauDamping.Limit.Existence.HiLimit

/-!
# P20b Layer I7 — `eq:reg-profile` at every truncated `α`, and the headline

Blueprint items 35–38. The graded fixed-point identity, the two-sided `HasDerivAt` it yields at
**every** multi-index, and the assembly of a `Limit.RegProfileSolutionOn` whose `heqn` field is no
longer restricted to `α = 0`.

## What closes here

`Limit/Existence/SolutionOn.lean`'s module docstring lists exactly one open field of the local
solution concept at the constructed family: *`heqn` at `α ≠ 0`*, recorded as
`DEC-P20-moment-construction`. `Limit.momentOf_picardLimitZero_hasDerivAt` supplies it, at every
multi-index — not merely at the truncated ones the structure asks for.

## Two shapes the assembly forces, both disclosed

**(i) The time argument is clamped to the window.** `RegProfileSolutionOn.hvel` and `.hmeas` are
quantified over **every real** `t`, while the constructed field `Limit.picardLimitZero` is a
`Filter.limUnder` whose value outside the window `[t0 − r, t0 + r]` is Mathlib's junk limit of a
sequence that need not converge — nothing about it is measurable. The blueprint's item 37 sets
`a := momentOf (picardLimitZero …)` outright; **that does not satisfy `hmeas`**, and this is a
defect of the item as written, of the same species as item 17's `hzero`. The field landed here is

    a s := momentOf (picardLimitZero ε W f⁰ t0 f^in_0) (windowClamp t0 r s) ,

the constructed family read at the window's nearest point. On the window — hence on all of
`Set.Ico 0 T'` under `hcover`, and on a whole neighbourhood of each of its points — the clamp is the
identity, so `heqn` is unaffected (`HasDerivAt` is local); off the window the field is the constant
extension, which is measurable and satisfies the naming predicate because it is still a value of
`momentOf`. Nothing is weakened: the conclusion is *stronger* than the blueprint's item text on
`hvel`/`hmeas` and identical on `heqn`.

**(ii) The pinning conjunct is at `t0`, not at `0`.** As blueprint item 37 already records: at
`t0 ≠ 0` the constructed field's value at `0` is not the datum — the datum sits at `t0`
(`Limit.picardLimitZero_base_time`). The conjunct delivered is `D.a t0 = f^in`, which is item 34's
addendum, and at `t0 = 0` it is the original.

## Interval and regime

Every `d`, every graded setup, every horizon `T'` with `Set.Ico 0 T' ⊆ Set.Ioo (t0 − r) (t0 + r)`.
That covering hypothesis is GATE P20b-E's cost 2 and is not this development's invention:
`Existence/SolutionOn.lean` states it verbatim as what the caller must supply, because the solution
concept is anchored at time `0` by the source. It is satisfiable (`t0 = 0`, `0 < T' ≤ r`) and at
`(t0, r) = (0, T)` it reduces to `T' ≤ T`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile` / `def:P15-eqn`, and
`prop:P00-local` for the local existence statement.
`IntakeTex/P10_density_volterra_reduction_pedantic.tex`, `eq:P10-D-duhamel`, for item 35.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Clamping a time into the window -/

/-- The nearest point of the window `[t0 − r, t0 + r]`. Used only to extend the constructed field
off the window, where `Limit.picardLimitZero` is a junk limit; see the module docstring. -/
def windowClamp (t0 r s : ℝ) : ℝ := max (t0 - r) (min s (t0 + r))

theorem windowClamp_mem {t0 r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    windowClamp t0 r s ∈ Set.Icc (t0 - r) (t0 + r) := by
  constructor
  · exact le_max_left _ _
  · refine max_le (by linarith) (min_le_right _ _)

theorem windowClamp_eq_self {t0 r s : ℝ} (hs : s ∈ Set.Icc (t0 - r) (t0 + r)) :
    windowClamp t0 r s = s := by
  rw [windowClamp, min_eq_left hs.2, max_eq_right hs.1]

/-! ## Items 35 and 36 — the graded equation -/

section Graded

variable {ε q0 t0 r T C_W gamma S0 : ℝ} {Sf0 Sin : ℕ → ℝ} {W : LatticeVec d → ℂ}
  {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}

/-- **Blueprint item 35 — the graded Duhamel identity at the limit.**

Item 26 at `c := picardLimitZero` — legitimate because item 34 puts the limit in the graded class —
combined with the landed `Limit.picardLimitZero_duhamel`, which says the limit is a fixed point of
`Limit.duhamelMapZero` at every window time. `Limit.momentOf` sees a field only through its value at
the given time, so the fixed-point identity transfers to every moment.

Faithfulness: exact. -/
theorem momentOf_picardLimitZero_duhamel
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (β : Fin d → ℕ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t β k η
      = f_in β k η + ∫ s in t0..t,
          regProfileRhs ε W f0 s (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) s) β k η := by
  have hfix : duhamelMapZero ε W f0 t0 (f_in 0) (picardLimitZero ε W f0 t0 (f_in 0)) t
      = picardLimitZero ε W f0 t0 (f_in 0) t := by
    funext m ξ
    exact (picardLimitZero_duhamel P.hbase ht m ξ).symm
  have hmomeq : momentOf
        (duhamelMapZero ε W f0 t0 (f_in 0) (picardLimitZero ε W f0 t0 (f_in 0))) t β k η
      = momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t β k η := by
    rw [momentOf_apply, momentOf_apply, hfix]
  rw [← hmomeq]
  exact momentOf_duhamelMapZero P (regIterHi_picardLimitZero P) ht β k η

/-- **Blueprint item 36 — `eq:reg-profile` at every velocity moment, as a two-sided `HasDerivAt`.**

    ∂_t a_β(t, k, η) = R_ε[f⁰](t, a(t))_β (k, η) ,   t ∈ (t0 − r, t0 + r) ,

at **every** multi-index `β`, not only the truncated ones.
`intervalIntegral.integral_hasDerivAt_right` on item 35, with interval-integrability and
endpoint continuity from the order-`β` half of item 23's package —
`Limit.RegIterHi.intervalIntegrable_regProfileRhs_momentOf` and
`Limit.continuousOn_regProfileRhs_time`. This is `Limit.RegProfileSolutionOn.heqn`'s content, and it
is the single field `Limit/Existence/SolutionOn.lean` listed as open.

Faithfulness: exact — this is `eq:reg-profile`'s `β`-th moment equation, on the bounded two-sided
interval `(t0 − r, t0 + r)` rather than on `[0, ∞)`. -/
theorem momentOf_picardLimitZero_hasDerivAt
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) {t : ℝ}
    (ht : t ∈ Set.Ioo (t0 - r) (t0 + r)) (β : Fin d → ℕ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => momentOf (picardLimitZero ε W f0 t0 (f_in 0)) s β k η)
      (regProfileRhs ε W f0 t (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t) β k η) t := by
  have hlim := regIterHi_picardLimitZero P
  have htw : t ∈ Set.Icc (t0 - r) (t0 + r) := Set.Ioo_subset_Icc_self ht
  have hcontOn : ContinuousOn
      (fun s => regProfileRhs ε W f0 s
        (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) s) β k η)
      (Set.Icc (t0 - r) (t0 + r)) :=
    continuousOn_regProfileRhs_time P.hbase.hε P.hbase.hq0 W hlim P.hdata.hf0contAll β k η
  have hIcc : Set.Icc (t0 - r) (t0 + r) ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hIoo : Set.Ioo (t0 - r) (t0 + r) ∈ nhds t := Ioo_mem_nhds ht.1 ht.2
  have hcontAt : ContinuousAt
      (fun s => regProfileRhs ε W f0 s
        (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) s) β k η) t :=
    hcontOn.continuousAt hIcc
  have hint : IntervalIntegrable
      (fun s => regProfileRhs ε W f0 s
        (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) s) β k η) volume t0 t :=
    RegIterHi.intervalIntegrable_regProfileRhs_momentOf P.hbase.hε P.hbase.hq0 P.hbase.hr W
      hlim P.hdata.hf0contAll β k η htw
  have hmeas : StronglyMeasurableAtFilter
      (fun s => regProfileRhs ε W f0 s
        (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) s) β k η) (nhds t) volume :=
    ⟨Set.Ioo (t0 - r) (t0 + r), hIoo,
      (hcontOn.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
  have hFTC := intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hadd := hFTC.const_add (f_in β k η)
  refine hadd.congr_of_eventuallyEq ?_
  filter_upwards [hIoo] with u hu
  exact momentOf_picardLimitZero_duhamel P (Set.Ioo_subset_Icc_self hu) β k η

/-! ## Items 37 and 38 — the local solution bundle -/

/-- **Blueprint item 37 — a `Limit.RegProfileSolutionOn` from the graded construction, with `heqn`
at every truncated multi-index.**

All seven components of the bundle, at the constructed family: the two data `a`, `f0`; `hf0vel` from
`Limit.MomentData`; `hf0hom` from the caller (it is `Limit.EquilibriumClass.hf0hom`, which
`MomentData` does not carry); `hvel` free
(`Limit.isVelocityMomentFamilyOn_momentOf_picardLimitZero`); `hmeas` from the landed
`Limit.aestronglyMeasurable_momentOf_picardLimitZero`; and `heqn` from item
36, restricted to `Set.Ico 0 T'` through `hcover`. The pinning `D.a t0 = f^in` and the per-order
envelope come with it.

See the module docstring for the two shapes the assembly forces — the time clamp, and the pinning at
`t0` rather than at `0`.

Faithfulness: weaker: the solution is produced on the bounded interval `[0, T')` rather than on
`[0, ∞)`; the global interval needs the barrier of `MATH-P20-apriori-barrier` and the exhausting
family of `MATH-P20-basetime-picard`. -/
theorem exists_regProfileSolutionOn
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) (Pp : LDParameters d)
    (hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 α k η = 0)
    {T' : ℝ} (hcover : Set.Ico (0 : ℝ) T' ⊆ Set.Ioo (t0 - r) (t0 + r)) :
    ∃ D : RegProfileSolutionOn Pp ε W T',
      D.f0 = f0 ∧ D.a t0 = f_in
        ∧ ∀ t ∈ Set.Icc (0 : ℝ) T', ∀ β : Fin d → ℕ,
            EnvBound q0 (P.budget (∑ j, β j)) (D.a t β) := by
  classical
  have hr : (0 : ℝ) ≤ r := P.hbase.hr
  have hbasemem : t0 ∈ Set.Icc (t0 - r) (t0 + r) := base_mem_window hr
  refine ⟨{ a := fun s => momentOf (picardLimitZero ε W f0 t0 (f_in 0)) (windowClamp t0 r s)
            f0 := f0
            hf0vel := P.hdata.hf0vel
            hf0hom := hf0hom
            hvel := fun s => isVelocityMomentFamilyOn_momentOf_picardLimitZero
              (multiIndexLeDeg d (Nat.floor Pp.m)) ε W f0 t0 (f_in 0) (windowClamp t0 r s)
            hmeas := fun s α => aestronglyMeasurable_momentOf_picardLimitZero P.hbase
              (windowClamp_mem hr s) α
            heqn := ?_ }, rfl, ?_, ?_⟩
  · -- `heqn`: item 36, moved across the clamp by locality of `HasDerivAt`
    intro t ht α _ k η
    have htw : t ∈ Set.Ioo (t0 - r) (t0 + r) := hcover ht
    have hcl : windowClamp t0 r t = t :=
      windowClamp_eq_self (Set.Ioo_subset_Icc_self htw)
    have hIoo : Set.Ioo (t0 - r) (t0 + r) ∈ nhds t := Ioo_mem_nhds htw.1 htw.2
    have hderiv := momentOf_picardLimitZero_hasDerivAt P htw α k η
    have hclamp : HasDerivAt
        (fun s => momentOf (picardLimitZero ε W f0 t0 (f_in 0))
          (windowClamp t0 r s) α k η)
        (regProfileRhs ε W f0 t
          (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t) α k η) t := by
      refine hderiv.congr_of_eventuallyEq ?_
      filter_upwards [hIoo] with u hu
      rw [windowClamp_eq_self (Set.Ioo_subset_Icc_self hu)]
    have hval : regProfileRhs ε W f0 t
          (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t) α k η
        = -(regBg ε W t
              (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) (windowClamp t0 r t) 0)
              (gradVCoeff f0 α)) k η
          - regQuadMoment ε W t
              (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) (windowClamp t0 r t)) α k η := by
      rw [hcl]
      exact regProfileRhs_apply ε W f0 t
        (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t) α k η
    rw [← hval]
    exact hclamp
  · -- the pinning at the base time
    change momentOf (picardLimitZero ε W f0 t0 (f_in 0)) (windowClamp t0 r t0) = f_in
    rw [windowClamp_eq_self hbasemem]
    funext β
    exact momentOf_picardLimitZero_base_time P β
  · -- the per-order envelope
    intro t _ β
    exact envBound_momentOf_picardLimitZero P (windowClamp_mem hr t) β

/-- **Blueprint item 38 — the same, with the nondegeneracy conclusion `run_acceleration.md` §7
requires.**

An inhabitation claim ships with a nondegeneracy theorem or it closes nothing. The two conjuncts are
the landed `Limit.exists_regProfileRhsZeroSolution_nondegenerate`'s, at `c t0` rather than `c 0`
(the datum sits at the base time), read on the bundle's own zeroth moment: the constructed family is
nonzero wherever the datum is, and is not supported on the zero mode whenever the datum has a
nonzero mode. Both follow from the pinning `D.a t0 = f^in`.

Faithfulness: exact (a nondegeneracy statement; no source label). -/
theorem exists_regProfileSolutionOn_nondegenerate
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) (Pp : LDParameters d)
    (hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 α k η = 0)
    {T' : ℝ} (hcover : Set.Ico (0 : ℝ) T' ⊆ Set.Ioo (t0 - r) (t0 + r)) :
    ∃ D : RegProfileSolutionOn Pp ε W T',
      D.f0 = f0 ∧ D.a t0 = f_in
        ∧ (∀ t ∈ Set.Icc (0 : ℝ) T', ∀ β : Fin d → ℕ,
            EnvBound q0 (P.budget (∑ j, β j)) (D.a t β))
        ∧ (∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            f_in 0 k η ≠ 0 → D.a t0 0 k η ≠ 0)
        ∧ ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), k ≠ 0 → f_in 0 k η ≠ 0 →
            ¬ ∀ (m : LatticeVec d), m ≠ 0 → ∀ ξ : EuclideanSpace ℝ (Fin d),
              D.a t0 0 m ξ = 0 := by
  obtain ⟨D, hf0eq, hpin, henv⟩ := exists_regProfileSolutionOn P Pp hf0hom hcover
  refine ⟨D, hf0eq, hpin, henv, ?_, ?_⟩
  · intro k η hne
    rw [hpin]
    exact hne
  · intro k η hk hne hhom
    rw [hpin] at hhom
    exact hne (hhom k hk η)

end Graded

end

end Limit

end LandauDamping
