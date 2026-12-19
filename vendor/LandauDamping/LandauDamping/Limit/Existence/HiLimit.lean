import LandauDamping.Limit.Existence.HiContract

/-!
# P20b Layer I6 — the limit of the graded iteration

Blueprint items 31–34. The Picard limit's velocity fibres are `C^∞` at every window time, its
moments obey the same order-indexed budget as the iterates', and it therefore lies in the graded
class `Limit.RegIterHi`.

## Why the route runs through the series and not the sequence

Mathlib has no "uniform limit of smooth maps is smooth", and its `UniformLimitsDeriv` concludes
nothing above `HasFDerivAt`. So the limit is written as a **telescoping series**

    picardLimitZero t k = f^in_0 k + ∑'_i (a^{(i+1)}(t) k − a^{(i)}(t) k)

(item 31) and keystone 1, `CoordSobolev.contDiff_tsum_of_iteratedCoordDerivX_le`, converts item 30's
per-order geometric bound on the increments into `C^∞` of the sum (item 32). Item 30's ratio is the
**constant** `3/4`, so the majorant `u n i = Ŝ_δ(n)·(3/4)^i` is summable in the *iterate* index at
each fixed order — which is exactly, and only, what the keystone asks for.

## Risk R-A6, and how it is discharged

Item 33 needs more than smoothness: it needs the *value* of `∂_η^β` of the limit, in order to bound
it by the iterates' common budget. The blueprint flags (R-A6) that getting there from Mathlib's
`iteratedFDeriv_tsum_apply` needs the **evaluation** direction of the Fréchet/coordinate bridge, not
the norm direction. That is now landed once and for all, beside the keystone, as
`CoordSobolev.iteratedCoordDerivX_tsum_of_iteratedCoordDerivX_le` — the evaluation companion of the
keystone, under identical hypotheses. With it, item 33 is a telescoping identity plus
`le_of_tendsto'`, and no multilinear bookkeeping appears in this file at all.

## Interval and regime

Every `d`, every graded setup, every window time. No new smallness condition: the limit inherits the
iterates' budget verbatim, because the budget is already uniform in the iterate index.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile`; the limit is a
construct of the existence proof and carries no source label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Two chart helpers -/

/-- **Smoothness transports back across the chart.** The two spaces are the same vector space under
two norms, so this is one composition with the continuous linear equivalence
`CoordSobolev.toEuclid`. The forward direction is used everywhere; this reverse one is what
keystone 1 needs, since it is stated for maps out of `EuclideanSpace ℝ (Fin d)`.

Faithfulness: exact (helper). -/
theorem contDiff_of_contDiff_chart {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ ∞ (fun ζ : X d => f (xToEuclidean ζ))) : ContDiff ℝ ∞ f := by
  have h : ContDiff ℝ ∞
      ((fun ζ : X d => f (xToEuclidean ζ)) ∘ (CoordSobolev.toEuclid d).symm) :=
    hf.comp (CoordSobolev.toEuclid d).symm.toContinuousLinearMap.contDiff
  have hfun : ((fun ζ : X d => f (xToEuclidean ζ)) ∘ (CoordSobolev.toEuclid d).symm) = f := by
    funext ξ
    change f (xToEuclidean ((CoordSobolev.toEuclid d).symm ξ)) = f ξ
    rw [xToEuclidean_eq_toEuclid, ContinuousLinearEquiv.apply_symm_apply]
  rwa [hfun] at h

/-- **The coordinate multi-derivative of a velocity fibre is its moment, times the naming factor.**

`momentOf c t β k = (i^{|β|})⁻¹ · ∂_η^β (c t k)`, so this is that identity read backwards through
the chart (`Limit.euclidCoordDerivFamily_xToEuclidean`, `rfl`). It is what turns every statement
about `Limit.momentOf` into one about `CoordSobolev.iteratedCoordDerivX`, which is the form
keystone 1 and its evaluation companion consume.

Faithfulness: exact (helper). -/
theorem iteratedCoordDerivX_momentOf_chart (c : ℝ → MixedCoeffField d d) (t : ℝ)
    (β : Fin d → ℕ) (k : LatticeVec d) (ζ : X d) :
    CoordSobolev.iteratedCoordDerivX β (fun z : X d => c t k (xToEuclidean z)) ζ
      = Complex.I ^ (∑ i, β i) * momentOf c t β k (xToEuclidean ζ) := by
  have hI : (Complex.I ^ (∑ i, β i)) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  rw [momentOf_apply, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]
  exact (euclidCoordDerivFamily_xToEuclidean (fun ξ => c t k ξ) β ζ).symm

/-! ## The telescoping series -/

section Graded

variable {ε q0 t0 r T C_W gamma S0 : ℝ} {Sf0 Sin : ℕ → ℝ} {W : LatticeVec d → ℂ}
  {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}

/-- The increments of the graded Picard iteration are summable at each frequency, geometrically —
the landed order-`0` bound, which is all item 31 needs. -/
theorem summable_picardIterZero_diff
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (k : LatticeVec d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Summable fun i : ℕ => picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
      - picardIterZero ε W f0 t0 (f_in 0) i t k ξ := by
  refine Summable.of_norm_bounded
    (g := fun i : ℕ => P.hbase.ballConst * r * P.hbase.theta ^ i) ?_ ?_
  · exact (summable_geometric_of_lt_one P.hbase.theta_nonneg P.hbase.theta_lt_one).mul_left _
  · intro i
    have h := (picardIterZero_diff_env P.hbase i ht).norm_le P.hbase.hq0 k ξ
    exact h

/-- **Blueprint item 31 — the limit is the datum plus the telescoping series of the increments.**

At each frequency the partial sums are `a^{(n)} − a^{(0)}` (`Finset.sum_range_sub`), which converge
to `picardLimitZero − f^in_0` by the landed `Limit.tendsto_picardIterZero`; summability of the norms
(geometric, ratio `P.hbase.theta ≤ 1/2`) is what upgrades that `Tendsto` to Mathlib's `tsum`, which
is the form keystone 1 requires (risk R-A5).

Faithfulness: exact. -/
theorem tsum_picardIterZero_telescope
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (k : LatticeVec d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (∑' i : ℕ, (picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
        - picardIterZero ε W f0 t0 (f_in 0) i t k ξ))
      = picardLimitZero ε W f0 t0 (f_in 0) t k ξ - f_in 0 k ξ := by
  have hsum := summable_picardIterZero_diff P ht k ξ
  have hpartial : ∀ n : ℕ,
      (∑ i ∈ Finset.range n, (picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
          - picardIterZero ε W f0 t0 (f_in 0) i t k ξ))
        = picardIterZero ε W f0 t0 (f_in 0) n t k ξ - f_in 0 k ξ := fun n => by
    rw [Finset.sum_range_sub (fun i => picardIterZero ε W f0 t0 (f_in 0) i t k ξ) n]
    rfl
  have h1 : Filter.Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, (picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
        - picardIterZero ε W f0 t0 (f_in 0) i t k ξ)) Filter.atTop
      (nhds (∑' i : ℕ, (picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
        - picardIterZero ε W f0 t0 (f_in 0) i t k ξ))) :=
    hsum.hasSum.tendsto_sum_nat
  have h2 : Filter.Tendsto
      (fun n : ℕ => picardIterZero ε W f0 t0 (f_in 0) n t k ξ - f_in 0 k ξ) Filter.atTop
      (nhds (picardLimitZero ε W f0 t0 (f_in 0) t k ξ - f_in 0 k ξ)) :=
    (tendsto_picardIterZero P.hbase ht k ξ).sub tendsto_const_nhds
  refine tendsto_nhds_unique ?_ h2
  exact h1.congr hpartial

/-! ## The majorant package keystone 1 and its evaluation companion consume -/

/-- The increments' coordinate multi-derivatives, bounded by `Ŝ_δ(order)·(3/4)^i` — item 30 read
through `Limit.iteratedCoordDerivX_momentOf_chart` and `Limit.one_le_mixedBracket_rpow`.

Faithfulness: exact (helper). -/
theorem norm_iteratedCoordDerivX_picardIterZero_diff
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (k : LatticeVec d) (n i : ℕ) (β : Fin d → ℕ)
    (hβ : (∑ j, β j) = n) (x : X d) :
    ‖CoordSobolev.iteratedCoordDerivX β
        ((fun ξ : EuclideanSpace ℝ (Fin d) =>
          picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
            - picardIterZero ε W f0 t0 (f_in 0) i t k ξ)
          ∘ (CoordSobolev.toEuclid d).toContinuousLinearMap) x‖
      ≤ P.diffBudget n * (3 / 4 : ℝ) ^ i := by
  have hA : ContDiff ℝ ∞
      (fun z : X d => picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k (xToEuclidean z)) :=
    (picardIterZero_mem_classHi P (i + 1)).hsm t ht k
  have hB : ContDiff ℝ ∞
      (fun z : X d => picardIterZero ε W f0 t0 (f_in 0) i t k (xToEuclidean z)) :=
    (picardIterZero_mem_classHi P i).hsm t ht k
  have hval : CoordSobolev.iteratedCoordDerivX β
      ((fun ξ : EuclideanSpace ℝ (Fin d) =>
        picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
          - picardIterZero ε W f0 t0 (f_in 0) i t k ξ)
        ∘ (CoordSobolev.toEuclid d).toContinuousLinearMap) x
      = Complex.I ^ (∑ i, β i)
          * (momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) t β k (xToEuclidean x)
            - momentOf (picardIterZero ε W f0 t0 (f_in 0) i) t β k (xToEuclidean x)) := by
    have hfun : ((fun ξ : EuclideanSpace ℝ (Fin d) =>
          picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
            - picardIterZero ε W f0 t0 (f_in 0) i t k ξ)
        ∘ (CoordSobolev.toEuclid d).toContinuousLinearMap)
        = fun z : X d => picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k (xToEuclidean z)
            - picardIterZero ε W f0 t0 (f_in 0) i t k (xToEuclidean z) := rfl
    have hsub : CoordSobolev.iteratedCoordDerivX β
        (fun z : X d => picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k (xToEuclidean z)
          - picardIterZero ε W f0 t0 (f_in 0) i t k (xToEuclidean z)) x
        = CoordSobolev.iteratedCoordDerivX β
            (fun z : X d => picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k (xToEuclidean z)) x
          - CoordSobolev.iteratedCoordDerivX β
            (fun z : X d => picardIterZero ε W f0 t0 (f_in 0) i t k (xToEuclidean z)) x :=
      congrFun (iteratedCoordDerivX_sub_fun β hA hB) x
    rw [hfun, hsub, iteratedCoordDerivX_momentOf_chart,
      iteratedCoordDerivX_momentOf_chart, ← mul_sub]
  rw [hval, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, ← hβ]
  exact (envBound_momentOf_picardIterZero_diff P i ht β).norm_le P.hbase.hq0 k (xToEuclidean x)

/-- Every increment's fibre is `C^∞` on the velocity frequency, which is the form keystone 1 wants
(it is stated for maps out of `EuclideanSpace ℝ (Fin d)`). -/
theorem contDiff_picardIterZero_diff_euclid
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (k : LatticeVec d) (i : ℕ) :
    ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) =>
      picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
        - picardIterZero ε W f0 t0 (f_in 0) i t k ξ) := by
  refine contDiff_of_contDiff_chart ?_
  exact ((picardIterZero_mem_classHi P (i + 1)).hsm t ht k).sub
    ((picardIterZero_mem_classHi P i).hsm t ht k)

/-- The majorant is summable in the **iterate** index at each fixed order — the only summability
keystone 1 asks for, and what item 30's constant ratio delivers. -/
theorem summable_diffBudget_geometric
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) (n : ℕ) :
    Summable fun i : ℕ => P.diffBudget n * (3 / 4 : ℝ) ^ i :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-! ## Item 32 — the limit's fibres are smooth -/

/-- **Blueprint item 32 — the packet's headline analytic step.**

`ContDiff ℝ ∞` of the limit's velocity fibre, at every window time and every mode. The fibre is the
datum plus the telescoping series (item 31), and keystone 1 turns item 30's per-order geometric
bound into smoothness of the series. **This is the input `DEC-P20-moment-construction` identified
as missing**, and with it `Limit.RegIterHi`'s new field `hsm` closes at the limit.

Faithfulness: exact. -/
theorem contDiff_picardLimitZero_fibre
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (k : LatticeVec d) :
    ContDiff ℝ ∞
      (fun ζ : X d => picardLimitZero ε W f0 t0 (f_in 0) t k (xToEuclidean ζ)) := by
  have hser : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) =>
      ∑' i : ℕ, (picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
        - picardIterZero ε W f0 t0 (f_in 0) i t k ξ)) :=
    CoordSobolev.contDiff_tsum_of_iteratedCoordDerivX_le
      (fun i => contDiff_picardIterZero_diff_euclid P ht k i)
      (fun n => summable_diffBudget_geometric P n)
      (fun n i => mul_nonneg (P.diffBudget_nonneg n) (by positivity))
      (fun n i β hβ x => norm_iteratedCoordDerivX_picardIterZero_diff P ht k n i β hβ x)
  have hfun : (fun ζ : X d => picardLimitZero ε W f0 t0 (f_in 0) t k (xToEuclidean ζ))
      = fun ζ : X d => f_in 0 k (xToEuclidean ζ)
          + ∑' i : ℕ, (picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k (xToEuclidean ζ)
            - picardIterZero ε W f0 t0 (f_in 0) i t k (xToEuclidean ζ)) := by
    funext ζ
    rw [tsum_picardIterZero_telescope P ht k (xToEuclidean ζ)]
    ring
  rw [hfun]
  refine (P.hdata.hinsm k).add ?_
  exact hser.comp (CoordSobolev.toEuclid d).toContinuousLinearMap.contDiff

/-! ## Item 33 — the limit inherits the budget at every order -/

/-- **The limit's moments are the limit of the iterates' moments**, at every multi-index.

This is where risk R-A6 is spent, and it is one line of it: the evaluation companion of keystone 1,
`CoordSobolev.iteratedCoordDerivX_tsum_of_iteratedCoordDerivX_le`, moves `∂_η^β` through the
telescoping series, after which the partial sums telescope back to the iterates' moments.

Faithfulness: exact (helper). -/
theorem tendsto_momentOf_picardIterZero
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (β : Fin d → ℕ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto
      (fun n : ℕ => momentOf (picardIterZero ε W f0 t0 (f_in 0) n) t β k η) Filter.atTop
      (nhds (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t β k η)) := by
  have hI : (Complex.I ^ (∑ i, β i)) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  set ζ : X d := euclideanToX η with hζ
  have hchart : xToEuclidean ζ = η := xToEuclidean_euclideanToX η
  -- `∂_η^β` of the telescoping series, termwise
  have hinter := CoordSobolev.iteratedCoordDerivX_tsum_of_iteratedCoordDerivX_le
    (F := fun i : ℕ => fun ξ : EuclideanSpace ℝ (Fin d) =>
      picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
        - picardIterZero ε W f0 t0 (f_in 0) i t k ξ)
    (fun i => contDiff_picardIterZero_diff_euclid P ht k i)
    (u := fun n i => P.diffBudget n * (3 / 4 : ℝ) ^ i)
    (fun n => summable_diffBudget_geometric P n)
    (fun n i => mul_nonneg (P.diffBudget_nonneg n) (by positivity))
    (fun n i γ hγ x => norm_iteratedCoordDerivX_picardIterZero_diff P ht k n i γ hγ x) β ζ
  -- the termwise value of each summand's derivative
  have hterm : ∀ i : ℕ, CoordSobolev.iteratedCoordDerivX β
      ((fun ξ : EuclideanSpace ℝ (Fin d) =>
        picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
          - picardIterZero ε W f0 t0 (f_in 0) i t k ξ)
        ∘ (CoordSobolev.toEuclid d).toContinuousLinearMap) ζ
      = Complex.I ^ (∑ i, β i)
          * (momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) t β k η
            - momentOf (picardIterZero ε W f0 t0 (f_in 0) i) t β k η) := by
    intro i
    have hA : ContDiff ℝ ∞
        (fun z : X d => picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k (xToEuclidean z)) :=
      (picardIterZero_mem_classHi P (i + 1)).hsm t ht k
    have hB : ContDiff ℝ ∞
        (fun z : X d => picardIterZero ε W f0 t0 (f_in 0) i t k (xToEuclidean z)) :=
      (picardIterZero_mem_classHi P i).hsm t ht k
    have hfun : ((fun ξ : EuclideanSpace ℝ (Fin d) =>
          picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
            - picardIterZero ε W f0 t0 (f_in 0) i t k ξ)
        ∘ (CoordSobolev.toEuclid d).toContinuousLinearMap)
        = fun z : X d => picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k (xToEuclidean z)
            - picardIterZero ε W f0 t0 (f_in 0) i t k (xToEuclidean z) := rfl
    have hsub : CoordSobolev.iteratedCoordDerivX β
        (fun z : X d => picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k (xToEuclidean z)
          - picardIterZero ε W f0 t0 (f_in 0) i t k (xToEuclidean z)) ζ
        = CoordSobolev.iteratedCoordDerivX β
            (fun z : X d => picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k (xToEuclidean z)) ζ
          - CoordSobolev.iteratedCoordDerivX β
            (fun z : X d => picardIterZero ε W f0 t0 (f_in 0) i t k (xToEuclidean z)) ζ :=
      congrFun (iteratedCoordDerivX_sub_fun β hA hB) ζ
    rw [hfun, hsub, iteratedCoordDerivX_momentOf_chart,
      iteratedCoordDerivX_momentOf_chart, ← mul_sub, hchart]
  -- summability of the moment increments, from item 30
  have hsumM : Summable fun i : ℕ =>
      momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) t β k η
        - momentOf (picardIterZero ε W f0 t0 (f_in 0) i) t β k η := by
    refine Summable.of_norm_bounded
      (g := fun i : ℕ => P.diffBudget (∑ j, β j) * (3 / 4 : ℝ) ^ i)
      (summable_diffBudget_geometric P _) ?_
    intro i
    exact (envBound_momentOf_picardIterZero_diff P i ht β).norm_le P.hbase.hq0 k η
  -- the limit's moment, as the datum plus the summed increments
  have hlim : momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t β k η
      = f_in β k η + ∑' i : ℕ,
          (momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) t β k η
            - momentOf (picardIterZero ε W f0 t0 (f_in 0) i) t β k η) := by
    have hfun : (fun z : X d => picardLimitZero ε W f0 t0 (f_in 0) t k (xToEuclidean z))
        = fun z : X d => f_in 0 k (xToEuclidean z)
            + ((fun ξ : EuclideanSpace ℝ (Fin d) =>
                ∑' i : ℕ, (picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
                  - picardIterZero ε W f0 t0 (f_in 0) i t k ξ))
              ∘ (CoordSobolev.toEuclid d).toContinuousLinearMap) z := by
      funext z
      change picardLimitZero ε W f0 t0 (f_in 0) t k (xToEuclidean z)
        = f_in 0 k (xToEuclidean z)
          + ∑' i : ℕ, (picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k (xToEuclidean z)
            - picardIterZero ε W f0 t0 (f_in 0) i t k (xToEuclidean z))
      rw [tsum_picardIterZero_telescope P ht k (xToEuclidean z)]
      ring
    have hser : ContDiff ℝ ∞
        ((fun ξ : EuclideanSpace ℝ (Fin d) =>
          ∑' i : ℕ, (picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
            - picardIterZero ε W f0 t0 (f_in 0) i t k ξ))
          ∘ (CoordSobolev.toEuclid d).toContinuousLinearMap) :=
      (CoordSobolev.contDiff_tsum_of_iteratedCoordDerivX_le
        (fun i => contDiff_picardIterZero_diff_euclid P ht k i)
        (fun n => summable_diffBudget_geometric P n)
        (fun n i => mul_nonneg (P.diffBudget_nonneg n) (by positivity))
        (fun n i γ hγ x =>
          norm_iteratedCoordDerivX_picardIterZero_diff P ht k n i γ hγ x)).comp
        (CoordSobolev.toEuclid d).toContinuousLinearMap.contDiff
    have hsum2 : (∑' i : ℕ, CoordSobolev.iteratedCoordDerivX β
        ((fun ξ : EuclideanSpace ℝ (Fin d) =>
          picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
            - picardIterZero ε W f0 t0 (f_in 0) i t k ξ)
          ∘ (CoordSobolev.toEuclid d).toContinuousLinearMap) ζ)
        = Complex.I ^ (∑ i, β i) * ∑' i : ℕ,
            (momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) t β k η
              - momentOf (picardIterZero ε W f0 t0 (f_in 0) i) t β k η) := by
      rw [← tsum_mul_left]
      exact tsum_congr hterm
    have hAdd : CoordSobolev.iteratedCoordDerivX β
        (fun z : X d => f_in 0 k (xToEuclidean z)
          + ((fun ξ : EuclideanSpace ℝ (Fin d) =>
              ∑' i : ℕ, (picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
                - picardIterZero ε W f0 t0 (f_in 0) i t k ξ))
            ∘ (CoordSobolev.toEuclid d).toContinuousLinearMap) z) ζ
        = CoordSobolev.iteratedCoordDerivX β (fun z : X d => f_in 0 k (xToEuclidean z)) ζ
          + CoordSobolev.iteratedCoordDerivX β
            ((fun ξ : EuclideanSpace ℝ (Fin d) =>
              ∑' i : ℕ, (picardIterZero ε W f0 t0 (f_in 0) (i + 1) t k ξ
                - picardIterZero ε W f0 t0 (f_in 0) i t k ξ))
              ∘ (CoordSobolev.toEuclid d).toContinuousLinearMap) ζ :=
      congrFun (iteratedCoordDerivX_add_fun (F := ℂ) β (P.hdata.hinsm k) hser) ζ
    have hA1 : CoordSobolev.iteratedCoordDerivX β
        (fun z : X d => f_in 0 k (xToEuclidean z)) ζ
        = Complex.I ^ (∑ i, β i) * f_in β k (xToEuclidean ζ) :=
      congrFun (P.hdata.hinvel β k) ζ
    have hcd : CoordSobolev.iteratedCoordDerivX β
        (fun z : X d => picardLimitZero ε W f0 t0 (f_in 0) t k (xToEuclidean z)) ζ
        = Complex.I ^ (∑ i, β i)
            * momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t β k (xToEuclidean ζ) :=
      iteratedCoordDerivX_momentOf_chart (picardLimitZero ε W f0 t0 (f_in 0)) t β k ζ
    rw [hfun, hAdd, hA1, hinter, hsum2, ← mul_add, hchart] at hcd
    exact (mul_left_cancel₀ hI hcd).symm
  -- the iterates' moments telescope back
  have hpartial : ∀ n : ℕ,
      momentOf (picardIterZero ε W f0 t0 (f_in 0) n) t β k η
        = f_in β k η + ∑ i ∈ Finset.range n,
            (momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) t β k η
              - momentOf (picardIterZero ε W f0 t0 (f_in 0) i) t β k η) := by
    intro n
    have h0 : momentOf (picardIterZero ε W f0 t0 (f_in 0) 0) t β = f_in β :=
      momentOf_const_of_isVelocityMomentFamily P.hdata.hinvel t β
    rw [Finset.sum_range_sub
      (fun i => momentOf (picardIterZero ε W f0 t0 (f_in 0) i) t β k η) n, h0]
    ring
  rw [hlim]
  refine Filter.Tendsto.congr (fun n => (hpartial n).symm) ?_
  exact tendsto_const_nhds.add hsumM.hasSum.tendsto_sum_nat

/-- **Blueprint item 33 — the limit inherits the iterates' budget, at every order.**

`le_of_tendsto'` on `Limit.tendsto_momentOf_picardIterZero`, against item 29's
uniform-in-the-iterate envelope. No summation of constants: the budget is the same at every
iterate, so the limit
gets *the same* budget, not a larger one.

Faithfulness: exact. -/
theorem envBound_momentOf_picardLimitZero
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (β : Fin d → ℕ) :
    EnvBound q0 (P.budget (∑ j, β j))
      (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t β) := by
  intro k η
  have hlim : Filter.Tendsto
      (fun n : ℕ => mixedBracket k η ^ q0
        * ‖momentOf (picardIterZero ε W f0 t0 (f_in 0) n) t β k η‖) Filter.atTop
      (nhds (mixedBracket k η ^ q0
        * ‖momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t β k η‖)) :=
    ((tendsto_momentOf_picardIterZero P ht β k η).norm).const_mul _
  exact le_of_tendsto' hlim fun n => (picardIterZero_mem_classHi P n).henv t ht β k η

/-! ## Item 34 — the limit is in the graded class -/

/-- **The limit's moments at the base time are the datum's**, the graded analogue of the landed
`Limit.picardLimitZero_base_time`. Item 37's pinning conjunct needs it. -/
theorem momentOf_picardLimitZero_base_time
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) (β : Fin d → ℕ) :
    momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t0 β = f_in β := by
  have hbase : picardLimitZero ε W f0 t0 (f_in 0) t0 = f_in 0 :=
    picardLimitZero_base_time P.hbase
  have hI : (Complex.I ^ (∑ i, β i)) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  funext k η
  have hcd : CoordSobolev.iteratedCoordDerivX β
      (fun z : X d => picardLimitZero ε W f0 t0 (f_in 0) t0 k (xToEuclidean z))
        (euclideanToX η)
      = Complex.I ^ (∑ i, β i) * momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t0 β k
          (xToEuclidean (euclideanToX η)) :=
    iteratedCoordDerivX_momentOf_chart (picardLimitZero ε W f0 t0 (f_in 0)) t0 β k
      (euclideanToX η)
  have hfun : (fun z : X d => picardLimitZero ε W f0 t0 (f_in 0) t0 k (xToEuclidean z))
      = fun z : X d => f_in 0 k (xToEuclidean z) := by
    funext z
    rw [hbase]
  have hA1 : CoordSobolev.iteratedCoordDerivX β
      (fun z : X d => f_in 0 k (xToEuclidean z)) (euclideanToX η)
      = Complex.I ^ (∑ i, β i) * f_in β k (xToEuclidean (euclideanToX η)) :=
    congrFun (P.hdata.hinvel β k) (euclideanToX η)
  rw [hfun, hA1, xToEuclidean_euclideanToX] at hcd
  exact (mul_left_cancel₀ hI hcd).symm

/-- **Blueprint item 34 — the Picard limit lies in the graded class.**

`hsm` is item 32, `henv` item 33, and `hlip` passes to the limit by `le_of_tendsto'` on item 29's
Lipschitz field at each order — the landed order-`0` argument of
`Limit.regIterZero_picardLimitZero`, at index `β`.

Faithfulness: exact. -/
theorem regIterHi_picardLimitZero
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) :
    RegIterHi q0 P.budget P.rhsBound t0 r (picardLimitZero ε W f0 t0 (f_in 0)) := by
  refine ⟨fun t ht k => contDiff_picardLimitZero_fibre P ht k,
    fun t ht β => envBound_momentOf_picardLimitZero P ht β, ?_⟩
  intro t ht t' ht' β k η
  have hval : ∀ n : ℕ, mixedBracket k η ^ q0
      * ‖momentOf (picardIterZero ε W f0 t0 (f_in 0) n) t β k η
          - momentOf (picardIterZero ε W f0 t0 (f_in 0) n) t' β k η‖
      ≤ P.rhsBound (∑ j, β j) * |t - t'| := fun n =>
    (picardIterZero_mem_classHi P n).hlip t ht t' ht' β k η
  have hlim : Filter.Tendsto
      (fun n : ℕ => mixedBracket k η ^ q0
        * ‖momentOf (picardIterZero ε W f0 t0 (f_in 0) n) t β k η
            - momentOf (picardIterZero ε W f0 t0 (f_in 0) n) t' β k η‖) Filter.atTop
      (nhds (mixedBracket k η ^ q0
        * ‖momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t β k η
            - momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t' β k η‖)) :=
    (((tendsto_momentOf_picardIterZero P ht β k η).sub
      (tendsto_momentOf_picardIterZero P ht' β k η)).norm).const_mul _
  exact le_of_tendsto' hlim hval

end Graded

end

end Limit

end LandauDamping
