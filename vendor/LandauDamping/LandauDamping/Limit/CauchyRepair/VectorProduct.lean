import LandauDamping.Limit.CauchyRepair.Product

/-!
# P15a Layer H-A — the product estimate at the shape the equation has (vector shear)

The landed `lem:P15a-product` (`CauchyRepair/Product.lean`, blueprint items 23–24) is stated for
the **scalar** shear `shearDot t E (fun _ => g)`: every `Fin d` component of the sheared factor is
the same coefficient field. Every term of the profile difference equation
(`Limit.unreg_diff_hasDerivAt`) is genuinely `Fin d`-indexed — `shearDot t E (gradVCoeff f0 α)`
carries `η_j` in its `j`-th slot and `shearDot t E (dtMoment t c α)` carries `dtSymbol … j` — so no
landed estimate applies to any term of that equation as it stands (blueprint finding **N3**).

This file repairs the mismatch, with no new mathematics and no new hypothesis: the vector shear is
the `Fin d`-sum of `d` single-component scalar shears (`singleField`), and the Peetre split is
applied to each.

## Why the argument runs in `ℝ≥0∞` and not through the real-valued Minkowski step

The obvious route — decompose the field, then put `sobolevNormQ` inside the finite sum with
`sobolevNormQ_finsetSum_le` and cite `shearDot_sobolevNormQ_le` `d` times — does **not** close, and
the obstruction is recorded on `Product.lean`'s own page ("Items 23–24 do not assert `≠ ⊤` for their
left-hand side. Layer H is where that becomes load-bearing"). `sobolevNormQ` is a `toReal`, so the
real-valued triangle inequality needs *finiteness* of each summand, and each summand here is a
sheared convolution whose functional the landed estimate does not bound away from `⊤` (a `toReal`
bound is vacuous on that branch).

So the split is performed one level down, on the `ennMixedL2` carrier where there are no junk
branches: the pointwise Peetre majorant `sobolevWeight_mul_enorm_shearDot_le` is applied at
`singleField E j`, the `Fin d`-sum is taken outside by `ennMixedL2_finsetSum_le`, each of the `2d`
pieces is closed by the same two landed engines `Product.lean` uses
(`Nonlinear.ennMixedL2_enorm_shearConv_le` and `ennMixedL2_shearConv_l2_le`), and the descent to
`ℝ` happens exactly once, at the end, by `sobolevNormQ_le_of_ennMixedL2_le`. The landed scalar
estimate is therefore **not** cited by the vector one; the two are siblings over the same two
engines. `sobolevNormQ_finsetSum_le` (blueprint item 30) is landed here all the same, in the
hypothesis shape its dep `sobolevNormQ_add_le` consumes, for the consumers that do hold finiteness.

## No constant is lost

`sum_norm_singleField` turns `∑_{j'} ‖singleField E j (l) j'‖` into `‖E(l)_j‖` **exactly**, so the
two field-coefficient factors of each summand are the `j`-th slot's own mode sums and the constant
is the same `peetreConst q0 = 2^{q_0}` as in the scalar estimate.

## Nothing here is Landau-damping-specific

Only a lattice-indexed coefficient family `E`, a `Fin d`-indexed family of coefficient fields, and
the shear `(k, η) ↦ (k − l, η − t·l)`: no field, no potential, no profile. The layer belongs with
blueprint items 17–19 in the `PROM-P15a-shear` promotion batch.

## Interval and regime

Every real `t` (the sign hypothesis is carried for interface fidelity with the landed scalar
estimate and is unused — `jbr t = ⟨t⟩` is even), every `d ≥ 1`, every low Sobolev order `q_0` with
`q0Admissible P q0`, every `E` whose slotwise mode sums satisfy the two summabilities, and every
`Fin d`-family `u` with a.e.-strongly-measurable velocity fibres, finite weighted coefficient
square and fibrewise-summable lattice families.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`: `lem:P15a-product` / `eq:P15a-product` and
`rem:P15a-vbeta-Jeps`, at the vector shape (`_formalization/p15a_cauchy_repair.blueprint.md`,
Layer H-A, items 28–32, gate **GATE-H2(a)**). Register entries `MATH-P10-shear-momentderiv`
(finding N3) and `PROM-P15a-shear`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Item 28 — the single-component field -/

/-- **The `j`-th slot of a lattice field coefficient family**, with every other slot zeroed:

    singleField E j (l) j' = if j' = j then E(l)_j else 0 .

The vector shear `shearDot t E u` is the `Fin d`-sum of the scalar shears
`shearDot t (singleField E j) (fun _ => u j)` (`shearDot_eq_sum_singleField`), which is what lets
the landed Peetre split be applied `d` times.

Faithfulness: exact (helper; no source label). -/
def singleField (E : LatticeVec d → Fin d → ℂ) (j : Fin d) : LatticeVec d → Fin d → ℂ :=
  fun l j' => if j' = j then E l j else 0

@[simp]
theorem singleField_apply (E : LatticeVec d → Fin d → ℂ) (j : Fin d) (l : LatticeVec d)
    (j' : Fin d) : singleField E j l j' = if j' = j then E l j else 0 := rfl

/-- **No constant is lost by the decomposition.** The `ℓ¹`-in-`j` factor that both landed engines
consume, evaluated at the single-component family, is *exactly* the `j`-th slot's own modulus:

    ∑_{j'} ‖singleField E j (l) j'‖ = ‖E(l)_j‖ .

Faithfulness: exact (helper). -/
theorem sum_norm_singleField (E : LatticeVec d → Fin d → ℂ) (j : Fin d) (l : LatticeVec d) :
    ∑ j' : Fin d, ‖singleField E j l j'‖ = ‖E l j‖ := by
  classical
  simp only [singleField_apply, apply_ite norm, norm_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- **The termwise collapse of the `j'`-sum.** Against a factor that does not depend on `j'` — the
shape both the shear and its summability slot have — the single-component family contributes only
its own slot. Faithfulness: exact (helper). -/
theorem sum_singleField_mul (E : LatticeVec d → Fin d → ℂ) (j : Fin d) (l : LatticeVec d)
    (z : ℂ) : ∑ j' : Fin d, singleField E j l j' * z = E l j * z := by
  classical
  simp only [singleField_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- **The scalar shear against a single-component family** is the plain `ℓ`-convolution of the
`j`-th slot: the `j'`-sum collapses onto `j`.

Faithfulness: exact (helper). -/
theorem shearDot_singleField (t : ℝ) (E : LatticeVec d → Fin d → ℂ) (j : Fin d)
    (w : MixedCoeffField d d) :
    shearDot t (singleField E j) (fun _ => w)
      = fun k η => ∑' l : LatticeVec d,
          E l j * w (k - l) (η - t • latticeToEuclidean l) := by
  classical
  funext k η
  rw [shearDot_apply]
  exact tsum_congr fun l => sum_singleField_mul E j l _

/-! ## Item 29 — the vector shear as a `Fin d`-sum of scalar shears -/

/-- **The decomposition.** For every frequency `(k, η)` at which each slot's lattice family is
summable,

    (Φ·u)^(k,η) = ∑_j (Φ_j · u_j)^(k,η) ,

where `Φ_j` is the pullback field of the single-component family `singleField E j`.

The summability hypothesis is what makes the identity **true**, not merely provable: `shearDot` is
a `tsum`, so on a non-summable family both sides are Mathlib's junk value `0` and the exchange of
the finite `j`-sum with the lattice `tsum` has no content.

Faithfulness: exact (helper). -/
theorem shearDot_eq_sum_singleField (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (u : Fin d → MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (hsum : ∀ j : Fin d, Summable fun l : LatticeVec d =>
      E l j * u j (k - l) (η - t • latticeToEuclidean l)) :
    shearDot t E u k η = ∑ j : Fin d, shearDot t (singleField E j) (fun _ => u j) k η := by
  classical
  rw [shearDot_apply, Summable.tsum_finsetSum (fun j _ => hsum j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (congrFun (congrFun (shearDot_singleField t E j (u j)) k) η).symm

/-! ## Item 30 — the real-valued triangle inequality over a `Finset` -/

/-- A `Finset` sum of coefficient fields is a.e.-strongly measurable on `coeffMeasure` when each
summand is: `Finset.aestronglyMeasurable_sum` through the currying bridge.

⚠ **Was `private` until P18.** `Limit/Smoothing/MomentSum.lean` needs it (and its finiteness
sibling `weightedCoeffSq_coeffFinsetSum_ne_top`) to price the `Finset.Iic` Leibniz sum of
`sepsMoment`, whose summands are not fields this module knows about. The alternative was a second
copy of the same two-line induction in that module, which is the duplication
`run_acceleration.md` §1.3 records; the `private` is dropped instead. -/
theorem aestronglyMeasurable_coeffFinsetSum {ι : Type*} (s : Finset ι)
    (a : ι → MixedCoeffField d d)
    (hmeas : ∀ i ∈ s, AEStronglyMeasurable (mixedCoeffUncurry (a i)) (coeffMeasure d d)) :
    AEStronglyMeasurable (mixedCoeffUncurry (fun k η => ∑ i ∈ s, a i k η))
      (coeffMeasure d d) := by
  have hcongr : (mixedCoeffUncurry fun k η => ∑ i ∈ s, a i k η)
      = ∑ i ∈ s, mixedCoeffUncurry (a i) := by
    funext p
    rw [Finset.sum_apply]
    rfl
  rw [hcongr]
  exact Finset.aestronglyMeasurable_sum s hmeas

/-- The splitting identity the induction of `sobolevNormQ_finsetSum_le` runs on: the uncurried
partial sum over `insert i s` is the two-term `Pi` sum. -/
private theorem mixedCoeffUncurry_sum_insert {ι : Type*} [DecidableEq ι] {i : ι} {s : Finset ι}
    (hi : i ∉ s) (a : ι → MixedCoeffField d d) :
    (mixedCoeffUncurry fun k η => ∑ i' ∈ insert i s, a i' k η)
      = mixedCoeffUncurry (a i) + mixedCoeffUncurry (fun k η => ∑ i' ∈ s, a i' k η) := by
  funext p
  simp only [Pi.add_apply]
  exact Finset.sum_insert hi

/-- The finiteness half of the induction: a `Finset` sum of fields with finite weighted coefficient
square has finite weighted coefficient square, by `weightedCoeffSq_add_ne_top`.

⚠ **Was `private` until P18**, for the reason recorded on
`aestronglyMeasurable_coeffFinsetSum`. -/
theorem weightedCoeffSq_coeffFinsetSum_ne_top {ι : Type*} (q : ℝ)
    (a : ι → MixedCoeffField d d) :
    ∀ s : Finset ι,
      (∀ i ∈ s, AEStronglyMeasurable (mixedCoeffUncurry (a i)) (coeffMeasure d d)) →
      (∀ i ∈ s, weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (a i)) ≠ ⊤) →
      weightedCoeffSq (sobolevWeight q)
        (mixedCoeffUncurry fun k η => ∑ i ∈ s, a i k η) ≠ ⊤ := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro _ _
      have hz : (mixedCoeffUncurry fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          ∑ i ∈ (∅ : Finset ι), a i k η) = (0 : CoeffIndex d d → ℂ) := by
        funext p; rfl
      rw [hz, weightedCoeffSq_zero]
      simp
  | @insert i s hi ih =>
      intro hmeas hfin
      rw [mixedCoeffUncurry_sum_insert hi a]
      exact weightedCoeffSq_add_ne_top (measurable_sobolevWeight q)
        (hmeas i (Finset.mem_insert_self i s))
        (aestronglyMeasurable_coeffFinsetSum s a
          (fun i' hi' => hmeas i' (Finset.mem_insert_of_mem hi')))
        (hfin i (Finset.mem_insert_self i s))
        (ih (fun i' hi' => hmeas i' (Finset.mem_insert_of_mem hi'))
          (fun i' hi' => hfin i' (Finset.mem_insert_of_mem hi')))

/-- **Subadditivity of `sobolevNormQ` over a `Finset`**, at the sharp constant `1`.

`Finset.induction` off `sobolevNormQ_add_le` (`Limit/Classes.lean`). Both hypotheses are genuinely
needed and both sit where the landed two-term form puts them: `sobolevNormQ` is a `toReal`, so
without finiteness of each summand the right-hand side can collapse to the junk value `0` while the
left-hand side is positive, and `∫⁻` is only subadditive for measurable integrands.

⚠ **Divergence from the blueprint's displayed signature, disclosed.** The blueprint states `hmeas`
fibrewise (`∀ i, ∀ k, AEStronglyMeasurable (a i k) volume`); the landed form is the
`coeffMeasure`-level `AEStronglyMeasurable (mixedCoeffUncurry (a i)) (coeffMeasure d d)`, which is
what the dep `sobolevNormQ_add_le` consumes and what every landed `Limit/` statement carrying this
hypothesis uses (`UnregProfileSolution.hmeas`, `ScatteringData`, `Limit/Profile/Solution.lean`).
No fibrewise-to-product bridge for `coeffMeasure = count ⊗ volume` exists in either repository, so
the fibrewise form is not usable at this dep; it is not a weakening of the mathematics, only of the
convenience.

Faithfulness: exact (helper; no source label). -/
theorem sobolevNormQ_finsetSum_le {ι : Type*} (q : ℝ) (s : Finset ι)
    (a : ι → MixedCoeffField d d)
    (hmeas : ∀ i ∈ s, AEStronglyMeasurable (mixedCoeffUncurry (a i)) (coeffMeasure d d))
    (hfin : ∀ i ∈ s, weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (a i)) ≠ ⊤) :
    sobolevNormQ q (mixedCoeffUncurry (fun k η => ∑ i ∈ s, a i k η))
      ≤ ∑ i ∈ s, sobolevNormQ q (mixedCoeffUncurry (a i)) := by
  classical
  revert hmeas hfin
  induction s using Finset.induction_on with
  | empty =>
      intro _ _
      have hz : (mixedCoeffUncurry fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          ∑ i ∈ (∅ : Finset ι), a i k η) = (0 : CoeffIndex d d → ℂ) := by
        funext p; rfl
      rw [hz, sobolevNormQ_zero_field]
      simp
  | @insert i s hi ih =>
      intro hmeas hfin
      have htail : ∀ i' ∈ s, AEStronglyMeasurable (mixedCoeffUncurry (a i')) (coeffMeasure d d) :=
        fun i' hi' => hmeas i' (Finset.mem_insert_of_mem hi')
      have htailfin : ∀ i' ∈ s,
          weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (a i')) ≠ ⊤ :=
        fun i' hi' => hfin i' (Finset.mem_insert_of_mem hi')
      rw [mixedCoeffUncurry_sum_insert hi a, Finset.sum_insert hi]
      refine le_trans (sobolevNormQ_add_le q (hmeas i (Finset.mem_insert_self i s))
        (aestronglyMeasurable_coeffFinsetSum s a htail)
        (hfin i (Finset.mem_insert_self i s))
        (weightedCoeffSq_coeffFinsetSum_ne_top q a s htail htailfin)) ?_
      exact add_le_add le_rfl (ih htail htailfin)

/-! ## `ennMixedL2` over a `Finset` -/

/-- **Minkowski for `ennMixedL2` over a `Finset`.** The two-term `ennMixedL2_add_le` iterated; the
shape the `Fin d`-decomposition needs. Unconditional except for a.e.-measurability of the fibres,
which the underlying Hölder step needs; both sides may be `⊤`. -/
theorem ennMixedL2_finsetSum_le {ι : Type*} (s : Finset ι)
    (F : ι → LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (hF : ∀ i ∈ s, ∀ k : LatticeVec d,
      AEMeasurable (F i k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ennMixedL2 (fun k η => ∑ i ∈ s, F i k η) ≤ ∑ i ∈ s, ennMixedL2 (F i) := by
  classical
  revert hF
  induction s using Finset.induction_on with
  | empty =>
      intro _
      have hz : ennMixedL2 (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          ∑ i ∈ (∅ : Finset ι), F i k η) = 0 := by
        simp [ennMixedL2, ennL2, ennFiberL2]
      rw [hz]
      simp
  | @insert i s hi ih =>
      intro hF
      have htail : ∀ i' ∈ s, ∀ k : LatticeVec d,
          AEMeasurable (F i' k) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
        fun i' hi' => hF i' (Finset.mem_insert_of_mem hi')
      have hcongr : (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
            ∑ i' ∈ insert i s, F i' k η)
          = fun k η => F i k η + ∑ i' ∈ s, F i' k η := by
        funext k η
        exact Finset.sum_insert hi
      rw [Finset.sum_insert hi, hcongr]
      refine le_trans (ennMixedL2_add_le _ _ (hF i (Finset.mem_insert_self i s))
        (fun k => by
          have hsa : (fun η : EuclideanSpace ℝ (Fin d) => ∑ i' ∈ s, F i' k η)
              = ∑ i' ∈ s, F i' k := by
            funext η
            simp [Finset.sum_apply]
          rw [hsa]
          exact Finset.aemeasurable_sum s fun i' hi' => htail i' hi' k)) ?_
      exact add_le_add le_rfl (ih htail)

/-! ## The two-engine assembly, at a scalar lattice weight

This is the shared core of `shearDot_sobolevNormQ_le` and of the vector estimate below: anything
dominated pointwise by the Peetre-split majorant of a scalar lattice weight `c` obeys the product
bound. The landed scalar estimate is its instance at `c l = ∑_j ‖E(l)_j‖` and the vector estimate
below is its instance at `c l = ‖E(l)_j‖`, one slot at a time; stating it once is what keeps the
`Fin d`-decomposition from re-running the two engines by hand. -/

/-- **The Peetre-split majorant is bounded by the product right-hand side.** Both engines are the
landed ones: `Nonlinear.ennMixedL2_enorm_shearConv_le` (`ℓ¹` lattice weight against the *weighted*
field `sobolevWeightedField q0 g`) and `ennMixedL2_shearConv_l2_le` (`ℓ²` lattice weight against the
unweighted `g`, output in the mixed norm `l1L2Norm`); they are recombined by `ennMixedL2_add_le`.
Everything is in `[0,∞]`.

**Public because the `ℝ≥0∞` level is where finiteness lives.** `sobolevNormQ` is a `toReal`, so the
descent `sobolevNormQ_le_of_ennMixedL2_le` discards the fact that the functional is finite — which
is what every downstream triangle inequality and Cauchy–Schwarz needs. Keeping this statement in
the interface lets `CauchyRepair/Finiteness.lean` recover `weightedCoeffSq … ≠ ⊤` for the scalar
product estimate from the same majorant, with no landed statement changing (register entry
`MATH-P15a-uniqueness-assembly`, blocker 1). -/
theorem ennMixedL2_le_of_peetre_majorant {q0 : ℝ} (t : ℝ)
    (c : LatticeVec d → ℝ) (hc0 : ∀ l : LatticeVec d, 0 ≤ c l) (hc1 : Summable c)
    (hc2 : Summable fun l : LatticeVec d => (latticeBracket l ^ q0 * c l) ^ 2)
    (g : MixedCoeffField d d)
    (hg : ∀ k : LatticeVec d,
      AEStronglyMeasurable (g k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hgfin : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry g) ≠ ⊤)
    (hgl1 : l1L2Norm g ≠ ⊤)
    (Φ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (hΦ : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Φ k η
        ≤ (∑' l : LatticeVec d, ENNReal.ofReal (2 ^ q0 * c l)
              * ‖sobolevWeightedField q0 g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
          + ∑' l : LatticeVec d,
              ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0 * c l)
                * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ) :
    ennMixedL2 Φ
      ≤ ENNReal.ofReal (peetreConst q0
          * ((∑' l : LatticeVec d, c l) * sobolevNormQ q0 (mixedCoeffUncurry g)
            + (Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * c l) ^ 2)
              * (l1L2Norm g).toReal)) := by
  have h2q0 : (0 : ℝ) ≤ 2 ^ q0 := Real.rpow_nonneg (by norm_num) q0
  have hlb0 : ∀ l : LatticeVec d, (0 : ℝ) ≤ latticeBracket l :=
    fun l => (mixedBracket_pos l 0).le
  have hsq2jbr : (0 : ℝ) ≤ Real.sqrt 2 * jbr t :=
    mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos t).le
  have hZ0 : ∀ l : LatticeVec d, (0 : ℝ) ≤ Real.sqrt 2 * jbr t * latticeBracket l :=
    fun l => mul_nonneg hsq2jbr (hlb0 l)
  have hsumc0 : (0 : ℝ) ≤ ∑' l : LatticeVec d, c l := tsum_nonneg hc0
  have hK0 : (0 : ℝ) ≤ 2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0 :=
    mul_nonneg h2q0 (Real.rpow_nonneg hsq2jbr q0)
  have hX0 : (0 : ℝ) ≤ Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * c l) ^ 2) :=
    Real.sqrt_nonneg _
  have hKX0 : (0 : ℝ) ≤ 2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0
      * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * c l) ^ 2) :=
    mul_nonneg hK0 hX0
  -- measurability of the weighted field's fibres
  have hwm : ∀ k : LatticeVec d,
      AEStronglyMeasurable (sobolevWeightedField q0 g k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro k
    have h1 : Measurable fun η : EuclideanSpace ℝ (Fin d) => ((sobolevWeight q0 k η : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (measurable_sobolevWeight q0 k)
    exact h1.aestronglyMeasurable.mul (hg k)
  -- measurability of the two majorant fibres, for two-term Minkowski
  have hF1m : ∀ k : LatticeVec d, AEMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ∑' l : LatticeVec d,
        ENNReal.ofReal (2 ^ q0 * c l)
          * ‖sobolevWeightedField q0 g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro k
    refine AEMeasurable.tsum fun l => ?_
    exact (((hwm (k - l)).comp_measurePreserving
      (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (t • latticeToEuclidean l))).enorm).const_mul _
  have hF2m : ∀ k : LatticeVec d, AEMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ∑' l : LatticeVec d,
        ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0 * c l)
          * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro k
    refine AEMeasurable.tsum fun l => ?_
    exact (((hg (k - l)).comp_measurePreserving
      (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (t • latticeToEuclidean l))).enorm).const_mul _
  -- **Piece 1** — the `ℓ¹`-weighted engine against the weighted field
  have hHsum : (∑' l : LatticeVec d, ENNReal.ofReal (2 ^ q0 * c l))
      = ENNReal.ofReal (2 ^ q0 * ∑' l : LatticeVec d, c l) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg h2q0 (hc0 l))
      (hc1.mul_left (2 ^ q0)), tsum_mul_left]
  have hright : ennMixedL2 (fun k η => ‖sobolevWeightedField q0 g k η‖ₑ)
      = ENNReal.ofReal (sobolevNormQ q0 (mixedCoeffUncurry g)) := by
    have hcongr : (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          ‖sobolevWeightedField q0 g k η‖ₑ)
        = fun k η => ENNReal.ofReal (sobolevWeight q0 k η) * ‖g k η‖ₑ := by
      funext k η
      exact enorm_sobolevWeightedField q0 g k η
    rw [hcongr]
    exact ennMixedL2_weighted_eq_ofReal_sobolevNormQ g hgfin
  have hpiece1 : ennMixedL2 (fun k η => ∑' l : LatticeVec d,
        ENNReal.ofReal (2 ^ q0 * c l)
          * ‖sobolevWeightedField q0 g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      ≤ ENNReal.ofReal (2 ^ q0 * ((∑' l : LatticeVec d, c l)
            * sobolevNormQ q0 (mixedCoeffUncurry g))) := by
    refine le_trans (Nonlinear.ennMixedL2_enorm_shearConv_le t
      (fun l : LatticeVec d => ENNReal.ofReal (2 ^ q0 * c l))
      (sobolevWeightedField q0 g) hwm) ?_
    rw [hHsum, hright, ← ENNReal.ofReal_mul (mul_nonneg h2q0 hsumc0), mul_assoc]
  -- **Piece 2** — the dual `ℓ²`-weighted engine against the unweighted field
  have hHfac : ∀ l : LatticeVec d,
      2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0 * c l
        = 2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0 * (latticeBracket l ^ q0 * c l) := by
    intro l
    rw [Real.mul_rpow hsq2jbr (hlb0 l)]
    ring
  have hH0 : ∀ l : LatticeVec d,
      (0 : ℝ) ≤ 2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0 * c l :=
    fun l => mul_nonneg (mul_nonneg h2q0 (Real.rpow_nonneg (hZ0 l) q0)) (hc0 l)
  have hHsq : Summable fun l : LatticeVec d =>
      (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0 * c l) ^ 2 := by
    refine (hc2.mul_left ((2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0) ^ 2)).congr fun l => ?_
    rw [hHfac l]
    ring
  have hsqsum : (∑' l : LatticeVec d,
        (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0 * c l) ^ 2)
      = (2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0) ^ 2
          * ∑' l : LatticeVec d, (latticeBracket l ^ q0 * c l) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [hHfac l, mul_pow]
  have hsqrt : Real.sqrt (∑' l : LatticeVec d,
        (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0 * c l) ^ 2)
      = 2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0
          * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * c l) ^ 2) := by
    rw [hsqsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0]
  have hLmul : ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0
          * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * c l) ^ 2))
        * l1L2Norm g
      = ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0
          * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * c l) ^ 2)
          * (l1L2Norm g).toReal) := by
    rw [ENNReal.ofReal_mul hKX0, ENNReal.ofReal_toReal hgl1]
  have hpiece2 : ennMixedL2 (fun k η => ∑' l : LatticeVec d,
        ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0 * c l)
          * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      ≤ ENNReal.ofReal (2 ^ q0 * ((Real.sqrt 2 * jbr t) ^ q0
            * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * c l) ^ 2)
            * (l1L2Norm g).toReal)) := by
    refine le_trans (ennMixedL2_shearConv_l2_le t
      (fun l : LatticeVec d => 2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0 * c l)
      hH0 hHsq g hg) ?_
    rw [hsqrt, hLmul]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- the two real right-hand sides, and their nonnegativity
  have hR1 : (0 : ℝ) ≤ 2 ^ q0 * ((∑' l : LatticeVec d, c l)
      * sobolevNormQ q0 (mixedCoeffUncurry g)) :=
    mul_nonneg h2q0 (mul_nonneg hsumc0 (sobolevNormQ_nonneg q0 _))
  have hR2 : (0 : ℝ) ≤ 2 ^ q0 * ((Real.sqrt 2 * jbr t) ^ q0
      * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * c l) ^ 2)
      * (l1L2Norm g).toReal) :=
    mul_nonneg h2q0 (mul_nonneg (mul_nonneg (Real.rpow_nonneg hsq2jbr q0) hX0)
      ENNReal.toReal_nonneg)
  calc ennMixedL2 Φ
      ≤ ennMixedL2 (fun k η =>
          (∑' l : LatticeVec d, ENNReal.ofReal (2 ^ q0 * c l)
              * ‖sobolevWeightedField q0 g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
            + ∑' l : LatticeVec d,
                ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0 * c l)
                  * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ) :=
        ennMixedL2_mono hΦ
    _ ≤ ennMixedL2 (fun k η => ∑' l : LatticeVec d,
            ENNReal.ofReal (2 ^ q0 * c l)
              * ‖sobolevWeightedField q0 g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
          + ennMixedL2 (fun k η => ∑' l : LatticeVec d,
              ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0 * c l)
                * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ) :=
        ennMixedL2_add_le _ _ hF1m hF2m
    _ ≤ ENNReal.ofReal (2 ^ q0 * ((∑' l : LatticeVec d, c l)
              * sobolevNormQ q0 (mixedCoeffUncurry g)))
          + ENNReal.ofReal (2 ^ q0 * ((Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * c l) ^ 2)
              * (l1L2Norm g).toReal)) := add_le_add hpiece1 hpiece2
    _ = ENNReal.ofReal (peetreConst q0
          * ((∑' l : LatticeVec d, c l) * sobolevNormQ q0 (mixedCoeffUncurry g)
            + (Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * c l) ^ 2)
              * (l1L2Norm g).toReal)) := by
        rw [← ENNReal.ofReal_add hR1 hR2, peetreConst]
        exact congrArg ENNReal.ofReal (by ring)

/-! ## Item 31 — `lem:P15a-product` at the vector shape -/

/-- **Nonnegativity of one slot of item 31's right-hand side.** Named because both the `ℝ≥0∞`-level
bound `ennMixedL2_shearDot_vector_le` (which converts the `Fin d`-sum with
`ENNReal.ofReal_sum_of_nonneg`) and its real-valued corollary need it. -/
theorem peetre_vector_rhs_slot_nonneg (q0 t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (u : Fin d → MixedCoeffField d d) (j : Fin d) :
    (0 : ℝ) ≤ peetreConst q0
      * ((∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry (u j))
        + (Real.sqrt 2 * jbr t) ^ q0
          * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
          * (l1L2Norm (u j)).toReal) := by
  have hsq2jbr : (0 : ℝ) ≤ Real.sqrt 2 * jbr t :=
    mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos t).le
  refine mul_nonneg (peetreConst_nonneg q0) (add_nonneg ?_ ?_)
  · exact mul_nonneg (tsum_nonneg fun l => norm_nonneg _) (sobolevNormQ_nonneg q0 _)
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hsq2jbr q0) (Real.sqrt_nonneg _))
      ENNReal.toReal_nonneg

/-- **Nonnegativity of item 31's right-hand side.** -/
theorem peetre_vector_rhs_nonneg (q0 t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (u : Fin d → MixedCoeffField d d) :
    (0 : ℝ) ≤ ∑ j : Fin d, peetreConst q0
      * ((∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry (u j))
        + (Real.sqrt 2 * jbr t) ^ q0
          * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
          * (l1L2Norm (u j)).toReal) :=
  Finset.sum_nonneg fun j _ => peetre_vector_rhs_slot_nonneg q0 t E u j

set_option linter.unusedVariables false in
/-- **`eq:P15a-product` for the vector shear, at the `ℝ≥0∞` level** — the majorant bound out of
which both item 31 and its finiteness companion are read off.

Everything analytic in item 31 happens here, in `[0,∞]`, where there are no junk branches; the two
real-valued consequences differ only in which fact they extract from
`ENNReal.ofReal`-boundedness. Keeping this statement in the interface is what lets
`CauchyRepair/Finiteness.lean` conclude `weightedCoeffSq (sobolevWeight q₀) … ≠ ⊤` for a vector
shear without restating item 31 (register entry `MATH-P15a-uniqueness-assembly`, blocker 1).

Hypotheses, route and regime: exactly item 31's; see `shearDot_vector_sobolevNormQ_le`. -/
theorem ennMixedL2_shearDot_vector_le (P : LDParameters d) {q0 : ℝ} (hq0 : q0Admissible P q0)
    {t : ℝ} (ht : 0 ≤ t) (E : LatticeVec d → Fin d → ℂ) (u : Fin d → MixedCoeffField d d)
    (hE1 : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hE2 : ∀ j : Fin d, Summable fun l : LatticeVec d => (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
    (hu : ∀ (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (u j k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hufin : ∀ j : Fin d, weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (u j)) ≠ ⊤)
    (hsum : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      Summable fun l : LatticeVec d =>
        E l j * u j (k - l) (η - t • latticeToEuclidean l)) :
    ennMixedL2 (fun k η => ENNReal.ofReal (sobolevWeight q0 k η) * ‖shearDot t E u k η‖ₑ)
      ≤ ENNReal.ofReal (∑ j : Fin d, peetreConst q0
          * ((∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry (u j))
            + (Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
              * (l1L2Norm (u j)).toReal)) := by
  classical
  -- `1 ≤ q0` and `d/2 < q0`, both from `q0Admissible` plus `LDParameters.hd`
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast P.hd
  have hq1 : (1 : ℝ) ≤ q0 := le_of_lt (lt_of_le_of_lt hd1 hq0.lt_of_dim)
  have hdhalf : (d : ℝ) / 2 < q0 := by
    have hd := hq0.lt_of_dim
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hgl1 : ∀ j : Fin d, l1L2Norm (u j) ≠ ⊤ :=
    fun j => l1L2Norm_ne_top_of_weightedCoeffSq_ne_top hdhalf (u j) (hufin j) (hu j)
  -- the right-hand side is nonnegative, slotwise
  have hCj : ∀ j : Fin d, (0 : ℝ) ≤ peetreConst q0
      * ((∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry (u j))
        + (Real.sqrt 2 * jbr t) ^ q0
          * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
          * (l1L2Norm (u j)).toReal) :=
    fun j => peetre_vector_rhs_slot_nonneg q0 t E u j
  -- the fibres of each single-slot shear are a.e.-strongly measurable
  have hSm : ∀ (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (shearDot t (singleField E j) (fun _ => u j) k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro j k
    refine aestronglyMeasurable_shearDot t (singleField E j) (fun _ => u j)
      (fun j' k' => hu j k') k (Filter.Eventually.of_forall fun η => ?_)
    exact (hsum k η j).congr fun l => (sum_singleField_mul E j l _).symm
  -- the weighted single-slot shear fibres, for the `Fin d`-sum Minkowski step
  have hGm : ∀ j : Fin d, ∀ k : LatticeVec d,
      AEMeasurable (fun η : EuclideanSpace ℝ (Fin d) =>
          ENNReal.ofReal (sobolevWeight q0 k η)
            * ‖shearDot t (singleField E j) (fun _ => u j) k η‖ₑ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro j k
    have hw : Measurable fun η : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (sobolevWeight q0 k η) :=
      (measurable_sobolevWeight q0 k).ennreal_ofReal
    exact hw.aemeasurable.mul (hSm j k).enorm
  -- the pointwise decomposition of the weighted vector shear
  have hpt : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ENNReal.ofReal (sobolevWeight q0 k η) * ‖shearDot t E u k η‖ₑ
        ≤ ∑ j : Fin d, ENNReal.ofReal (sobolevWeight q0 k η)
            * ‖shearDot t (singleField E j) (fun _ => u j) k η‖ₑ := by
    intro k η
    rw [shearDot_eq_sum_singleField t E u k η (fun j => hsum k η j), ← Finset.mul_sum]
    exact mul_le_mul_right (enorm_sum_le _ _) _
  -- each slot, by the two-engine assembly at `c l = ‖E(l)_j‖`
  have hslot : ∀ j : Fin d,
      ennMixedL2 (fun k η => ENNReal.ofReal (sobolevWeight q0 k η)
          * ‖shearDot t (singleField E j) (fun _ => u j) k η‖ₑ)
        ≤ ENNReal.ofReal (peetreConst q0
            * ((∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry (u j))
              + (Real.sqrt 2 * jbr t) ^ q0
                * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
                * (l1L2Norm (u j)).toReal)) := by
    intro j
    refine ennMixedL2_le_of_peetre_majorant t (fun l : LatticeVec d => ‖E l j‖)
      (fun l => norm_nonneg _) (hE1 j) (hE2 j) (u j) (hu j) (hufin j) (hgl1 j) _ ?_
    intro k η
    have h := sobolevWeight_mul_enorm_shearDot_le (d := d) hq1 t (singleField E j) (u j) k η
    simpa only [sum_norm_singleField] using h
  calc ennMixedL2 (fun k η => ENNReal.ofReal (sobolevWeight q0 k η)
          * ‖shearDot t E u k η‖ₑ)
      ≤ ennMixedL2 (fun k η => ∑ j : Fin d, ENNReal.ofReal (sobolevWeight q0 k η)
          * ‖shearDot t (singleField E j) (fun _ => u j) k η‖ₑ) := ennMixedL2_mono hpt
    _ ≤ ∑ j : Fin d, ennMixedL2 (fun k η => ENNReal.ofReal (sobolevWeight q0 k η)
          * ‖shearDot t (singleField E j) (fun _ => u j) k η‖ₑ) :=
        ennMixedL2_finsetSum_le Finset.univ
          (fun j k η => ENNReal.ofReal (sobolevWeight q0 k η)
            * ‖shearDot t (singleField E j) (fun _ => u j) k η‖ₑ)
          (fun j _ k => hGm j k)
    _ ≤ ∑ j : Fin d, ENNReal.ofReal (peetreConst q0
            * ((∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry (u j))
              + (Real.sqrt 2 * jbr t) ^ q0
                * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
                * (l1L2Norm (u j)).toReal)) := Finset.sum_le_sum fun j _ => hslot j
    _ = ENNReal.ofReal (∑ j : Fin d, peetreConst q0
            * ((∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry (u j))
              + (Real.sqrt 2 * jbr t) ^ q0
                * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
                * (l1L2Norm (u j)).toReal)) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => hCj j).symm

set_option linter.unusedVariables false in
/-- **`eq:P15a-product` for the vector shear** — blueprint item 31, finding **N3**:

    ‖⟨∇⟩^{q_0}(Φ·u)‖_{L²}
      ≤ ∑_j 2^{q_0}·[ (∑_ℓ|Ê(ℓ)_j|)·‖⟨∇⟩^{q_0}u_j‖_{L²}
                      + (√2⟨t⟩)^{q_0}(∑_ℓ(⟨ℓ⟩^{q_0}|Ê(ℓ)_j|)²)^{1/2}·‖u_j‖_{ℓ¹_kL²_η} ] ,

i.e. the landed anisotropic product estimate applied slotwise, with each slot's field factor
measured by its own two mode sums. This is the shape every term of the profile difference equation
actually has.

## Route

`shearDot_eq_sum_singleField` decomposes the vector shear pointwise; the landed Peetre split
`sobolevWeight_mul_enorm_shearDot_le` is applied at `singleField E j` (its `ℓ¹`-in-`j` factor being
exactly `‖E(l)_j‖`, by `sum_norm_singleField`); `ennMixedL2_finsetSum_le` and `ennMixedL2_add_le`
separate the `2d` pieces; each is closed by the same engine `Product.lean` uses — the `ℓ¹`-weighted
`Nonlinear.ennMixedL2_enorm_shearConv_le` against the weighted field `sobolevWeightedField q0 (u j)`
and the dual `ℓ²`-weighted `ennMixedL2_shearConv_l2_le` against the unweighted `u j`. All of that
is `ennMixedL2_shearDot_vector_le`; this statement is the single descent to `ℝ`.

## Hypotheses

* `hE1 j`, `hE2 j` — the two mode summabilities, now **per slot**. Both are supplied ε-uniformly by
  `bareFieldCoeff_l1_le_xlowNorm` / `bareFieldCoeff_l2_weighted_le_xlowNorm`, whose conclusions are
  about `∑_j ‖E(l)_j‖ ≥ ‖E(l)_j‖`, so a consumer holding the vector forms has these by domination.
* `hufin j` is the standing `weightedCoeffSq … ≠ ⊤`, on the dominating side, as it must be.
  `l1L2Norm (u j) ≠ ⊤` is **derived** from it by `l1L2Norm_ne_top_of_weightedCoeffSq_ne_top`.
* `hsum` is the fibrewise lattice summability that makes the decomposition true rather than
  vacuous; it is exactly the family `Limit.unreg_diff_hasDerivAt` already requires of its shears.
* `1 ≤ q_0` and `d/2 < q_0` are derived from `hq0` and `LDParameters.hd`, not assumed.
* `ht : 0 ≤ t` is carried for interface fidelity with `shearDot_sobolevNormQ_le` and is unused.

⚠ **This statement does not assert finiteness of its left-hand side**, and `sobolevNormQ` is a
`toReal`; the companion `weightedCoeffSq_shearDot_vector_ne_top`
(`CauchyRepair/Finiteness.lean`) supplies that from the same majorant.

Regime: every `d ≥ 1`, every `q_0` with `q0Admissible P q0`, every real `t`.

Faithfulness: exact — this is the landed item 23 at the shape the equation has; it inherits item
23's own divergence from the source (the anisotropic norms in place of the source's joint
`H^{q_0}_{z,v}` Moser split, register entry `MATH-P15a-aniso-Hq0`) and adds none of its own. -/
theorem shearDot_vector_sobolevNormQ_le (P : LDParameters d) {q0 : ℝ} (hq0 : q0Admissible P q0)
    {t : ℝ} (ht : 0 ≤ t) (E : LatticeVec d → Fin d → ℂ) (u : Fin d → MixedCoeffField d d)
    (hE1 : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hE2 : ∀ j : Fin d, Summable fun l : LatticeVec d => (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
    (hu : ∀ (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (u j k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hufin : ∀ j : Fin d, weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (u j)) ≠ ⊤)
    (hsum : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      Summable fun l : LatticeVec d =>
        E l j * u j (k - l) (η - t • latticeToEuclidean l)) :
    sobolevNormQ q0 (mixedCoeffUncurry (shearDot t E u))
      ≤ ∑ j : Fin d, peetreConst q0
          * ((∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry (u j))
            + (Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
              * (l1L2Norm (u j)).toReal) :=
  sobolevNormQ_le_of_ennMixedL2_le (shearDot t E u) (peetre_vector_rhs_nonneg q0 t E u)
    (ennMixedL2_shearDot_vector_le P hq0 ht E u hE1 hE2 hu hufin hsum)

/-! ## Item 32 — the `X_low`-level vector product estimate -/

/-- **Item 31 summed over the velocity-moment multi-indices** `|α| ≤ ⌊m⌋`, exactly as the landed
`xlowNorm_shearDot_le` sums item 23:

    ‖Φ·u‖_{X_low} ≤ ∑_{|α|≤⌊m⌋} ∑_j 2^{q_0}·[ … ] .

⚠ **The double sum is deliberately not collapsed into a product.** The `j`-sum's factors depend on
`α` through `u α j`, so no factorization is available here; the collapse becomes possible only after
the field factors are discharged (which is where the landed `xlowNorm_shearDot_le`'s single-product
shape comes from), and keeping the double sum is what makes that a bookkeeping step downstream.

As with `xlowNorm_shearDot_le`, this is the plain `α`-wise `Finset` sum over an **arbitrary**
indexed family: it asserts nothing about the moment class of the left-hand side, so it needs
neither `isVelocityMomentFamily_shearDot` nor its term-by-term differentiation license
(`MATH-P10-shear-momentderiv`).

Regime: as item 31, uniformly in `α`; `hufin` is required only on the multi-indices the `X_low` sum
ranges over.

Faithfulness: exact (the `α`-sum of item 31; the inherited divergence is recorded on item 23). -/
theorem xlowNorm_shearDot_vector_le (P : LDParameters d) {q0 : ℝ} (hq0 : q0Admissible P q0)
    {t : ℝ} (ht : 0 ≤ t) (E : LatticeVec d → Fin d → ℂ)
    (u : (Fin d → ℕ) → Fin d → MixedCoeffField d d)
    (hE1 : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hE2 : ∀ j : Fin d, Summable fun l : LatticeVec d => (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
    (hu : ∀ (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (u α j k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hufin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (u α j)) ≠ ⊤)
    (hsum : ∀ (α : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      Summable fun l : LatticeVec d =>
        E l j * u α j (k - l) (η - t • latticeToEuclidean l)) :
    xlowNorm P q0 (fun α => mixedCoeffUncurry (shearDot t E (u α)))
      ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d, peetreConst q0
          * ((∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry (u α j))
            + (Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
              * (l1L2Norm (u α j)).toReal) := by
  classical
  rw [xlowNorm_def]
  exact Finset.sum_le_sum fun α hα =>
    shearDot_vector_sobolevNormQ_le P hq0 ht E (u α) hE1 hE2 (hu α) (hufin α hα) (hsum α)

end

end Limit

end LandauDamping
