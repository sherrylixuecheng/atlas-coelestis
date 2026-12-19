import LandauDamping.Limit.CauchyRepair.Uniqueness

/-!
# `thm:P15a-uniqueness` with a pointwise conclusion

`Limit.unreg_uniqueness` (`CauchyRepair/Uniqueness.lean`) concludes `coeffMeasure d d`-almost-
everywhere equality of the two coefficient fields, where the source writes `f = g`. Its docstring
records the reason the a.e. narrowing was *not* repaired by adding a continuity hypothesis: at the
time it was written "this repository has no continuity witness for a coefficient family, so the
strengthened statement would have no confirmed non-vacuous instance"
(`MATH-P10a-uniqueness-continuity-witness`).

**That reason is stale.** `Limit.EpsilonLimitSetup.continuous_limitCoeffRep_freq`
(`Limit/EpsilonLimit/PointwiseGevrey.lean`) is exactly such a witness: the `ε`-limit's canonical
representative is continuous in the velocity frequency at every lattice mode and every time of the
horizon. So the strengthened statement has a confirmed non-vacuous instance, and this file supplies
it.

## What is in here

* `Limit.eq_of_ae_eq_coeffMeasure_of_continuous_fibre` — the measure-theoretic upgrade, once:
  `coeffMeasure d n` is `count ⊗ volume`, a `count`-null set is empty, and two continuous functions
  agreeing `volume`-a.e. on a fibre agree on it (`Continuous.ae_eq_iff_eq`, `volume` being an open-
  positive measure). Nothing about Landau damping enters.
* `Limit.unreg_uniqueness_pointwise` — `thm:P15a-uniqueness` with **pointwise** equality in
  `(k, η)`, from `Limit.unreg_uniqueness` plus fibrewise continuity of both families.

## Interval and regime

The horizon is `Set.Icc 0 T`, the multi-index set is the retained `multiIndexLeDeg d ⌊m⌋`, and the
continuity is asked for exactly where the conclusion is asserted — at each `t` of the horizon, each
retained `α` and each lattice mode `k`, in the velocity frequency `η` alone. No joint continuity in
`(k, η)` is needed (and none would be natural: the lattice is discrete).

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`, `thm:P15a-uniqueness`; the a.e. narrowing it repairs is
register entry `MATH-P10a-uniqueness-ae`, and the witness that makes the repair non-vacuous is R8's
(`_formalization/r9_order0_uniqueness.blueprint.md`, Stage 3 item 5).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d n : ℕ}

/-! ## The measure-theoretic upgrade -/

/-- **Two coefficient fields agreeing `coeffMeasure`-a.e., continuous in the velocity frequency on
every lattice fibre, are equal.**

`coeffMeasure d n` is `Measure.count ⊗ volume` (`CylinderFourier.coeffMeasure_eq_prod`), so a null
set is null fibrewise for *every* lattice mode — counting measure has no nonempty null set — and on
each fibre `Continuous.ae_eq_iff_eq` converts `volume`-a.e. equality into equality, `volume` on
`EuclideanSpace ℝ (Fin n)` being an open-positive measure.

This is the step `Limit.unreg_uniqueness`'s docstring says it cannot take for want of a continuity
witness; the lemma itself is unconditional, and the witness is supplied by its consumers.

Faithfulness: exact (helper; no source label). -/
theorem eq_of_ae_eq_coeffMeasure_of_continuous_fibre {f g : CoeffIndex d n → ℂ}
    (hf : ∀ k : LatticeVec d, Continuous fun η : EuclideanSpace ℝ (Fin n) => f (k, η))
    (hg : ∀ k : LatticeVec d, Continuous fun η : EuclideanSpace ℝ (Fin n) => g (k, η))
    (hae : f =ᵐ[coeffMeasure d n] g) :
    f = g := by
  classical
  have hprod : f =ᵐ[(Measure.count : Measure (LatticeVec d)).prod
      (volume : Measure (EuclideanSpace ℝ (Fin n)))] g := by
    rw [← coeffMeasure_eq_prod]
    exact hae
  have hfibre : ∀ᵐ k ∂(Measure.count : Measure (LatticeVec d)),
      ∀ᵐ η ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), f (k, η) = g (k, η) :=
    Measure.ae_ae_of_ae_prod hprod
  have hall : ∀ k : LatticeVec d,
      ∀ᵐ η ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), f (k, η) = g (k, η) := by
    intro k
    by_contra hk
    have hmem : k ∈ {x : LatticeVec d |
        ¬ (∀ᵐ η ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), f (x, η) = g (x, η))} := hk
    rw [Measure.count_eq_zero_iff.mp (ae_iff.mp hfibre)] at hmem
    exact hmem.elim
  funext p
  obtain ⟨k, η⟩ := p
  have hk : (fun η : EuclideanSpace ℝ (Fin n) => f (k, η))
      = fun η : EuclideanSpace ℝ (Fin n) => g (k, η) :=
    (Continuous.ae_eq_iff_eq (volume : Measure (EuclideanSpace ℝ (Fin n))) (hf k) (hg k)).mp
      (hall k)
  exact congrFun hk η

/-! ## `thm:P15a-uniqueness`, pointwise -/

/-- **`thm:P15a-uniqueness` with the source's own conclusion `f = g`.**

Two solutions of `eq:unreg-profile` in the class `𝒰`, sharing the same equilibrium and the same
datum at `t = 0` and whose coefficient fibres are continuous in the velocity frequency, agree
**at every** `(k, η)`, at every retained multi-index and every time of the horizon.

Route: `Limit.unreg_uniqueness` gives the `coeffMeasure d d`-a.e. equality, and
`Limit.eq_of_ae_eq_coeffMeasure_of_continuous_fibre` upgrades it. No estimate is repeated.

## Why this is a repair and not a new hypothesis out of nowhere

`unreg_uniqueness`' docstring declines exactly this strengthening, because at the time it was
written no coefficient family in this repository was known to be continuous. R8's
`Limit.EpsilonLimitSetup.continuous_limitCoeffRep_freq` is such a family, so `hcont`/`hcont'` are
now discharged by a landed object rather than assumed into vacuity.

Faithfulness: weaker: the conclusion is now the source's literal pointwise equality, but the
statement adds fibrewise continuity of both coefficient families in the velocity frequency, which
the source's class `𝒰` does not carry; every other divergence is `unreg_uniqueness`' own (the class
`UnregClass`, the pair-level licences `UnregDiffLicense`, and the `GATE-H1` energy input `henergy`
as a hypothesis). -/
theorem unreg_uniqueness_pointwise (P : LDParameters d) {q0 T M C_W gamma : ℝ} {N : ℕ}
    {W : LatticeVec d → ℂ} (U U' : UnregProfileSolution P W)
    (CU : UnregClass P W q0 T M C_W gamma N U) (CU' : UnregClass P W q0 T M C_W gamma N U')
    (L : UnregDiffLicense P W q0 T U U') (hT0 : 0 ≤ T)
    (henergy : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      HasDerivAt (fun s => sobolevNormQ q0 (mixedCoeffUncurry ((U.a s - U'.a s) α)) ^ 2)
        (2 * (coeffPairing (sobolevMulCoeff q0 ((U.a t - U'.a t) α))
              (sobolevMulCoeff q0 (unregDiffRhs W t (U.a t) (U'.a t) U.f0 α))).re) t)
    (h0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), U.a 0 α = U'.a 0 α)
    (hcont : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∀ k : LatticeVec d, Continuous fun η : EuclideanSpace ℝ (Fin d) => U.a t α k η)
    (hcont' : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∀ k : LatticeVec d, Continuous fun η : EuclideanSpace ℝ (Fin d) => U'.a t α k η) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), U.a t α k η = U'.a t α k η := by
  classical
  have hae := unreg_uniqueness P U U' CU CU' L hT0 henergy h0
  intro t ht α hα k η
  have heq : mixedCoeffUncurry (U.a t α) = mixedCoeffUncurry (U'.a t α) :=
    eq_of_ae_eq_coeffMeasure_of_continuous_fibre (hcont t ht α hα) (hcont' t ht α hα)
      (hae t ht α hα)
  exact congrFun heq (k, η)

end

end Limit

end LandauDamping
