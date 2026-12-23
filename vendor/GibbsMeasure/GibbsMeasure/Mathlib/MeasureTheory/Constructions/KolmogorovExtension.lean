/-
Copyright (c) 2023 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Peter Pfaffelhuber
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.RegularContent
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
Porting note (Atlas Coelestis, 2026-12-22): the pinned Mathlib now ships
`Mathlib.MeasureTheory.Constructions.KolmogorovExtension`, which declares `projectiveLimit`,
`isProjectiveLimit_projectiveLimit`, `innerRegular_projectiveFamilyContent` and the finite and
probability instances under the same names. This file keeps only the upstream additions built on
top of it: the standard Borel form of the Kolmogorov extension theorem and
`IsProjectiveLimit.isProjectiveMeasureFamily`.
-/

@[expose] public section

open Set

open scoped ENNReal

namespace MeasureTheory

variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ J : Finset ι, Measure (Π j : J, α j)}

section StandardBorel

/-- **Kolmogorov extension theorem, standard Borel version.** A projective family of finite
measures on a family of standard Borel spaces has a unique projective limit. -/
theorem existsUnique_isProjectiveLimit_of_standardBorel {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    {P : ∀ J : Finset ι, Measure (Π j : J, α j)}
    [∀ I, IsFiniteMeasure (P I)] (hP : IsProjectiveMeasureFamily P) :
    ∃! μ : Measure (Π i, α i), IsProjectiveLimit μ P := by
  let : ∀ i, TopologicalSpace (α i) := fun i ↦ (upgradeStandardBorel (α i)).toTopologicalSpace
  have h1 : ∀ i, BorelSpace (α i) := fun i ↦ (upgradeStandardBorel (α i)).toBorelSpace
  have h2 : ∀ i, PolishSpace (α i) := fun i ↦ (upgradeStandardBorel (α i)).toPolishSpace
  exact ⟨projectiveLimit P hP, isProjectiveLimit_projectiveLimit hP,
    fun ν hν ↦ hν.unique (isProjectiveLimit_projectiveLimit hP)⟩

/-- Existence form of `existsUnique_isProjectiveLimit_of_standardBorel`. -/
theorem exists_isProjectiveLimit_of_standardBorel {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, StandardBorelSpace (α i)] {P : ∀ J : Finset ι, Measure (Π j : J, α j)}
    [∀ I, IsFiniteMeasure (P I)] (hP : IsProjectiveMeasureFamily P) :
    ∃ μ : Measure (Π i, α i), IsProjectiveLimit μ P :=
  (existsUnique_isProjectiveLimit_of_standardBorel hP).exists

/-- **Kolmogorov extension theorem, standard Borel version**, as a measure: the projective limit
of a projective family `P` of finite measures on standard Borel spaces. It is characterised by
`isProjectiveLimit_standardBorelProjectiveLimit`, i.e. its marginal on every finite set of
coordinates `J` is `P J`, and it is the only such measure
(`eq_standardBorelProjectiveLimit`).

Unlike `projectiveLimit` this needs no topology on the `α i`: the Polish structure supplied by
`StandardBorelSpace` is chosen internally, so the measure does not depend on a choice the caller
has to make. -/
noncomputable def standardBorelProjectiveLimit {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, StandardBorelSpace (α i)] (P : ∀ J : Finset ι, Measure (Π j : J, α j))
    [∀ I, IsFiniteMeasure (P I)] (hP : IsProjectiveMeasureFamily P) : Measure (Π i, α i) :=
  (exists_isProjectiveLimit_of_standardBorel hP).choose

section

variable {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
  {P : ∀ J : Finset ι, Measure (Π j : J, α j)} [∀ I, IsFiniteMeasure (P I)]

/-- The defining property of `standardBorelProjectiveLimit`: its finite-dimensional marginals
are `P`. -/
theorem isProjectiveLimit_standardBorelProjectiveLimit (hP : IsProjectiveMeasureFamily P) :
    IsProjectiveLimit (standardBorelProjectiveLimit P hP) P :=
  (exists_isProjectiveLimit_of_standardBorel hP).choose_spec

/-- `standardBorelProjectiveLimit P hP` is the *only* measure with marginals `P`. -/
theorem eq_standardBorelProjectiveLimit {μ : Measure (Π i, α i)}
    (hP : IsProjectiveMeasureFamily P) (hμ : IsProjectiveLimit μ P) :
    μ = standardBorelProjectiveLimit P hP :=
  hμ.unique (isProjectiveLimit_standardBorelProjectiveLimit hP)

theorem isFiniteMeasure_standardBorelProjectiveLimit (hP : IsProjectiveMeasureFamily P) :
    IsFiniteMeasure (standardBorelProjectiveLimit P hP) :=
  (isProjectiveLimit_standardBorelProjectiveLimit hP).isFiniteMeasure

theorem isProbabilityMeasure_standardBorelProjectiveLimit [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily P) :
    IsProbabilityMeasure (standardBorelProjectiveLimit P hP) :=
  (isProjectiveLimit_standardBorelProjectiveLimit hP).isProbabilityMeasure

end

end StandardBorel

section ProjectiveLimit

/-- The family of finite-dimensional marginals of a measure is projective: `IsProjectiveLimit`
implies `IsProjectiveMeasureFamily`. -/
theorem IsProjectiveLimit.isProjectiveMeasureFamily {μ : Measure (Π i, α i)}
    (h : IsProjectiveLimit μ P) : IsProjectiveMeasureFamily P := by
  intro I J hJI
  rw [← h I, ← h J, Measure.map_map (Finset.measurable_restrict₂ hJI) I.measurable_restrict,
    Finset.restrict₂_comp_restrict]

end ProjectiveLimit

end MeasureTheory
