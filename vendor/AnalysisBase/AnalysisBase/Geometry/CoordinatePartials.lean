import AnalysisBase.Geometry.Euclidean
import AnalysisBase.Geometry.PeriodicBox
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuous coordinate partials ⇒ Fréchet differentiability on `X d`

The classical C¹ criterion on the sup-normed coordinate space
`Geometry.X d = Fin d → ℝ`, general in the codomain (any real normed space `F`).

**Mathlib does not have this theorem.** Mathlib carries the full `HasLineDerivAt`
API (`Mathlib/Analysis/Calculus/LineDeriv/Basic.lean`) and the codomain-side
`hasFDerivAt_pi''` family, but no theorem deriving `HasFDerivAt` from continuous
*coordinate* partials on a finite-dimensional domain. Everything below the
`coordinatePartialCLM` definition is therefore genuinely new content.

## Contents

* `coordinatePartialCLM z dg` — the candidate derivative `u ↦ ∑ j, u j • dg j z`,
  bundled as a `ContinuousLinearMap`, with its evaluation lemma and its Kronecker
  read-off against `Geometry.coordinateDirection`.
* `hasDerivAt_coordinateSegment`, `norm_coordinateSegmentRemainder_le` — the
  one-coordinate segment estimate: along the `j`-th axis, the increment of `g`
  differs from its linear model by at most `ε · |u j|` whenever `dg j` moves by
  at most `ε` on the segment.
* `hasFDerivAt_of_hasLineDerivAt_coordinates` — **the main theorem**: continuous
  `dg` plus a global line-derivative hypothesis gives `HasFDerivAt g
  (coordinatePartialCLM z dg) z`, by an ε/δ telescope along the `d` coordinate
  axes.
* `fderiv_coordinateDirection`, `hasLineDerivAt_coordinateDirection` — the two
  read-off corollaries.
* `IsGlobalCoordinateDerivative` and `periodic_coordinateDerivative` — the
  `ℂ`-valued global-derivative predicate and the fact that the coordinate
  derivative of a `2π`-periodic function is `2π`-periodic.

## The hypothesis spelling

The directional hypothesis is stated with Mathlib's `HasLineDerivAt ℝ g (dg j x) x
(coordinateDirection j)`. This unfolds **by `def`** to
`HasDerivAt (fun t => g (x + t • coordinateDirection j)) (dg j x) 0`, so it is not
a strengthening or a weakening of the raw spelling — it simply plugs the results
into Mathlib's `lineDeriv` / `LineDifferentiableAt` API for free.

## Norms

`X d` carries the **sup** norm. The two facts used are `Geometry.norm_coordinateDirection`
(`‖e j‖ = 1`) and `norm_le_pi_norm` (`‖u j‖ ≤ ‖u‖`); the telescope's `(d+1)` bookkeeping
depends on both.
-/

namespace Geometry

open scoped BigOperators

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### The candidate derivative -/

/-- The candidate Fréchet derivative of a function on `X d` with codomain `F`,
built from per-coordinate partial-derivative data `dg`. As a linear map it sends
`u ↦ ∑ j, u j • dg j z`. -/
noncomputable def coordinatePartialCLM (z : X d) (dg : Fin d → (X d → F)) :
    X d →L[ℝ] F :=
  ∑ j : Fin d, (ContinuousLinearMap.proj j).smulRight (dg j z)

/-- Evaluation of the candidate derivative: `coordinatePartialCLM z dg u = ∑ j, u j • dg j z`. -/
theorem coordinatePartialCLM_apply (z : X d) (dg : Fin d → (X d → F)) (u : X d) :
    coordinatePartialCLM z dg u = ∑ j : Fin d, u j • dg j z := by
  simp [coordinatePartialCLM, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]

/-- Kronecker read-off: evaluating the candidate derivative at the `j`-th coordinate
direction recovers the `j`-th partial datum `dg j z`. -/
theorem coordinatePartialCLM_coordinateDirection (z : X d) (dg : Fin d → (X d → F))
    (j : Fin d) :
    coordinatePartialCLM z dg (coordinateDirection j) = dg j z := by
  rw [coordinatePartialCLM_apply, Finset.sum_eq_single j]
  · simp [coordinateDirection, Pi.single_eq_same]
  · intro i _ hij
    simp [coordinateDirection, Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-! ### The one-coordinate segment estimate -/

/-- The per-coordinate segment curve `s' ↦ g (z + p + s' • e j) - s' • dg j z` has
derivative `dg j (z + p + s • e j) - dg j z` at every `s`.

The value `dg j (z + p + s • e j)` comes from reparametrizing the *global* line-derivative
hypothesis at the shifted base point `z + p + s • e j`; the subtracted scalar line
contributes the constant `dg j z`. -/
theorem hasDerivAt_coordinateSegment (g : X d → F) (dg : Fin d → (X d → F)) (j : Fin d)
    (hH1 : ∀ x, HasLineDerivAt ℝ g (dg j x) x (coordinateDirection j)) (z p : X d) (s : ℝ) :
    HasDerivAt (fun s' : ℝ => g (z + p + s' • coordinateDirection j) - s' • dg j z)
      (dg j (z + p + s • coordinateDirection j) - dg j z) s := by
  set e := coordinateDirection j with he
  -- Derivative of the `g`-part, obtained by shifting (H1) to base point `z + p + s • e`.
  have hK : HasDerivAt (fun t : ℝ => g ((z + p + s • e) + t • e))
      (dg j (z + p + s • e)) (s - s) := by
    rw [sub_self]
    exact hH1 (z + p + s • e)
  have hσ : HasDerivAt (fun s' : ℝ => s' - s) (1 : ℝ) s := by
    simpa using (hasDerivAt_id s).sub_const s
  have hfun : ((fun t : ℝ => g ((z + p + s • e) + t • e)) ∘ (fun s' : ℝ => s' - s))
      = (fun s' : ℝ => g (z + p + s' • e)) := by
    funext s'
    simp only [Function.comp_apply]
    congr 1
    have hc : s + (s' - s) = s' := by ring
    rw [add_assoc, ← add_smul, hc]
  have hgpart : HasDerivAt (fun s' : ℝ => g (z + p + s' • e)) (dg j (z + p + s • e)) s := by
    have hcomp := HasDerivAt.scomp (h := fun s' : ℝ => s' - s) s hK hσ
    rw [hfun] at hcomp
    simpa using hcomp
  have hlin : HasDerivAt (fun s' : ℝ => s' • dg j z) (dg j z) s := by
    simpa using (hasDerivAt_id s).smul_const (dg j z)
  exact hgpart.sub hlin

/-- Per-coordinate segment remainder estimate. Under the segment bound
`‖dg j (z + p + s • e j) - dg j z‖ ≤ ε` for `s ∈ uIcc 0 (u j)`, the `j`-coordinate
increment of `g` differs from its linear model by at most `ε * |u j|`.

`ε` is deliberately left free: the continuity closure that produces it lives in
`hasFDerivAt_of_hasLineDerivAt_coordinates`. -/
theorem norm_coordinateSegmentRemainder_le (g : X d → F) (dg : Fin d → (X d → F))
    (j : Fin d) (hH1 : ∀ x, HasLineDerivAt ℝ g (dg j x) x (coordinateDirection j))
    (z p u : X d) (ε : ℝ)
    (hbound : ∀ s ∈ Set.uIcc (0 : ℝ) (u j),
      ‖dg j (z + p + s • coordinateDirection j) - dg j z‖ ≤ ε) :
    ‖g (z + p + (u j) • coordinateDirection j) - g (z + p) - (u j) • dg j z‖ ≤ ε * |u j| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s' : ℝ => g (z + p + s' • coordinateDirection j) - s' • dg j z)
    (f' := fun s' : ℝ => dg j (z + p + s' • coordinateDirection j) - dg j z)
    (fun s' _ => (hasDerivAt_coordinateSegment g dg j hH1 z p s').hasDerivWithinAt)
    hbound (convex_uIcc 0 (u j)) Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at hmvt
  rw [sub_right_comm] at hmvt
  exact hmvt

/-! ### Telescoping partial sums along the coordinate axes -/

/-- The `i`-th telescoping increment `u i • e i` (or `0` when the `ℕ`-index `i`
overshoots `d`). -/
private noncomputable def partialSumTerm (u : X d) (i : ℕ) : X d :=
  if h : i < d then u ⟨i, h⟩ • coordinateDirection ⟨i, h⟩ else 0

/-- Partial sum `∑_{i < m} u i • e i`, as an `ℕ`-indexed telescope over `Fin d`. -/
private noncomputable def partialSum (u : X d) (m : ℕ) : X d :=
  ∑ i ∈ Finset.range m, partialSumTerm u i

/-- Linear-model increment `u i • dg i z`, matching `partialSumTerm` index for index. -/
private noncomputable def linTerm (dg : Fin d → (X d → F)) (z u : X d) (i : ℕ) : F :=
  if h : i < d then u ⟨i, h⟩ • dg ⟨i, h⟩ z else 0

private theorem partialSum_zero (u : X d) : partialSum u 0 = 0 := by
  simp only [partialSum, Finset.range_zero, Finset.sum_empty]

private theorem partialSum_succ (u : X d) (m : ℕ) :
    partialSum u (m + 1) = partialSum u m + partialSumTerm u m := by
  simp only [partialSum, Finset.sum_range_succ]

private theorem partialSum_last (u : X d) : partialSum u d = u := by
  simp only [partialSum]
  rw [← Fin.sum_univ_eq_sum_range (partialSumTerm u) d]
  have hcongr : ∀ i : Fin d, partialSumTerm u ↑i = Pi.single i (u i) := by
    intro i
    simp only [partialSumTerm]
    rw [dif_pos i.isLt]
    simp only [coordinateDirection, Fin.eta]
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  simp only [hcongr]
  exact Finset.univ_sum_single u

private theorem norm_partialSumTerm_le (u : X d) (i : ℕ) : ‖partialSumTerm u i‖ ≤ ‖u‖ := by
  simp only [partialSumTerm]
  split
  · rename_i h
    rw [norm_smul, norm_coordinateDirection, mul_one]
    exact norm_le_pi_norm u ⟨i, h⟩
  · rw [norm_zero]
    exact norm_nonneg u

private theorem norm_partialSum_le (u : X d) (m : ℕ) : ‖partialSum u m‖ ≤ (m : ℝ) * ‖u‖ := by
  change ‖∑ i ∈ Finset.range m, partialSumTerm u i‖ ≤ (m : ℝ) * ‖u‖
  calc ‖∑ i ∈ Finset.range m, partialSumTerm u i‖
      ≤ ∑ i ∈ Finset.range m, ‖partialSumTerm u i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range m, ‖u‖ :=
        Finset.sum_le_sum (fun i _ => norm_partialSumTerm_le u i)
    _ = (m : ℝ) * ‖u‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### The main theorem -/

/-- **Continuous coordinate partials imply Fréchet differentiability**, on the
sup-normed space `X d = Fin d → ℝ` and general in the codomain `F`.

Given per-coordinate partial data `dg` satisfying the *global* line-derivative
hypothesis (H1) `∀ j x, HasLineDerivAt ℝ g (dg j x) x (coordinateDirection j)` and
the continuity hypothesis (H2) `∀ j, Continuous (dg j)`, the function `g` is Fréchet
differentiable at every point `z`, with derivative the candidate coordinate map
`coordinatePartialCLM z dg`.

Mathlib has no version of this statement; the proof is an ε/δ telescope along the
`d` coordinate axes, with `ε' = c/(d+1)` and ball radius `δ/(d+1)`. -/
theorem hasFDerivAt_of_hasLineDerivAt_coordinates (g : X d → F) (dg : Fin d → (X d → F))
    (hH1 : ∀ (j : Fin d) (x : X d), HasLineDerivAt ℝ g (dg j x) x (coordinateDirection j))
    (hH2 : ∀ j : Fin d, Continuous (dg j)) (z : X d) :
    HasFDerivAt g (coordinatePartialCLM z dg) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set ε' : ℝ := c / ((d : ℝ) + 1) with hε'def
  have hdpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hε' : 0 < ε' := by rw [hε'def]; exact div_pos hc hdpos
  have hε'mul : ε' * ((d : ℝ) + 1) = c := by
    rw [hε'def]; exact div_mul_cancel₀ c (ne_of_gt hdpos)
  -- (S4) one uniform-continuity ball `δ`, valid simultaneously for all `d` coordinates.
  have hcont : ∀ j : Fin d, ∀ᶠ x in nhds z, ‖dg j x - dg j z‖ ≤ ε' := by
    intro j
    have h := Metric.tendsto_nhds.mp ((hH2 j).tendsto z) ε' hε'
    filter_upwards [h] with x hx
    rw [← dist_eq_norm]
    exact hx.le
  have hall : ∀ᶠ x in nhds z, ∀ j : Fin d, ‖dg j x - dg j z‖ ≤ ε' :=
    Filter.eventually_all.mpr hcont
  rw [Metric.eventually_nhds_iff] at hall
  obtain ⟨δ, hδ, hballz⟩ := hall
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ / ((d : ℝ) + 1), div_pos hδ hdpos, ?_⟩
  intro u hu
  rw [dist_eq_norm, sub_zero] at hu
  -- (S1) the linear part, re-indexed as a `Finset.range d` sum matching the telescope.
  have hLu : coordinatePartialCLM z dg u = ∑ i ∈ Finset.range d, linTerm dg z u i := by
    rw [coordinatePartialCLM_apply, ← Fin.sum_univ_eq_sum_range (linTerm dg z u) d]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [linTerm]
    rw [dif_pos i.isLt, Fin.eta]
  -- (S1) the telescoping identity for the full increment.
  have hrem : (∑ i ∈ Finset.range d,
        (g (z + partialSum u (i + 1)) - g (z + partialSum u i) - linTerm dg z u i))
      = g (z + u) - g z - coordinatePartialCLM z dg u := by
    have htel : (∑ i ∈ Finset.range d,
          (g (z + partialSum u (i + 1)) - g (z + partialSum u i)))
        = g (z + partialSum u d) - g (z + partialSum u 0) :=
      Finset.sum_range_sub (fun m => g (z + partialSum u m)) d
    rw [Finset.sum_sub_distrib, htel, partialSum_last, partialSum_zero, add_zero, ← hLu]
  change ‖g (z + u) - g z - coordinatePartialCLM z dg u‖ ≤ c * ‖u‖
  rw [← hrem]
  -- (S5) sum the `d` per-coordinate segment bounds.
  calc ‖∑ i ∈ Finset.range d,
        (g (z + partialSum u (i + 1)) - g (z + partialSum u i) - linTerm dg z u i)‖
      ≤ ∑ i ∈ Finset.range d,
          ‖g (z + partialSum u (i + 1)) - g (z + partialSum u i) - linTerm dg z u i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range d, ε' * ‖u‖ :=
        Finset.sum_le_sum (fun i hi => by
          have hi' : i < d := Finset.mem_range.mp hi
          have hterm : partialSumTerm u i = u ⟨i, hi'⟩ • coordinateDirection ⟨i, hi'⟩ := by
            simp only [partialSumTerm]; rw [dif_pos hi']
          have hlin : linTerm dg z u i = u ⟨i, hi'⟩ • dg ⟨i, hi'⟩ z := by
            simp only [linTerm]; rw [dif_pos hi']
          rw [partialSum_succ, hterm, hlin, ← add_assoc]
          have hbnd : ∀ s ∈ Set.uIcc (0 : ℝ) (u ⟨i, hi'⟩),
              ‖dg ⟨i, hi'⟩ (z + partialSum u i + s • coordinateDirection ⟨i, hi'⟩)
                - dg ⟨i, hi'⟩ z‖ ≤ ε' := by
            intro s hs
            have hsabs : |s| ≤ ‖u‖ := by
              have hsle : |s| ≤ |u ⟨i, hi'⟩| := by
                rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [abs_of_nonneg h1]; exact h2.trans (le_abs_self _)
                · rw [abs_of_nonpos h2]; exact (neg_le_neg h1).trans (neg_le_abs _)
              calc |s| ≤ |u ⟨i, hi'⟩| := hsle
                _ = ‖u ⟨i, hi'⟩‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖u‖ := norm_le_pi_norm u ⟨i, hi'⟩
            have hxdist :
                dist (z + partialSum u i + s • coordinateDirection ⟨i, hi'⟩) z < δ := by
              rw [dist_eq_norm,
                show (z + partialSum u i + s • coordinateDirection ⟨i, hi'⟩) - z
                  = partialSum u i + s • coordinateDirection ⟨i, hi'⟩ from by abel]
              calc ‖partialSum u i + s • coordinateDirection ⟨i, hi'⟩‖
                  ≤ ‖partialSum u i‖ + ‖s • coordinateDirection ⟨i, hi'⟩‖ := norm_add_le _ _
                _ ≤ (d : ℝ) * ‖u‖ + ‖u‖ := by
                    refine add_le_add ?_ ?_
                    · calc ‖partialSum u i‖ ≤ (i : ℝ) * ‖u‖ := norm_partialSum_le u i
                        _ ≤ (d : ℝ) * ‖u‖ :=
                            mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hi')
                              (norm_nonneg u)
                    · rw [norm_smul, norm_coordinateDirection, mul_one, Real.norm_eq_abs]
                      exact hsabs
                _ = ((d : ℝ) + 1) * ‖u‖ := by ring
                _ < δ := by
                    have h1 : ((d : ℝ) + 1) * ‖u‖ < ((d : ℝ) + 1) * (δ / ((d : ℝ) + 1)) :=
                      mul_lt_mul_of_pos_left hu hdpos
                    have h2 : ((d : ℝ) + 1) * (δ / ((d : ℝ) + 1)) = δ := by
                      rw [mul_comm]; exact div_mul_cancel₀ δ (ne_of_gt hdpos)
                    rwa [h2] at h1
            exact hballz hxdist ⟨i, hi'⟩
          calc ‖g (z + partialSum u i + u ⟨i, hi'⟩ • coordinateDirection ⟨i, hi'⟩)
                  - g (z + partialSum u i) - u ⟨i, hi'⟩ • dg ⟨i, hi'⟩ z‖
              ≤ ε' * |u ⟨i, hi'⟩| :=
                norm_coordinateSegmentRemainder_le g dg ⟨i, hi'⟩ (hH1 ⟨i, hi'⟩) z
                  (partialSum u i) u ε' hbnd
            _ ≤ ε' * ‖u‖ := by
                refine mul_le_mul_of_nonneg_left ?_ hε'.le
                rw [← Real.norm_eq_abs]
                exact norm_le_pi_norm u ⟨i, hi'⟩)
    _ = (d : ℝ) * (ε' * ‖u‖) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ c * ‖u‖ := by
        have hexp : c * ‖u‖ = (d : ℝ) * (ε' * ‖u‖) + ε' * ‖u‖ := by
          rw [← hε'mul]; ring
        have hnn : (0 : ℝ) ≤ ε' * ‖u‖ := mul_nonneg hε'.le (norm_nonneg u)
        rw [hexp]; linarith

/-! ### Read-off corollaries -/

/-- Under (H1)–(H2) the Fréchet derivative of `g` at `z` reads off the `j`-th
coordinate partial in the `j`-th coordinate direction. -/
theorem fderiv_coordinateDirection (g : X d → F) (dg : Fin d → (X d → F))
    (hH1 : ∀ (j : Fin d) (x : X d), HasLineDerivAt ℝ g (dg j x) x (coordinateDirection j))
    (hH2 : ∀ j : Fin d, Continuous (dg j)) (z : X d) (j : Fin d) :
    fderiv ℝ g z (coordinateDirection j) = dg j z := by
  rw [(hasFDerivAt_of_hasLineDerivAt_coordinates g dg hH1 hH2 z).fderiv]
  exact coordinatePartialCLM_coordinateDirection z dg j

/-- Directional convenience form of the main theorem.

Deliberately routed through the Fréchet derivative rather than being `hH1 j z`, so
that the `fderiv` read-off stays the single source of truth for the value. -/
theorem hasLineDerivAt_coordinateDirection (g : X d → F) (dg : Fin d → (X d → F))
    (hH1 : ∀ (j : Fin d) (x : X d), HasLineDerivAt ℝ g (dg j x) x (coordinateDirection j))
    (hH2 : ∀ j : Fin d, Continuous (dg j)) (z : X d) (j : Fin d) :
    HasLineDerivAt ℝ g (dg j z) z (coordinateDirection j) := by
  have h := (hasFDerivAt_of_hasLineDerivAt_coordinates g dg hH1 hH2 z).hasLineDerivAt
    (𝕜 := ℝ) (coordinateDirection j)
  rwa [coordinatePartialCLM_coordinateDirection] at h

/-! ### The periodic `ℂ`-valued surface -/

/-- `df` is a global `j`-th coordinate derivative of `f`: at every base point `x`,
the line `t ↦ f (x + t • e j)` has derivative `df x` at `0`. -/
def IsGlobalCoordinateDerivative {d : ℕ} (j : Fin d) (f df : X d → ℂ) : Prop :=
  ∀ x, HasLineDerivAt ℝ f (df x) x (coordinateDirection j)

/-- The coordinate derivative of a `2π`-periodic function is itself `2π`-periodic. -/
theorem periodic_coordinateDerivative {d : ℕ} (j : Fin d) (f df : X d → ℂ)
    (hfper : PeriodicBox.PeriodicX2pi f) (hderiv : IsGlobalCoordinateDerivative j f df) :
    PeriodicBox.PeriodicX2pi df := by
  intro m x
  -- Along the `j`-axis the shifted line is the unshifted line, by periodicity of `f`.
  have hline : (fun t : ℝ => f ((x + PeriodicBox.twoPiShift m) + t • coordinateDirection j))
      = fun t : ℝ => f (x + t • coordinateDirection j) := by
    funext t
    have hrearrange :
        (x + PeriodicBox.twoPiShift m) + t • coordinateDirection j
          = (x + t • coordinateDirection j) + PeriodicBox.twoPiShift m :=
      add_right_comm _ _ _
    rw [hrearrange, hfper m]
  have hshift := hderiv (x + PeriodicBox.twoPiShift m)
  rw [HasLineDerivAt, hline] at hshift
  exact hshift.unique (hderiv x)

end Geometry
