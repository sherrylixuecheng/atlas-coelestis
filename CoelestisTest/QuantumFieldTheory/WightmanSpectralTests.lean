import Coelestis.QuantumFieldTheory.WightmanSpectralTests

/-! # QF-09 · Smooth momentum tests for a single-momentum spectral measure

Witness (W) for `wightman_forward_cone_of_distribution_tests`: in `1 + 1` dimensions
(`E = ℝ`, `H = ℂ`) the projection-valued measure `P` concentrated at the momentum
`p₀ = (1, 0)` inside the closed forward cone, the generating set `{1}` (whose span is all of
`ℂ`), and the momentum-space distribution `D v f = ‖v‖² f(p₀)`. The Fourier identification holds
because the scalar measure of `1` is the Dirac mass at `p₀`, and every test supported in the
open complement of the cone vanishes at `p₀`. The smooth-test lemma is also applied to a unit
atom at `1` against the open half-line `(-∞, 0)`.

Known answers (K): the scalar measure `P.assoc 1` is the Dirac mass at `p₀`; the forbidden
projection `P({‖p.2‖ > p.1})` is `0`, while the projection of the closed cone is `1`.
-/

open MeasureTheory Set Coelestis.QuantumFieldTheory Hilbert6.Spectral
open scoped ContDiff Classical

/-- The momentum `p₀ = (1, 0)` of a single massive particle at rest. -/
private def restMomentum : ℝ × ℝ := (1, 0)

/-- The projection-valued measure on `ℂ` concentrated at `p₀`. -/
private noncomputable def pointPVM : ProjectionValuedMeasure (ℝ × ℝ) ℂ where
  toFun S := if MeasurableSet S ∧ restMomentum ∈ S then 1 else 0
  isStarProjection' S := by
    split_ifs
    · exact IsStarProjection.one _
    · exact IsStarProjection.zero _
  notMeasurable' S hS := by simp [hS]
  univ' := by simp
  hasSum' E hE hDisj v := by
    have hU : MeasurableSet (⋃ j, E j) := MeasurableSet.iUnion hE
    by_cases hmem : restMomentum ∈ ⋃ j, E j
    · obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hmem
      have hterm : (fun j => (if MeasurableSet (E j) ∧ restMomentum ∈ E j then
          (1 : ℂ →L[ℂ] ℂ) else 0) v) = fun j => if j = j₀ then v else 0 := by
        funext j
        by_cases hj : j = j₀
        · subst hj; simp [hE j, hj₀]
        · have hnot : restMomentum ∉ E j := fun h =>
            (hDisj hj).le_bot ⟨h, hj₀⟩
          simp [hj, hnot]
      simp only [hU, hmem, and_self, ite_true, one_apply_eq_self]
      rw [hterm]
      exact hasSum_ite_eq j₀ v
    · have hterm : ∀ j, (if MeasurableSet (E j) ∧ restMomentum ∈ E j then
          (1 : ℂ →L[ℂ] ℂ) else 0) v = 0 := by
        intro j
        have hnot : restMomentum ∉ E j := fun h => hmem (mem_iUnion.mpr ⟨j, h⟩)
        simp [hnot]
      simp only [hmem, and_false, ite_false, zero_apply, hterm]
      exact hasSum_zero
  inter' E F hE hF := by
    by_cases h₁ : restMomentum ∈ E <;> by_cases h₂ : restMomentum ∈ F <;>
      simp [hE, hF, hE.inter hF, h₁, h₂]

private theorem pointPVM_apply (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    pointPVM S = if restMomentum ∈ S then 1 else 0 := by
  change (if MeasurableSet S ∧ restMomentum ∈ S then _ else _) = _
  simp [hS]

-- Known answer: the scalar spectral measure of `1` is the Dirac mass at `p₀`.
private theorem pointPVM_assoc_one : pointPVM.assoc (1 : ℂ) = Measure.dirac restMomentum := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ProjectionValuedMeasure.assoc_apply _ _ hS, pointPVM_apply S hS, Measure.dirac_apply' _ hS]
  by_cases h : restMomentum ∈ S <;> simp [h]

private def forbidden : Set (ℝ × ℝ) := {p : ℝ × ℝ | ‖p.2‖ ≤ p.1}ᶜ

private theorem rest_not_forbidden : restMomentum ∉ forbidden := by
  simp [forbidden, restMomentum]

private theorem forbidden_measurable : MeasurableSet forbidden :=
  (isClosed_le (continuous_norm.comp continuous_snd) continuous_fst).measurableSet.compl

-- Known answer: the forbidden projection is `0` and the closed-cone projection is `1`.
example : pointPVM forbidden = 0 ∧ pointPVM forbiddenᶜ = 1 := by
  rw [pointPVM_apply _ forbidden_measurable, pointPVM_apply _ forbidden_measurable.compl]
  simp [rest_not_forbidden]

-- Witness: dense generating vector, Fourier identification and vanishing tests.
example : pointPVM ({p : ℝ × ℝ | ‖p.2‖ ≤ p.1}ᶜ) = 0 := by
  refine wightman_forward_cone_of_distribution_tests pointPVM {(1 : ℂ)} ?_
    (fun v f => ‖v‖ ^ 2 * f restMomentum) ?_ ?_
  · have hspan : (Submodule.span ℂ {(1 : ℂ)} : Set ℂ) = univ := by
      ext z
      simp only [SetLike.mem_coe, mem_univ, iff_true]
      exact Submodule.mem_span_singleton.mpr ⟨z, by simp⟩
    rw [hspan]; exact dense_univ
  · intro v hv f hf _
    rw [mem_singleton_iff.mp hv, pointPVM_assoc_one,
      integral_dirac' f _ hf.continuous.measurable.stronglyMeasurable]
    simp
  · intro v _ f _ _ hsupp
    have hz : f restMomentum = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => rest_not_forbidden (hsupp h)
    simp [hz]

-- Witness of the smooth-test lemma: a unit atom at `1` is invisible on `(-∞, 0)`.
example : Measure.dirac (1 : ℝ) (Iio 0) = 0 := by
  refine wightman_smooth_tests_measure_zero (Measure.dirac (1 : ℝ)) (Iio 0)
    isOpen_Iio ?_
  intro f hf _ hs
  rw [integral_dirac' f 1 hf.continuous.measurable.stronglyMeasurable]
  by_contra h
  have hOne : (1 : ℝ) ∈ Function.support f := h
  have hlt : (1 : ℝ) < 0 := hs (subset_tsupport f hOne)
  norm_num at hlt
