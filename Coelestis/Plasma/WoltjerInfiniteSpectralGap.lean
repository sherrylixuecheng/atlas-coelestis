import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-!
# Fixed-helicity energy and stability for infinite diagonal curl modes (PL-12)

The real orthonormal mode representation is supplied, with square-summable
amplitudes and uniformly bounded signed inverse curl eigenvalues. In unit
permeability, the sum of the squared amplitudes is twice the magnetic energy,
and the eigenvalue-weighted sum is helicity. Subtracting gives a summable
nonnegative gap density. Finiteness of the modes with weight at least half the
positive upper edge also gives uniform control of the squared mass away from
the top eigenspace. Construction and completeness of modes on a physical
domain are outside this result.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

private theorem woltjer_summable_helicity {ι : Type*}
    (weight amplitude : ι → ℝ) {M : ℝ} (hBound : ∀ i, |weight i| ≤ M)
    (hEnergy : Summable (fun i ↦ amplitude i ^ 2)) :
    Summable (fun i ↦ weight i * amplitude i ^ 2) := by
  apply (hEnergy.mul_left M).of_norm_bounded
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (amplitude i))]
  exact mul_le_mul_of_nonneg_right (hBound i) (sq_nonneg _)

private theorem woltjer_summable_deficit {ι : Type*}
    (weight amplitude : ι → ℝ) (L : ℝ) {M : ℝ} (hBound : ∀ i, |weight i| ≤ M)
    (hEnergy : Summable (fun i ↦ amplitude i ^ 2)) :
    Summable (fun i ↦ (L - weight i) * amplitude i ^ 2) := by
  simpa only [sub_mul] using (hEnergy.mul_left L).sub
    (woltjer_summable_helicity weight amplitude hBound hEnergy)

private theorem woltjer_tsum_deficit {ι : Type*}
    (weight amplitude : ι → ℝ) (L : ℝ) {M : ℝ} (hBound : ∀ i, |weight i| ≤ M)
    (hEnergy : Summable (fun i ↦ amplitude i ^ 2)) :
    (∑' i, (L - weight i) * amplitude i ^ 2) =
      L * (∑' i, amplitude i ^ 2) - ∑' i, weight i * amplitude i ^ 2 := by
  simp only [sub_mul]
  rw [Summable.tsum_sub (hEnergy.mul_left L)
    (woltjer_summable_helicity weight amplitude hBound hEnergy), tsum_mul_left]

/-- The infinite-mode energy bound is sharp only on the maximizing modes. -/
theorem woltjer_infinite_energy_rigidity {ι : Type*}
    (weight amplitude : ι → ℝ) {L M : ℝ} (hL : 0 < L)
    (hUpper : ∀ i, weight i ≤ L) (hBound : ∀ i, |weight i| ≤ M)
    (hEnergy : Summable (fun i ↦ amplitude i ^ 2)) :
    (∑' i, weight i * amplitude i ^ 2) / L ≤ ∑' i, amplitude i ^ 2 ∧
    ((∑' i, weight i * amplitude i ^ 2) / L = ∑' i, amplitude i ^ 2 ↔
      ∀ i, weight i < L → amplitude i = 0) := by
  have hGap := woltjer_tsum_deficit weight amplitude L hBound hEnergy
  have hNonneg (i : ι) : 0 ≤ (L - weight i) * amplitude i ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hUpper i)) (sq_nonneg _)
  constructor
  · apply (div_le_iff₀ hL).mpr
    have hSum : 0 ≤ ∑' i, (L - weight i) * amplitude i ^ 2 := tsum_nonneg hNonneg
    rw [hGap] at hSum
    linarith [mul_comm L (∑' i, amplitude i ^ 2)]
  · rw [div_eq_iff hL.ne']
    constructor
    · intro hEqual i hStrict
      by_contra hAmplitude
      have hTerm := mul_pos (sub_pos.mpr hStrict) (sq_pos_of_ne_zero hAmplitude)
      have hSum :=
        (woltjer_summable_deficit weight amplitude L hBound hEnergy).tsum_pos hNonneg i hTerm
      rw [hGap] at hSum
      linarith [mul_comm L (∑' i, amplitude i ^ 2)]
    · intro hTop
      have hTerm (i : ι) : (L - weight i) * amplitude i ^ 2 = 0 := by
        rcases lt_or_eq_of_le (hUpper i) with hStrict | hEqual
        · simp [hTop i hStrict]
        · simp [hEqual]
      have hSum : (∑' i, (L - weight i) * amplitude i ^ 2) = 0 := by
        simp [hTerm]
      rw [hGap] at hSum
      linarith [mul_comm L (∑' i, amplitude i ^ 2)]

/-- Finite high-weight superlevels give a uniform energy penalty for mass
strictly below the top weight. The penalty is independent of the amplitudes. -/
theorem woltjer_infinite_gap_controls_subtop_mass {ι : Type*}
    (weight : ι → ℝ) {L M : ℝ} (hL : 0 < L)
    (hUpper : ∀ i, weight i ≤ L) (hBound : ∀ i, |weight i| ≤ M)
    (hHigh : {i | L / 2 ≤ weight i}.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ amplitude : ι → ℝ,
      Summable (fun i ↦ amplitude i ^ 2) →
      δ * (∑' i : {i // weight i < L}, amplitude i ^ 2) ≤
        L * (∑' i, amplitude i ^ 2) - ∑' i, weight i * amplitude i ^ 2 := by
  classical
  let highSubtop : Set ι := {i | L / 2 ≤ weight i ∧ weight i < L}
  have hFinite : highSubtop.Finite := hHigh.subset fun _ hi ↦ hi.1
  have hGapSize : ∃ δ : ℝ, 0 < δ ∧ ∀ i, weight i < L → δ ≤ L - weight i := by
    by_cases hNonempty : highSubtop.Nonempty
    · obtain ⟨j, hj, hMin⟩ := highSubtop.exists_min_image (fun i ↦ L - weight i)
        hFinite hNonempty
      refine ⟨min (L / 2) (L - weight j), lt_min (by positivity) (sub_pos.mpr hj.2), ?_⟩
      intro i hi
      by_cases hHighWeight : L / 2 ≤ weight i
      · exact (min_le_right _ _).trans (hMin i ⟨hHighWeight, hi⟩)
      · exact (min_le_left _ _).trans (by linarith [lt_of_not_ge hHighWeight])
    · refine ⟨L / 2, by positivity, ?_⟩
      intro i hi
      have hLow : ¬ L / 2 ≤ weight i := fun hHighWeight ↦ hNonempty ⟨i, hHighWeight, hi⟩
      linarith [lt_of_not_ge hLow]
  obtain ⟨δ, hδ, hSep⟩ := hGapSize
  refine ⟨δ, hδ, ?_⟩
  intro amplitude hEnergy
  have hSubtop :
      (∑' i : {i // weight i < L}, amplitude i ^ 2) =
        ∑' i, {j | weight j < L}.indicator (fun j ↦ amplitude j ^ 2) i := by
    simpa only [Set.coe_ofPred] using
      (tsum_subtype {i | weight i < L} (fun i ↦ amplitude i ^ 2))
  rw [hSubtop, ← tsum_mul_left, ← woltjer_tsum_deficit weight amplitude L hBound hEnergy]
  have hMasked : Summable
      ({i | weight i < L}.indicator (fun i ↦ amplitude i ^ 2)) := by
    apply hEnergy.of_norm_bounded
    intro i
    by_cases hi : weight i < L
    · rw [Set.indicator_of_mem hi, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    · rw [Set.indicator_of_notMem hi, norm_zero]
      exact sq_nonneg _
  refine (hMasked.mul_left δ).tsum_le_tsum ?_
    (woltjer_summable_deficit weight amplitude L hBound hEnergy)
  intro i
  by_cases hi : weight i < L
  · rw [Set.indicator_of_mem hi]
    exact mul_le_mul_of_nonneg_right (hSep i hi) (sq_nonneg _)
  · rw [Set.indicator_of_notMem hi, mul_zero]
    exact mul_nonneg (sub_nonneg.mpr (hUpper i)) (sq_nonneg _)

end Coelestis.Plasma
