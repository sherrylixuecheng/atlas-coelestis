import Coelestis.CriticalPhenomena.FSSInfiniteVolumeLimit
import Coelestis.CriticalPhenomena.FSSInfiniteVolumeBoxDLR
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent

/-!
# CP-18 · The symmetry-broken state of the infinite-volume O(N) limit is a Gibbs state

**Theory.** Fröhlich–Simon–Spencer (1976): at low temperature in `d ≥ 3` the infinite-volume
O(N) model has a Gibbs state with nonzero magnetization. CP-18.11 obtains a translation-invariant
state with nonzero magnetization by conditioning the infinite-volume limit `μ` on a
translation-invariant event `A` (`μ(·|A)`); CP-18.14 shows that `μ` satisfies the DLR equation in
every finite volume. This file shows that `μ(·|A)` also satisfies the DLR equation in every
finite volume for bounded measurable observables, i.e. it is a Gibbs state of the
nearest-neighbour O(N) specification.

**Setting and assumptions.** As in CP-18.14: unit spins, `β ≥ 0`, a weak limit `μ` of the
extended torus states along a strictly monotone subsequence of sides, together with the block
long-range-order bound used by CP-18.11 (supplied for the CP-18.4 limit by CP-18.4 itself), and
`d ≥ 1` (needed to move a cylinder event away from a finite volume by a translation).

**Proof sketch.** If an event `B` does not depend on the spins in `Λ`, then
`γ_Λ(F·1_B) = 1_B·γ_Λ F`, so CP-18.14 gives `∫_B F dμ = ∫_B γ_Λ F dμ`. A translation-invariant
event `A` is approximated in `μ`-measure by a cylinder event (measurable cylinders form a ring
generating the σ-algebra); translating the cylinder far from `Λ` keeps the approximation, by the
translation invariance of `μ` (CP-18.5) and of `A`, and makes it independent of the spins in `Λ`.
Since `F` and `γ_Λ F` are bounded by the same constant, `|∫_A F − ∫_A γ_Λ F| ≤ 2‖F‖ε` for every
`ε > 0`. Dividing by `μ(A)` gives the DLR equation for `μ(·|A)`.

**Not covered.** Extremality or ergodicity of `μ(·|A)`, the vanishing-field limit, and the
independence of the subsequence.

Catalogue: CP-18.15.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped symmDiff

namespace Coelestis.CriticalPhenomena

variable {d : ℕ}

/-- The specification preserves a bound `|F| ≤ C`. -/
private theorem fssCD_kernel_abs_le {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (β : ℝ) (Λ : Finset (Fin d → ℤ)) {F : fssIVConfig d N → ℝ} {C : ℝ}
    (hFC : ∀ ω, |F ω| ≤ C) (η : fssIVConfig d N) :
    |fssIVBoxKernel μ₀ σ β Λ F η| ≤ C := by
  have := fssBox_prior_finite μ₀ σ Λ
  have hU : Continuous fun b : (z : Λ) → Fin N → Set.Icc (-1 : ℝ) 1 =>
      Function.updateFinset η Λ b :=
    (fssBox_continuous_update Λ).comp (continuous_const.prodMk continuous_id)
  have heC : Continuous fun b => Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b)) :=
    Real.continuous_exp.comp ((fssBox_energy_continuous β Λ).comp hU).neg
  have hZ := fssBox_den_pos μ₀ hσm β Λ η
  have hint := fssBox_prior_integrable μ₀ σ Λ heC
  unfold fssIVBoxKernel
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ, ← integral_const_mul]
  calc |∫ b, F (Function.updateFinset η Λ b) *
          Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b)) ∂fssIVBoxPrior μ₀ σ Λ|
      ≤ ∫ b, ‖F (Function.updateFinset η Λ b) *
          Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b))‖ ∂fssIVBoxPrior μ₀ σ Λ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ b, C * Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b))
          ∂fssIVBoxPrior μ₀ σ Λ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hint.const_mul C) (Filter.Eventually.of_forall fun b => ?_)
        show ‖_‖ ≤ C * _
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hFC _) (Real.exp_pos _).le

/-- The specification of a measurable observable is measurable. -/
private theorem fssCD_kernel_measurable {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] (σ : S → Fin N → ℝ) (β : ℝ)
    (Λ : Finset (Fin d → ℤ)) {F : fssIVConfig d N → ℝ} (hFm : Measurable F) :
    Measurable (fssIVBoxKernel μ₀ σ β Λ F) := by
  have := fssBox_prior_finite μ₀ σ Λ
  have hUm : Measurable fun p : fssIVConfig d N × ((z : Λ) → Fin N → Set.Icc (-1 : ℝ) 1) =>
      Function.updateFinset p.1 Λ p.2 := measurable_updateFinset'
  have hEm : Measurable (fssIVBoxEnergy (N := N) β Λ) := (fssBox_energy_continuous β Λ).measurable
  have hnum : Measurable fun η : fssIVConfig d N =>
      ∫ b, F (Function.updateFinset η Λ b) *
        Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b)) ∂fssIVBoxPrior μ₀ σ Λ :=
    ((hFm.comp hUm).mul (Real.measurable_exp.comp (hEm.comp hUm).neg)).stronglyMeasurable
      |>.integral_prod_right' |>.measurable
  exact hnum.div (fssBox_den_continuous μ₀ σ β Λ).measurable

/-- For an event not depending on the spins in `Λ`, `γ_Λ (1_B F) = 1_B γ_Λ F`. -/
private theorem fssCD_kernel_indicator {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) (σ : S → Fin N → ℝ) (β : ℝ) (Λ : Finset (Fin d → ℤ))
    (F : fssIVConfig d N → ℝ) {B : Set (fssIVConfig d N)}
    (hB : ∀ η b, Function.updateFinset η Λ b ∈ B ↔ η ∈ B) (η : fssIVConfig d N) :
    fssIVBoxKernel μ₀ σ β Λ (B.indicator F) η = B.indicator (fssIVBoxKernel μ₀ σ β Λ F) η := by
  by_cases hη : η ∈ B
  · rw [Set.indicator_of_mem hη]
    unfold fssIVBoxKernel
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    simp only [Set.indicator_of_mem ((hB η b).mpr hη)]
  · rw [Set.indicator_of_notMem hη]
    have h0 : ∀ b, B.indicator F (Function.updateFinset η Λ b) = 0 := fun b =>
      Set.indicator_of_notMem (fun h => hη ((hB η b).mp h)) _
    unfold fssIVBoxKernel
    simp only [h0, zero_mul, integral_zero, zero_div]

/-- Set-integral DLR identity on an event not depending on the spins in `Λ`. -/
private theorem fssCD_setDLR {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) (σ : S → Fin N → ℝ) (β : ℝ) (μ : Measure (fssIVConfig d N))
    (Λ : Finset (Fin d → ℤ))
    (hDLR : ∀ F : fssIVConfig d N → ℝ, Measurable F → ∀ C : ℝ, (∀ ω, |F ω| ≤ C) →
      ∫ ω, F ω ∂μ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂μ)
    {B : Set (fssIVConfig d N)} (hBm : MeasurableSet B)
    (hB : ∀ η b, Function.updateFinset η Λ b ∈ B ↔ η ∈ B)
    {F : fssIVConfig d N → ℝ} (hFm : Measurable F) {C : ℝ} (hFC : ∀ ω, |F ω| ≤ C) :
    ∫ ω in B, F ω ∂μ = ∫ ω in B, fssIVBoxKernel μ₀ σ β Λ F ω ∂μ := by
  rw [← integral_indicator hBm, ← integral_indicator hBm,
    hDLR (B.indicator F) (hFm.indicator hBm) C fun ω => ?_]
  · congr 1
    funext η
    exact fssCD_kernel_indicator μ₀ σ β Λ F hB η
  · by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]; exact hFC ω
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact (abs_nonneg _).trans (hFC ω)

/-- `|∫_A g − ∫_B g| ≤ C μ(B ∆ A)` for `|g| ≤ C`. -/
private theorem fssCD_setIntegral_sub_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {g : α → ℝ} (hgm : Measurable g) {C : ℝ} (hgC : ∀ ω, |g ω| ≤ C)
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |∫ ω in A, g ω ∂μ - ∫ ω in B, g ω ∂μ| ≤ C * μ.real (B ∆ A) := by
  have hint : ∀ X : Set α, MeasurableSet X → Integrable (X.indicator g) μ := fun X hX =>
    Integrable.of_bound (hgm.indicator hX).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        by_cases hω : ω ∈ X
        · rw [Set.indicator_of_mem hω]; exact hgC ω
        · rw [Set.indicator_of_notMem hω, abs_zero]; exact (abs_nonneg _).trans (hgC ω))
  rw [← integral_indicator hA, ← integral_indicator hB, ← integral_sub (hint A hA) (hint B hB),
    ← Real.norm_eq_abs, mul_comm, ← smul_eq_mul, ← integral_indicator_const C (hB.symmDiff hA)]
  refine norm_integral_le_of_norm_le ((integrable_const C).indicator (hB.symmDiff hA))
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;>
    simp [Set.indicator, hωA, hωB, Set.mem_symmDiff, hgC, abs_neg]

private theorem fssCD_coord_le (A : Finset (Fin d → ℤ)) {z : Fin d → ℤ} (hz : z ∈ A) (i : Fin d) :
    |z i| ≤ ((∑ z ∈ A, ∑ i, (z i).natAbs : ℕ) : ℤ) := by
  rw [Int.abs_eq_natAbs]
  have h1 : (z i).natAbs ≤ ∑ i, (z i).natAbs :=
    Finset.single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h2 : ∑ i, (z i).natAbs ≤ ∑ z ∈ A, ∑ i, (z i).natAbs :=
    Finset.single_le_sum (f := fun z : Fin d → ℤ => ∑ i, (z i).natAbs)
      (fun _ _ => Nat.zero_le _) hz
  exact_mod_cast h1.trans h2

/-- A translation-invariant event is approximated in measure by events that do not depend on
the spins in `Λ`. -/
private theorem fssCD_approx {N : ℕ} (hd : 0 < d) (μ : Measure (fssIVConfig d N))
    [IsProbabilityMeasure μ] (hinv : ∀ t : Fin d → ℤ, μ.map (fun ω z => ω (z + t)) = μ)
    {A : Set (fssIVConfig d N)} (hAm : MeasurableSet A)
    (hA : ∀ t : Fin d → ℤ, (fun ω z => ω (z + t)) ⁻¹' A =ᵐ[μ] A)
    (Λ : Finset (Fin d → ℤ)) {ε : ENNReal} (hε : 0 < ε) :
    ∃ B : Set (fssIVConfig d N), MeasurableSet B ∧
      (∀ η b, Function.updateFinset η Λ b ∈ B ↔ η ∈ B) ∧ μ (B ∆ A) < ε := by
  have huniv : Set.univ ∈ measurableCylinders (fun _ : Fin d → ℤ => Fin N → Set.Icc (-1 : ℝ) 1) :=
    (mem_measurableCylinders _).mpr ⟨∅, Set.univ, MeasurableSet.univ, (cylinder_univ _).symm⟩
  obtain ⟨T, hTC, hTε⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
    isSetRing_measurableCylinders ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.mpr huniv, by simp⟩
    (generateFrom_measurableCylinders (α := fun _ : Fin d → ℤ =>
      Fin N → Set.Icc (-1 : ℝ) 1)).symm hAm hε
  obtain ⟨s, S', hS', rfl⟩ := (mem_measurableCylinders _).mp hTC
  set i0 : Fin d := ⟨0, hd⟩
  set M : ℤ := 1 + ((∑ z ∈ s, ∑ i, (z i).natAbs : ℕ) : ℤ) +
    ((∑ z ∈ Λ, ∑ i, (z i).natAbs : ℕ) : ℤ) with hM
  set τ : Fin d → ℤ := Pi.single i0 M
  let θ : fssIVConfig d N → fssIVConfig d N := fun ω z => ω (z + τ)
  have hθm : Measurable θ := measurable_pi_iff.mpr fun z => measurable_pi_apply (z + τ)
  have hfar : ∀ z : Fin d → ℤ, z ∈ s → z + τ ∉ Λ := by
    intro z hz hmem
    have h1 := fssCD_coord_le Λ hmem i0
    have h2 := fssCD_coord_le s hz i0
    have h3 : (z + τ) i0 = z i0 + M := by simp [τ]
    rw [h3] at h1
    rw [abs_le] at h1 h2
    have : (0 : ℤ) ≤ ((∑ z ∈ Λ, ∑ i, (z i).natAbs : ℕ) : ℤ) := Nat.cast_nonneg _
    linarith [h1.2, h2.1, hM]
  refine ⟨θ ⁻¹' cylinder s S', hθm (hS'.cylinder s), fun η b => ?_, ?_⟩
  · have hres : s.restrict (θ (Function.updateFinset η Λ b)) = s.restrict (θ η) := by
      funext z
      have hz := hfar z.1 z.2
      simp only [Finset.restrict, θ, Function.updateFinset, dite_eq_right hz]
    simp only [Set.mem_preimage, mem_cylinder, hres]
  · have hpres : ∀ X, MeasurableSet X → μ (θ ⁻¹' X) = μ X := fun X hX => by
      rw [← Measure.map_apply hθm hX, hinv τ]
    have hnull : μ ((θ ⁻¹' A) ∆ A) = 0 := measure_symmDiff_eq_zero_iff.mpr (hA τ)
    calc μ ((θ ⁻¹' cylinder s S') ∆ A)
        ≤ μ ((θ ⁻¹' cylinder s S') ∆ (θ ⁻¹' A)) + μ ((θ ⁻¹' A) ∆ A) :=
          measure_symmDiff_le _ _ _
      _ = μ (cylinder s S' ∆ A) := by
        rw [hnull, add_zero, ← Set.preimage_symmDiff, hpres _ ((hS'.cylinder s).symmDiff hAm)]
      _ < ε := hTε

/-- DLR identity on a translation-invariant event: if `μ` is translation invariant and satisfies
the DLR equation in `Λ` for bounded measurable observables, then so does its restriction to a
translation-invariant event. -/
private theorem fssCD_invariantDLR {N : ℕ} {S : Type*} [MeasurableSpace S] (hd : 0 < d)
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (β : ℝ) (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hinv : ∀ t : Fin d → ℤ, μ.map (fun ω z => ω (z + t)) = μ) (Λ : Finset (Fin d → ℤ))
    (hDLR : ∀ F : fssIVConfig d N → ℝ, Measurable F → ∀ C : ℝ, (∀ ω, |F ω| ≤ C) →
      ∫ ω, F ω ∂μ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂μ)
    {A : Set (fssIVConfig d N)} (hAm : MeasurableSet A)
    (hA : ∀ t : Fin d → ℤ, (fun ω z => ω (z + t)) ⁻¹' A =ᵐ[μ] A)
    {F : fssIVConfig d N → ℝ} (hFm : Measurable F) (C : ℝ) (hFC : ∀ ω, |F ω| ≤ C) :
    ∫ ω in A, F ω ∂μ = ∫ ω in A, fssIVBoxKernel μ₀ σ β Λ F ω ∂μ := by
  have hGm := fssCD_kernel_measurable μ₀ σ β Λ hFm
  have hGC := fssCD_kernel_abs_le μ₀ hσm β Λ hFC
  have hC : 0 ≤ C := (abs_nonneg _).trans (hFC fun _ _ => ⟨0, by norm_num⟩)
  set X := ∫ ω in A, F ω ∂μ
  set Y := ∫ ω in A, fssIVBoxKernel μ₀ σ β Λ F ω ∂μ
  have key : ∀ δ : ℝ, 0 < δ → |X - Y| ≤ 2 * C * δ := by
    intro δ hδ
    obtain ⟨B, hBm, hBloc, hBlt⟩ := fssCD_approx hd μ hinv hAm hA Λ (ENNReal.ofReal_pos.mpr hδ)
    have hr : μ.real (B ∆ A) ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ.le hBlt.le
    have h1 := fssCD_setIntegral_sub_le μ hFm hFC hAm hBm
    have h2 := fssCD_setIntegral_sub_le μ hGm hGC hBm hAm
    have hsym : μ.real (A ∆ B) = μ.real (B ∆ A) := by rw [symmDiff_comm]
    have hBeq := fssCD_setDLR μ₀ σ β μ Λ hDLR hBm hBloc hFm hFC
    have hsplit : X - Y = (X - ∫ ω in B, F ω ∂μ) +
        (∫ ω in B, fssIVBoxKernel μ₀ σ β Λ F ω ∂μ - Y) := by
      rw [hBeq]; ring
    rw [hsplit]
    calc _ ≤ |X - ∫ ω in B, F ω ∂μ| + |∫ ω in B, fssIVBoxKernel μ₀ σ β Λ F ω ∂μ - Y| :=
          abs_add_le _ _
      _ ≤ C * μ.real (B ∆ A) + C * μ.real (A ∆ B) := add_le_add h1 h2
      _ ≤ 2 * C * δ := by rw [hsym]; nlinarith
  by_contra hne
  have hD : 0 < |X - Y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h3 := key (|X - Y| / (2 * C + 1)) (div_pos hD (by linarith))
  have h4 : 2 * C * (|X - Y| / (2 * C + 1)) < |X - Y| := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **CP-18.15.** The symmetry-broken state is a Gibbs state. For every weak limit `μ` of the
extended torus states along sides tending to infinity that has block long-range order, there are
a component `k` and a translation-invariant event `A` of positive probability such that the
conditioned state `μ(·|A)` is translation invariant, has nonzero magnetization
`⟨ω_0^k⟩_{μ(·|A)} ≠ 0`, and satisfies the DLR equation `∫ F dμ(·|A) = ∫ γ_Λ F dμ(·|A)` in every
finite volume `Λ` for every bounded measurable `F`. -/
theorem fssIVLimit_condGibbs (hd : 0 < d) {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hconv : ∀ f : BoundedContinuousFunction (fssIVConfig d N) ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ)))
    (hLRO : ∀ A : Finset (Fin d → ℤ),
      (A.card : ℝ) ^ 2 / 2 ≤ ∫ ω, ∑ k, (∑ z ∈ A, (ω z k : ℝ)) ^ 2 ∂μ) :
    ∃ k : Fin N, ∃ A : Set (fssIVConfig d N), MeasurableSet A ∧ 0 < μ A ∧
      (∀ t : Fin d → ℤ, (fun ω z => ω (z + t)) ⁻¹' A =ᵐ[μ] A) ∧
      (∀ t : Fin d → ℤ, (ProbabilityTheory.cond μ A).map (fun ω z => ω (z + t)) =
        ProbabilityTheory.cond μ A) ∧
      ∫ ω, (ω 0 k : ℝ) ∂(ProbabilityTheory.cond μ A) ≠ 0 ∧
      ∀ (Λ : Finset (Fin d → ℤ)) (F : fssIVConfig d N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) →
          ∫ ω, F ω ∂(ProbabilityTheory.cond μ A) =
            ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂(ProbabilityTheory.cond μ A) := by
  have hinv := fun t => fssIVLimit_map_translate μ₀ hσm β φ μ hconv t
  obtain ⟨k, A, hAm, hpos, hAinv, hcinv, hne⟩ :=
    fssIVLimit_spontaneousMagnetization μ hinv hLRO
  refine ⟨k, A, hAm, hpos, hAinv, hcinv, hne, fun Λ F hFm C hFC => ?_⟩
  have hset := fssCD_invariantDLR hd μ₀ hσm β μ hinv Λ
    (fun F hFm C hFC => fssIVLimit_boxDLR_measurable μ₀ hσm hUnit hβ φ hφ μ hconv Λ hFm C hFC)
    hAm hAinv hFm C hFC
  show ∫ ω, F ω ∂((μ A)⁻¹ • μ.restrict A) =
    ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂((μ A)⁻¹ • μ.restrict A)
  rw [integral_smul_measure, integral_smul_measure, hset]

end Coelestis.CriticalPhenomena
