import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Mode density of the radiation field in a cube (AM-16)

Version: the Rayleigh–Jeans counting model of standing waves in a cube of edge `L` with
perfectly reflecting walls. A mode is a triple of strictly positive integers `n = (n₁, n₂, n₃)`
(standing wave `sin (n₁ π x / L) sin (n₂ π y / L) sin (n₃ π z / L)`), with frequency
`c |n| / (2 L)`, and every triple carries two transverse polarizations. The number of modes with
frequency at most `ν` is therefore twice the number of lattice points of the positive octant in
the closed ball of radius `2 L ν / c`.

Results.
* `octantLatticeCount_div_cube_tendsto`: the number of positive integer triples with
  `n₁² + n₂² + n₃² ≤ R²`, divided by `R³`, tends to `π / 6` (one eighth of the volume `4π/3` of the
  unit ball) as `R → ∞`.
* `cubeModeCount_div_volume_tendsto`: the number of modes per unit volume with frequency at most
  `ν` tends to `8 π ν³ / (3 c³)` as `L → ∞`.
* `cubeModeCount_band_div_volume_tendsto`: the number of modes per unit volume with frequency in
  `(ν₁, ν₂]` tends to `∫_{ν₁}^{ν₂} 8 π ν² / c³ dν`, so `8 π ν² / c³` is the mode density per unit
  volume and unit frequency that multiplies the mean oscillator energy in Planck's law.

Assumptions: `c > 0` and nonnegative frequencies; the box limit `L → ∞` is taken at fixed
frequency. Not covered: modes with one vanishing index (one polarization each; their number is
`O(L²)` and does not change the limit), other cavity shapes (Weyl's law), error terms of the
lattice count, and the derivation of the field modes from Maxwell's equations.

Proof sketch: Mathlib's `ZLattice.covolume.tendsto_card_le_div` counts points of `ℤ³` in the cone
`{x | ∀ i, 0 < x i}` below the homogeneous function `|x|³`; the limit is the volume of the unit
ball's positive octant, which is one eighth of `4π/3` by three reflections `x i ↦ -x i`.

Catalogue: AM-16.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Filter Topology MeasureTheory Real

/-- Number of triples of strictly positive integers `(n₁, n₂, n₃)` with `n₁² + n₂² + n₃² ≤ R²`:
the lattice points of the positive octant in the closed ball of radius `R`. -/
noncomputable def octantLatticeCount (R : ℝ) : ℕ :=
  Nat.card {n : Fin 3 → ℕ // (∀ i, 0 < n i) ∧ ∑ i, ((n i : ℕ) : ℝ) ^ 2 ≤ R ^ 2}

/-- Rayleigh–Jeans count of electromagnetic standing-wave modes with frequency at most `ν` in a
cube of edge `L` (speed of light `c`): two polarizations for each triple of strictly positive
integers `n`, whose mode frequency is `c |n| / (2 L)`. -/
noncomputable def cubeModeCount (c L ν : ℝ) : ℕ :=
  2 * Nat.card {n : Fin 3 → ℕ //
    (∀ i, 0 < n i) ∧ c / (2 * L) * Real.sqrt (∑ i, ((n i : ℕ) : ℝ) ^ 2) ≤ ν}

/-! ### Proof-only lemmas -/

/-- Reflection of the `j`-th coordinate. -/
private noncomputable def coordFlip (j : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (if i = j then (Neg.neg : ℝ → ℝ) else id) (x i)

private lemma coordFlip_apply (j i : Fin 3) (x : Fin 3 → ℝ) :
    coordFlip j x i = if i = j then -x i else x i := by
  unfold coordFlip; split_ifs <;> rfl

private lemma coordFlip_measurePreserving (j : Fin 3) :
    MeasurePreserving (coordFlip j) volume volume := by
  rw [volume_pi]
  refine measurePreserving_pi (fun _ => volume) (fun _ => volume) (fun i => ?_)
  split_ifs
  · exact Measure.measurePreserving_neg volume
  · exact MeasurePreserving.id volume

private lemma hyperplane_null (j : Fin 3) : volume {x : Fin 3 → ℝ | x j = 0} = 0 := by
  rw [volume_pi]; exact Measure.pi_hyperplane _ j 0

/-- A measurable set invariant under the reflection of coordinate `j` has twice the volume of its
part with `x j > 0`. -/
private lemma volume_eq_two_mul_pos (j : Fin 3) (S : Set (Fin 3 → ℝ)) (hS : MeasurableSet S)
    (hinv : coordFlip j ⁻¹' S = S) :
    volume S = 2 * volume (S ∩ {x | 0 < x j}) := by
  have hH : MeasurableSet {x : Fin 3 → ℝ | 0 < x j} :=
    measurableSet_lt measurable_const (measurable_pi_apply j)
  have hP : MeasurableSet (S ∩ {x | 0 < x j}) := hS.inter hH
  have hN : S ∩ {x | x j < 0} = coordFlip j ⁻¹' (S ∩ {x | 0 < x j}) := by
    rw [Set.preimage_inter, hinv]
    ext x
    simp [coordFlip_apply]
  have hvN : volume (S ∩ {x | x j < 0}) = volume (S ∩ {x | 0 < x j}) := by
    rw [hN, (coordFlip_measurePreserving j).measure_preimage hP.nullMeasurableSet]
  have hdiff : volume (S \ {x | 0 < x j}) = volume (S ∩ {x | x j < 0}) := by
    apply le_antisymm
    · calc volume (S \ {x | 0 < x j})
          ≤ volume (S ∩ {x | x j < 0} ∪ {x | x j = 0}) := by
            apply measure_mono
            intro x hx
            simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt] at hx
            rcases hx.2.lt_or_eq with h | h
            · exact Or.inl ⟨hx.1, h⟩
            · exact Or.inr h
        _ ≤ volume (S ∩ {x | x j < 0}) + volume {x : Fin 3 → ℝ | x j = 0} := measure_union_le _ _
        _ = volume (S ∩ {x | x j < 0}) := by rw [hyperplane_null, add_zero]
    · apply measure_mono
      intro x hx
      exact ⟨hx.1, fun h => lt_asymm (show (0 : ℝ) < x j from h) (show x j < 0 from hx.2)⟩
  rw [← measure_inter_add_sdiff S hH, hdiff, hvN, two_mul]

private lemma coordFlip_preimage_pos {j k : Fin 3} (hjk : k ≠ j) :
    coordFlip k ⁻¹' {x : Fin 3 → ℝ | 0 < x j} = {x | 0 < x j} := by
  ext x
  simp [coordFlip_apply, hjk.symm]

private lemma coordFlip_preimage_ball (k : Fin 3) :
    coordFlip k ⁻¹' {x : Fin 3 → ℝ | ∑ i, x i ^ 2 ≤ 1} = {x | ∑ i, x i ^ 2 ≤ 1} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have : ∑ i, coordFlip k x i ^ 2 = ∑ i, x i ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [coordFlip_apply]; split_ifs <;> ring
  rw [this]

private lemma toLp_preimage_closedBall :
    (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹' Metric.closedBall 0 1 =
      {x | ∑ i, x i ^ 2 ≤ 1} := by
  ext x
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    Set.mem_ofPred_eq, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_le_left zero_le_one, one_pow]

private lemma toLp_preimage_sphere :
    (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹' Metric.sphere 0 1 =
      {x | ∑ i, x i ^ 2 = 1} := by
  ext x
  simp only [Set.mem_preimage, mem_sphere_iff_norm, sub_zero, EuclideanSpace.norm_eq,
    Set.mem_ofPred_eq, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_eq_one]

private lemma volume_ball_pi : volume {x : Fin 3 → ℝ | ∑ i, x i ^ 2 ≤ 1} =
    ENNReal.ofReal (π * 4 / 3) := by
  rw [← toLp_preimage_closedBall, (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
    EuclideanSpace.volume_closedBall_fin_three, ENNReal.ofReal_one, one_pow, one_mul]

private lemma volume_sphere_pi : volume {x : Fin 3 → ℝ | ∑ i, x i ^ 2 = 1} = 0 := by
  rw [← toLp_preimage_sphere, (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    Metric.isClosed_sphere.measurableSet.nullMeasurableSet]
  exact Measure.addHaar_sphere volume 0 1

private lemma octant_ball_eq :
    {x : Fin 3 → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ^ 2 ≤ 1} =
      {x | ∑ i, x i ^ 2 ≤ 1} ∩ {x | 0 < x 0} ∩ {x | 0 < x 1} ∩ {x | 0 < x 2} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨h, hb⟩; exact ⟨⟨⟨hb, h 0⟩, h 1⟩, h 2⟩
  · rintro ⟨⟨⟨hb, h0⟩, h1⟩, h2⟩
    refine ⟨fun i => ?_, hb⟩
    fin_cases i <;> assumption

/-- The positive octant of the unit ball in `ℝ³` has volume `π / 6`. -/
private lemma volume_octant_ball :
    volume.real {x : Fin 3 → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ^ 2 ≤ 1} = π / 6 := by
  set B : Set (Fin 3 → ℝ) := {x | ∑ i, x i ^ 2 ≤ 1} with hBdef
  have hB : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  have hH : ∀ j : Fin 3, MeasurableSet {x : Fin 3 → ℝ | 0 < x j} := fun j =>
    measurableSet_lt measurable_const (measurable_pi_apply j)
  have h0 := volume_eq_two_mul_pos 0 B hB (coordFlip_preimage_ball 0)
  have h1 := volume_eq_two_mul_pos 1 (B ∩ {x | 0 < x 0}) (hB.inter (hH 0)) (by
    rw [Set.preimage_inter, coordFlip_preimage_ball, coordFlip_preimage_pos (by decide)])
  have h2 := volume_eq_two_mul_pos 2 (B ∩ {x | 0 < x 0} ∩ {x | 0 < x 1})
    ((hB.inter (hH 0)).inter (hH 1)) (by
    rw [Set.preimage_inter, Set.preimage_inter, coordFlip_preimage_ball,
      coordFlip_preimage_pos (by decide), coordFlip_preimage_pos (by decide)])
  rw [h1, h2, volume_ball_pi] at h0
  rw [octant_ball_eq, measureReal_def]
  have hfin : volume (B ∩ {x | 0 < x 0} ∩ {x | 0 < x 1} ∩ {x | 0 < x 2}) ≠ ⊤ := by
    intro htop
    rw [htop] at h0
    simp at h0
  have := congrArg ENNReal.toReal h0
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul] at this
  simp only [ENNReal.toReal_ofNat] at this
  linarith

/-- The standard lattice `ℤ³ ⊂ ℝ³`. -/
private noncomputable abbrev stdLattice : Submodule ℤ (Fin 3 → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))

private lemma covolume_stdLattice : ZLattice.covolume stdLattice = 1 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain stdLattice volume
    (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin 3)) volume),
    ZSpan.fundamentalDomain_pi_basisFun, measureReal_def, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

private lemma mem_stdLattice (x : Fin 3 → ℝ) :
    x ∈ stdLattice ↔ ∀ i, x i ∈ Set.range ((↑) : ℤ → ℝ) := by
  rw [Module.Basis.mem_span_iff_repr_mem]
  simp [Pi.basisFun_repr]

/-- The homogeneous gauge `|x|³`. -/
private noncomputable def cubeNorm (x : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2) ^ 3

private lemma cubeNorm_le_iff (x : Fin 3 → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    cubeNorm x ≤ R ^ 3 ↔ ∑ i, x i ^ 2 ≤ R ^ 2 := by
  unfold cubeNorm
  rw [pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) hR (by norm_num), Real.sqrt_le_left hR]

private lemma cubeNorm_smul (x : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    cubeNorm (r • x) = r ^ Fintype.card (Fin 3) * cubeNorm x := by
  unfold cubeNorm
  have : ∑ i, (r • x) i ^ 2 = r ^ 2 * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr, Fintype.card_fin, mul_pow]

private abbrev octant : Set (Fin 3 → ℝ) := {x | ∀ i, 0 < x i}

private lemma octant_isOpen : IsOpen octant := by
  have : octant = ⋂ i, {x : Fin 3 → ℝ | 0 < x i} := by
    ext x; simp [octant]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

private lemma sublevel_eq :
    {x | x ∈ octant ∧ cubeNorm x ≤ 1} = {x : Fin 3 → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ^ 2 ≤ 1} := by
  ext x
  have := cubeNorm_le_iff x (R := 1) zero_le_one
  simp only [one_pow] at this
  simp [octant, this]

private lemma frontier_sublevel_null :
    volume (frontier {x | x ∈ octant ∧ cubeNorm x ≤ 1}) = 0 := by
  rw [sublevel_eq]
  have hsplit : {x : Fin 3 → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ^ 2 ≤ 1} =
      octant ∩ {x | ∑ i, x i ^ 2 ≤ 1} := rfl
  rw [hsplit]
  apply measure_mono_null (frontier_inter_subset _ _)
  apply measure_union_null
  · -- the boundary of the open octant lies in the coordinate planes
    apply measure_mono_null (Set.inter_subset_left)
    apply measure_mono_null (t := ⋃ j : Fin 3, {x : Fin 3 → ℝ | x j = 0})
    · intro x hx
      rw [octant_isOpen.frontier_eq] at hx
      obtain ⟨hcl, hnot⟩ := hx
      have hnn : ∀ i, 0 ≤ x i := fun i =>
        closure_lt_subset_le continuous_const (continuous_apply i)
          (closure_mono (s := octant) (t := {y : Fin 3 → ℝ | 0 < y i})
            (fun y hy => by exact hy i) hcl)
      simp only [octant, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
      obtain ⟨i, hi⟩ := hnot
      exact Set.mem_iUnion.mpr ⟨i, le_antisymm hi (hnn i)⟩
    · exact measure_iUnion_null fun j => hyperplane_null j
  · apply measure_mono_null (Set.inter_subset_right)
    exact measure_mono_null (frontier_le_subset_eq (by fun_prop) continuous_const)
      volume_sphere_pi

private lemma sublevel_isBounded :
    Bornology.IsBounded {x | x ∈ octant ∧ cubeNorm x ≤ 1} := by
  rw [sublevel_eq]
  refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hi : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have h1 : x i ^ 2 ≤ 1 := hi.trans hx.2
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma sublevel_measurable :
    MeasurableSet {x | x ∈ octant ∧ cubeNorm x ≤ 1} := by
  rw [sublevel_eq]
  exact (octant_isOpen.measurableSet.inter
    (measurableSet_le (f := fun x : Fin 3 → ℝ => ∑ i, x i ^ 2) (g := fun _ => (1 : ℝ))
      (by fun_prop) measurable_const) : MeasurableSet (octant ∩ {x | ∑ i, x i ^ 2 ≤ 1}))

/-- The lattice points of `ℤ³` in the octant below `R³` are the positive integer triples. -/
private lemma card_sublevel_eq (R : ℝ) (hR : 0 ≤ R) :
    Nat.card ({x | x ∈ octant ∧ cubeNorm x ≤ R ^ 3} ∩ stdLattice : Set (Fin 3 → ℝ)) =
      octantLatticeCount R := by
  unfold octantLatticeCount
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun n => ⟨fun i => ((n.1 i : ℕ) : ℝ), ?_⟩) ⟨?_, ?_⟩)
  · refine ⟨⟨fun i => by
      have := n.2.1 i
      show (0 : ℝ) < ((n.1 i : ℕ) : ℝ)
      exact_mod_cast this, ?_⟩, ?_⟩
    · rw [cubeNorm_le_iff _ hR]; exact n.2.2
    · rw [SetLike.mem_coe, mem_stdLattice]
      intro i; exact ⟨(n.1 i : ℤ), by push_cast; rfl⟩
  · intro n m h
    apply Subtype.ext
    funext i
    have := congrFun (congrArg Subtype.val h) i
    exact Nat.cast_injective this
  · rintro ⟨x, ⟨hpos, hle⟩, hL⟩
    rw [SetLike.mem_coe, mem_stdLattice] at hL
    choose m hm using hL
    have hm0 : ∀ i, 0 ≤ m i := fun i => by
      have : (0 : ℝ) < m i := (hm i).symm ▸ hpos i
      exact_mod_cast this.le
    have hcast : ∀ i, (((m i).toNat : ℕ) : ℝ) = x i := fun i => by
      rw [← hm i, ← Int.cast_natCast, Int.toNat_of_nonneg (hm0 i)]
    refine ⟨⟨fun i => (m i).toNat, fun i => ?_, ?_⟩, ?_⟩
    · have := hpos i
      rw [← hcast i] at this
      exact_mod_cast this
    · rw [cubeNorm_le_iff _ hR] at hle
      simpa only [hcast] using hle
    · apply Subtype.ext
      funext i
      exact hcast i

/-! ### Statements -/

/-- Lattice-point asymptotic in the positive octant: the number of positive integer triples with
`n₁² + n₂² + n₃² ≤ R²`, divided by `R³`, tends to `π / 6` as `R → ∞`. -/
theorem octantLatticeCount_div_cube_tendsto :
    Tendsto (fun R : ℝ => (octantLatticeCount R : ℝ) / R ^ 3) atTop (𝓝 (π / 6)) := by
  have hmain := ZLattice.covolume.tendsto_card_le_div stdLattice (X := octant) (F := cubeNorm)
    (fun x r hx hr i => by simpa [octant, Pi.smul_apply, smul_eq_mul] using mul_pos hr (hx i))
    (fun x r hr => cubeNorm_smul x hr) sublevel_isBounded sublevel_measurable
    frontier_sublevel_null
  rw [covolume_stdLattice, div_one, sublevel_eq, volume_octant_ball] at hmain
  have hcomp := hmain.comp (tendsto_pow_atTop (α := ℝ) (by norm_num : (3 : ℕ) ≠ 0))
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hcard := card_sublevel_eq R hR
  exact congrArg (fun t : ℕ => (t : ℝ) / R ^ 3) hcard

private lemma cubeModeCount_eq (c L ν : ℝ) (hc : 0 < c) (hL : 0 < L) (hν : 0 ≤ ν) :
    cubeModeCount c L ν = 2 * octantLatticeCount (2 * ν / c * L) := by
  unfold cubeModeCount octantLatticeCount
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun n => and_congr_right' ?_)
  have hR : 0 ≤ 2 * ν / c * L := by positivity
  rw [← Real.sqrt_le_left hR]
  constructor
  · intro h
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  · intro h
    rw [div_mul_eq_mul_div, le_div_iff₀ hc] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

private lemma octantLatticeCount_zero : octantLatticeCount 0 = 0 := by
  unfold octantLatticeCount
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨n, hpos, hle⟩ => ?_⟩
  have h0 : (1 : ℝ) ≤ ((n 0 : ℕ) : ℝ) := by exact_mod_cast hpos 0
  have hi : ((n 0 : ℕ) : ℝ) ^ 2 ≤ ∑ i, ((n i : ℕ) : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun j => ((n j : ℕ) : ℝ) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ 0)
  nlinarith

/-- Number of standing-wave modes per unit volume with frequency at most `ν` in a cube of edge `L`
tends to `8 π ν³ / (3 c³)` as `L → ∞`. -/
theorem cubeModeCount_div_volume_tendsto (c ν : ℝ) (hc : 0 < c) (hν : 0 ≤ ν) :
    Tendsto (fun L : ℝ => (cubeModeCount c L ν : ℝ) / L ^ 3) atTop
      (𝓝 (8 * π * ν ^ 3 / (3 * c ^ 3))) := by
  rcases hν.eq_or_lt with h0 | hpos
  · subst h0
    have : (8 * π * (0 : ℝ) ^ 3 / (3 * c ^ 3)) = 0 := by ring
    rw [this]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [cubeModeCount_eq c L 0 hc hL le_rfl]
    simp [octantLatticeCount_zero]
  · set k : ℝ := 2 * ν / c with hk
    have hkpos : 0 < k := by positivity
    have hlim := (octantLatticeCount_div_cube_tendsto.comp
      (tendsto_id.const_mul_atTop hkpos)).const_mul (2 * k ^ 3)
    have hval : 2 * k ^ 3 * (π / 6) = 8 * π * ν ^ 3 / (3 * c ^ 3) := by
      rw [hk]; field_simp; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simp only [Function.comp_apply, id]
    rw [cubeModeCount_eq c L ν hc hL hν]
    push_cast
    generalize (octantLatticeCount (k * L) : ℝ) = N
    field_simp

/-- Mode density `8 π ν² / c³`: the number of standing-wave modes per unit volume with frequency
in `(ν₁, ν₂]` tends, as `L → ∞`, to the integral of `8 π ν² / c³` over `[ν₁, ν₂]`. -/
theorem cubeModeCount_band_div_volume_tendsto (c ν₁ ν₂ : ℝ) (hc : 0 < c) (hν₁ : 0 ≤ ν₁)
    (hν₂ : 0 ≤ ν₂) :
    Tendsto (fun L : ℝ => ((cubeModeCount c L ν₂ : ℝ) - cubeModeCount c L ν₁) / L ^ 3) atTop
      (𝓝 (∫ ν in ν₁..ν₂, 8 * π * ν ^ 2 / c ^ 3)) := by
  have hint : (∫ ν in ν₁..ν₂, 8 * π * ν ^ 2 / c ^ 3) =
      8 * π * ν₂ ^ 3 / (3 * c ^ 3) - 8 * π * ν₁ ^ 3 / (3 * c ^ 3) := by
    have hfun : (fun ν : ℝ => 8 * π * ν ^ 2 / c ^ 3) = fun ν => (8 * π / c ^ 3) * ν ^ 2 := by
      funext ν; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
    field_simp
    ring
  rw [hint]
  refine ((cubeModeCount_div_volume_tendsto c ν₂ hc hν₂).sub
    (cubeModeCount_div_volume_tendsto c ν₁ hc hν₁)).congr' ?_
  filter_upwards with L
  rw [sub_div]

end Coelestis.AMOPhysics
