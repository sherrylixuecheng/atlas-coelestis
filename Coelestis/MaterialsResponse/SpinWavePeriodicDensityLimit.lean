import Coelestis.MaterialsResponse.SpinWaveBrillouinBlochLimit
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# MR-09 · Thermodynamic limit of the periodic magnon occupation sum

At fixed positive exchange J, spin S, lattice spacing a and thermal energy
T, the periodic cube of side length a(2n+1) has an odd cubic grid of
wavevectors in the first Brillouin zone. The density sums Bose occupations
of the original cosine magnon band, omits the zero mode and divides by the
physical volume. Along these odd cubes it converges to the Brillouin-zone
density with normalization (2π)⁻³.

Each grid point is the midpoint of a half-open cube. A piecewise constant
occupation on the cubes yields the exact finite sum. Off the zero mode,
the midpoint is at least one mesh width from the origin, so the cosine
bound gives a fixed integrable quadratic Bose dominator. The proof uses
dominated convergence at fixed T. The three-dimensional finite-spin
reduction to the cosine Hamiltonian is outside this statement.
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology

namespace Coelestis.MaterialsResponse

local notation "K₃" => EuclideanSpace ℝ (Fin 3)

/-- A wavevector of the odd periodic cubic grid, centered about the zero mode. -/
noncomputable def spinWavePeriodicMode (a : ℝ) (n : ℕ)
    (m : Fin 3 → Fin (2 * n + 1)) : K₃ :=
  WithLp.toLp 2 (fun i => (2 * (Real.pi / a) / (2 * (n : ℝ) + 1)) * ((m i : ℕ) - (n : ℝ)))

/-- The finite-box occupation density with the zero mode omitted. -/
noncomputable def spinWavePeriodicDensity (J S a T : ℝ) (n : ℕ) : ℝ := by
  classical
  exact (∑ m ∈ Finset.univ.erase (fun _ : Fin 3 => (⟨n, by omega⟩ : Fin (2 * n + 1))),
    spinWaveBoseOccupation J S a T (spinWavePeriodicMode a n m)) /
      (a * (2 * (n : ℝ) + 1)) ^ 3

private abbrev ModeIndex (n : ℕ) := Fin 3 → Fin (2 * n + 1)

private def zeroIndex (n : ℕ) : ModeIndex n := fun _ => ⟨n, by omega⟩

private noncomputable def gridWidth (a : ℝ) (n : ℕ) : ℝ :=
  2 * (Real.pi / a) / (2 * (n : ℝ) + 1)

private noncomputable def cellLeft (a : ℝ) (n : ℕ) (m : ModeIndex n) (i : Fin 3) : ℝ :=
  -(Real.pi / a) + gridWidth a n * (m i : ℕ)

private noncomputable def gridCell (a : ℝ) (n : ℕ) (m : ModeIndex n) : Set K₃ :=
  {k | ∀ i, k i ∈ Ico (cellLeft a n m i) (cellLeft a n m i + gridWidth a n)}

private def halfOpenZone (a : ℝ) : Set K₃ :=
  {k | ∀ i : Fin 3, k i ∈ Ico (-(Real.pi / a)) (Real.pi / a)}

private lemma gridWidth_pos (a : ℝ) (ha : 0 < a) (n : ℕ) : 0 < gridWidth a n := by
  unfold gridWidth
  positivity

private lemma gridWidth_size (a : ℝ) (n : ℕ) :
    gridWidth a n * (2 * (n : ℝ) + 1) = 2 * (Real.pi / a) := by
  have hd : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [gridWidth, div_mul_cancel₀ _ hd]

private lemma gridWidth_tendsto (a : ℝ) :
    Tendsto (gridWidth a) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (hnat.const_mul_atTop (by norm_num))
  exact hd.const_div_atTop (2 * (Real.pi / a))

private lemma periodicMode_coord (a : ℝ) (n : ℕ) (m : ModeIndex n) (i : Fin 3) :
    spinWavePeriodicMode a n m i = gridWidth a n * ((m i : ℕ) - (n : ℝ)) := rfl

private lemma periodicMode_zero (a : ℝ) (n : ℕ) :
    spinWavePeriodicMode a n (zeroIndex n) = 0 := by
  apply PiLp.ext
  intro i
  simp [periodicMode_coord, zeroIndex]

private lemma grid_midpoint (a : ℝ) (n : ℕ) (m : ModeIndex n) (i : Fin 3) :
    spinWavePeriodicMode a n m i = cellLeft a n m i + gridWidth a n / 2 := by
  rw [periodicMode_coord, cellLeft]
  nlinarith only [gridWidth_size a n]

private lemma gridCell_measurable (a : ℝ) (n : ℕ) (m : ModeIndex n) :
    MeasurableSet (gridCell a n m) := by
  have heq : gridCell a n m =
      ⋂ i : Fin 3, (fun k : K₃ => k i) ⁻¹' Ico (cellLeft a n m i)
        (cellLeft a n m i + gridWidth a n) := by
    ext k
    simp [gridCell]
  rw [heq]
  exact MeasurableSet.iInter fun i => (EuclideanSpace.proj i).continuous.measurable measurableSet_Ico

private lemma halfOpenZone_measurable (a : ℝ) : MeasurableSet (halfOpenZone a) := by
  have heq : halfOpenZone a =
      ⋂ i : Fin 3, (fun k : K₃ => k i) ⁻¹' Ico (-(Real.pi / a)) (Real.pi / a) := by
    ext k
    simp [halfOpenZone]
  rw [heq]
  exact MeasurableSet.iInter fun i => (EuclideanSpace.proj i).continuous.measurable measurableSet_Ico

private lemma zone_contains_halfOpen (a : ℝ) (ha : 0 < a) :
    halfOpenZone a ⊆ spinWaveBrillouinZone a := by
  intro k hk i
  have hk' := hk i
  rw [abs_mul, abs_of_pos ha, mul_comm]
  apply (le_div_iff₀ ha).mp
  exact abs_le.mpr ⟨hk'.1, hk'.2.le⟩

private lemma zone_ae_eq_halfOpen (a : ℝ) (ha : 0 < a) :
    halfOpenZone a =ᵐ[(volume : Measure K₃)] spinWaveBrillouinZone a := by
  let l : Fin 3 → ℝ := fun _ => -(Real.pi / a)
  let u : Fin 3 → ℝ := fun _ => Real.pi / a
  have hAE : Set.pi univ (fun i : Fin 3 => Ico (l i) (u i)) =ᵐ[volume] Icc l u :=
    Measure.univ_pi_Ico_ae_eq_Icc
  have hl : halfOpenZone a = WithLp.ofLp ⁻¹' Set.pi univ (fun i : Fin 3 => Ico (l i) (u i)) := by
    ext k
    simp [halfOpenZone, l, u, Set.mem_pi]
  have hr : spinWaveBrillouinZone a = WithLp.ofLp ⁻¹' Icc l u := by
    ext k
    change (∀ i : Fin 3, |a * k i| ≤ Real.pi) ↔ l ≤ WithLp.ofLp k ∧ WithLp.ofLp k ≤ u
    constructor
    · intro hk
      have hi (i : Fin 3) : |k i| ≤ Real.pi / a := by
        apply (le_div_iff₀ ha).mpr
        have hcoord := hk i
        rw [abs_mul, abs_of_pos ha, mul_comm] at hcoord
        exact hcoord
      exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩
    · intro hk
      intro i
      rw [abs_mul, abs_of_pos ha, mul_comm]
      exact (le_div_iff₀ ha).mp (abs_le.mpr ⟨hk.1 i, hk.2 i⟩)
  rw [hl, hr]
  exact (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.preimage_ae_eq hAE

private lemma gridCell_subset (a : ℝ) (ha : 0 < a) (n : ℕ) (m : ModeIndex n) :
    gridCell a n m ⊆ halfOpenZone a := by
  intro k hk i
  have hw := gridWidth_pos a ha n
  have hmi : ((m i : ℕ) : ℝ) + 1 ≤ 2 * (n : ℝ) + 1 := by
    have hn : (m i : ℕ) + 1 ≤ 2 * n + 1 := by have := (m i).isLt; omega
    exact_mod_cast hn
  have hv := mul_le_mul_of_nonneg_left hmi hw.le
  rw [gridWidth_size] at hv
  have hleft : -(Real.pi / a) ≤ cellLeft a n m i := by
    unfold cellLeft
    exact le_add_of_nonneg_right (by positivity)
  have hright : cellLeft a n m i + gridWidth a n ≤ Real.pi / a := by
    unfold cellLeft
    linarith only [hv]
  exact ⟨hleft.trans (hk i).1, (hk i).2.trans_le hright⟩

private lemma periodicMode_mem_cell (a : ℝ) (ha : 0 < a) (n : ℕ) (m : ModeIndex n) :
    spinWavePeriodicMode a n m ∈ gridCell a n m := by
  intro i
  rw [grid_midpoint]
  have hw := gridWidth_pos a ha n
  exact ⟨by linarith, by linarith⟩

private lemma exists_gridCell (a : ℝ) (ha : 0 < a) (n : ℕ) (k : K₃)
    (hk : k ∈ halfOpenZone a) : ∃ m : ModeIndex n, k ∈ gridCell a n m := by
  let x (i : Fin 3) := (k i + Real.pi / a) / gridWidth a n
  have hw := gridWidth_pos a ha n
  have hx (i : Fin 3) : 0 ≤ x i := div_nonneg (by linarith only [(hk i).1]) hw.le
  have hxlt (i : Fin 3) : x i < ((2 * n + 1 : ℕ) : ℝ) := by
    apply (div_lt_iff₀ hw).mpr
    push_cast
    rw [mul_comm, gridWidth_size]
    linarith only [(hk i).2]
  let m (i : Fin 3) : Fin (2 * n + 1) := ⟨⌊x i⌋₊, (Nat.floor_lt (hx i)).mpr (hxlt i)⟩
  refine ⟨m, fun i => ?_⟩
  have hl := (le_div_iff₀ hw).mp (Nat.floor_le (hx i))
  have hu := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (x i))
  change cellLeft a n m i ≤ k i ∧ k i < cellLeft a n m i + gridWidth a n
  unfold cellLeft
  change -(Real.pi / a) + gridWidth a n * (⌊x i⌋₊ : ℝ) ≤ k i ∧
    k i < -(Real.pi / a) + gridWidth a n * (⌊x i⌋₊ : ℝ) + gridWidth a n
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

private lemma gridCell_unique (a : ℝ) (ha : 0 < a) (n : ℕ) (k : K₃)
    {m m' : ModeIndex n} (hm : k ∈ gridCell a n m) (hm' : k ∈ gridCell a n m') :
    m = m' := by
  have no_lt (p q : ModeIndex n) (hp : k ∈ gridCell a n p) (hq : k ∈ gridCell a n q) (i : Fin 3) :
      ¬ p i < q i := by
    intro h
    have hpq : ((p i : ℕ) : ℝ) + 1 ≤ (q i : ℕ) := by
      have : (p i : ℕ) + 1 ≤ (q i : ℕ) := by exact h
      exact_mod_cast this
    have hle := mul_le_mul_of_nonneg_left hpq (gridWidth_pos a ha n).le
    have hgap : cellLeft a n p i + gridWidth a n ≤ cellLeft a n q i := by
      unfold cellLeft
      linarith only [hle]
    exact (not_lt_of_ge (hq i).1) ((hp i).2.trans_le hgap)
  funext i
  exact le_antisymm (le_of_not_gt (no_lt m' m hm' hm i)) (le_of_not_gt (no_lt m m' hm hm' i))

private lemma gridCell_dist (a : ℝ) (ha : 0 < a) (n : ℕ) (m : ModeIndex n) (k : K₃)
    (hk : k ∈ gridCell a n m) : ‖spinWavePeriodicMode a n m - k‖ ≤ gridWidth a n := by
  have hw := gridWidth_pos a ha n
  have hcoord (i : Fin 3) : |spinWavePeriodicMode a n m i - k i| ≤ gridWidth a n / 2 := by
    rw [grid_midpoint, abs_le]
    exact ⟨by linarith only [(hk i).2], by linarith only [(hk i).1]⟩
  have hsq : ‖spinWavePeriodicMode a n m - k‖ ^ 2 ≤ gridWidth a n ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin 3, (gridWidth a n / 2) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        simpa only [PiLp.sub_apply, sq_abs] using h
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        nlinarith only [sq_nonneg (gridWidth a n)]
  exact (sq_le_sq₀ (norm_nonneg _) hw.le).mp hsq

private lemma gridMode_norm_ge_width (a : ℝ) (ha : 0 < a) (n : ℕ) (m : ModeIndex n)
    (hm : m ≠ zeroIndex n) : gridWidth a n ≤ ‖spinWavePeriodicMode a n m‖ := by
  have hex : ∃ i : Fin 3, m i ≠ zeroIndex n i := by
    by_contra! hh
    exact hm (funext hh)
  obtain ⟨i, hi⟩ := hex
  have hin : (m i : ℕ) ≠ n := fun h => hi (Fin.ext h)
  have hz : ((m i : ℕ) : ℤ) - (n : ℤ) ≠ 0 := by omega
  have hint := Int.one_le_abs hz
  have hreal : (1 : ℝ) ≤ |((m i : ℕ) : ℝ) - (n : ℝ)| := by
    exact_mod_cast hint
  have h := PiLp.norm_apply_le (spinWavePeriodicMode a n m) i
  rw [Real.norm_eq_abs, periodicMode_coord, abs_mul, abs_of_pos (gridWidth_pos a ha n)] at h
  exact (le_mul_of_one_le_right (gridWidth_pos a ha n).le hreal).trans h

private lemma gridCell_volume (a : ℝ) (ha : 0 < a) (n : ℕ) (m : ModeIndex n) :
    (volume : Measure K₃) (gridCell a n m) = ENNReal.ofReal (gridWidth a n) ^ 3 := by
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → K₃) ⁻¹' gridCell a n m =
      Set.pi univ (fun i => Ico (cellLeft a n m i) (cellLeft a n m i + gridWidth a n)) := by
    ext x
    simp [gridCell, Set.mem_pi]
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    (gridCell_measurable a n m).nullMeasurableSet, hpre, Real.volume_pi_Ico]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private noncomputable def cellOccupation (J S a T : ℝ) (n : ℕ) (m : ModeIndex n) (k : K₃) : ℝ :=
  (gridCell a n m).indicator (fun _ => spinWaveBoseOccupation J S a T (spinWavePeriodicMode a n m)) k

private noncomputable def gridOccupation (J S a T : ℝ) (n : ℕ) (k : K₃) : ℝ :=
  ∑ m : ModeIndex n, cellOccupation J S a T n m k

private lemma cellOccupation_integrable (J S a T : ℝ) (ha : 0 < a) (n : ℕ) (m : ModeIndex n) :
    Integrable (cellOccupation J S a T n m) := by
  rw [show cellOccupation J S a T n m = (gridCell a n m).indicator
    (fun _ => spinWaveBoseOccupation J S a T (spinWavePeriodicMode a n m)) from rfl,
    integrable_indicator_iff (gridCell_measurable a n m)]
  have : IsFiniteMeasure ((volume : Measure K₃).restrict (gridCell a n m)) :=
    ⟨by rw [Measure.restrict_apply_univ, gridCell_volume a ha n m]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
  exact integrable_const _

private lemma gridOccupation_eq (J S a T : ℝ) (ha : 0 < a) (n : ℕ) (k : K₃)
    (m : ModeIndex n) (hm : k ∈ gridCell a n m) :
    gridOccupation J S a T n k = spinWaveBoseOccupation J S a T (spinWavePeriodicMode a n m) := by
  classical
  unfold gridOccupation
  rw [Finset.sum_eq_single m]
  · exact indicator_of_mem hm _
  · intro m' _ hne
    unfold cellOccupation
    exact indicator_of_notMem (fun hk => hne (gridCell_unique a ha n k hk hm)) _
  · simp

private lemma gridOccupation_zero_off (J S a T : ℝ) (ha : 0 < a) (n : ℕ) (k : K₃)
    (hk : k ∉ halfOpenZone a) : gridOccupation J S a T n k = 0 := by
  unfold gridOccupation
  refine Finset.sum_eq_zero fun m _ => ?_
  unfold cellOccupation
  exact indicator_of_notMem (fun h => hk (gridCell_subset a ha n m h)) _

private lemma gridOccupation_integral (J S a T : ℝ) (ha : 0 < a) (n : ℕ) :
    (∫ k : K₃, gridOccupation J S a T n k) * (1 / (2 * Real.pi) ^ 3) =
      spinWavePeriodicDensity J S a T n := by
  classical
  have hconst (m : ModeIndex n) : (∫ k : K₃, cellOccupation J S a T n m k) =
      gridWidth a n ^ 3 * spinWaveBoseOccupation J S a T (spinWavePeriodicMode a n m) := by
    unfold cellOccupation
    rw [integral_indicator_const _ (gridCell_measurable a n m), smul_eq_mul, measureReal_def,
      gridCell_volume a ha n m, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (gridWidth_pos a ha n).le]
  unfold gridOccupation
  rw [integral_finsetSum Finset.univ (fun m _ => cellOccupation_integrable J S a T ha n m)]
  simp_rw [hconst, ← Finset.mul_sum]
  let occ (m : ModeIndex n) := spinWaveBoseOccupation J S a T (spinWavePeriodicMode a n m)
  have hzero : occ (zeroIndex n) = 0 := by
    simp [occ, periodicMode_zero, spinWaveBoseOccupation, magnonEnergy_eq]
  have herase : (∑ m ∈ Finset.univ.erase (zeroIndex n), occ m) = ∑ m : ModeIndex n, occ m := by
    have h := Finset.sum_erase_add Finset.univ occ (Finset.mem_univ (zeroIndex n))
    simpa only [hzero, add_zero] using h
  change gridWidth a n ^ 3 * (∑ m : ModeIndex n, occ m) * (1 / (2 * Real.pi) ^ 3) = _
  rw [← herase]
  unfold spinWavePeriodicDensity gridWidth
  have hN : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  change (2 * (Real.pi / a) / (2 * (n : ℝ) + 1)) ^ 3 *
    (∑ m ∈ Finset.univ.erase (zeroIndex n), occ m) * (1 / (2 * Real.pi) ^ 3) =
      (∑ m ∈ Finset.univ.erase (zeroIndex n), occ m) / (a * (2 * (n : ℝ) + 1)) ^ 3
  field_simp [ha.ne', hN, Real.pi_ne_zero]

private lemma magnon_lower_periodic (J S a : ℝ) (hJ : 0 < J) (hS : 0 < S)
    (k : K₃) (hk : k ∈ spinWaveBrillouinZone a) :
    4 * (J * S * a ^ 2 / Real.pi ^ 2) * ‖k‖ ^ 2 ≤ magnonEnergy J S a k := by
  rw [magnonEnergy_eq, EuclideanSpace.real_norm_sq_eq]
  calc
    _ = 2 * J * S * (∑ i : Fin 3, (2 / Real.pi ^ 2) * (a * k i) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun i _ => by
        linarith only [Real.cos_le_one_sub_mul_cos_sq (hk i)]

private lemma bose_periodic_continuousAt (J S a T : ℝ)
    (hJ : 0 < J) (hS : 0 < S) (ha : 0 < a) (hT : 0 < T)
    (k : K₃) (hk : k ∈ spinWaveBrillouinZone a) (hne : k ≠ 0) :
    ContinuousAt (spinWaveBoseOccupation J S a T) k := by
  have hcont : Continuous (magnonEnergy J S a : K₃ → ℝ) := by
    have he := funext (magnonEnergy_eq (d := 3) J S a)
    rw [he]
    apply continuous_const.mul
    refine continuous_finsetSum Finset.univ
      (f := fun (i : Fin 3) (q : K₃) => 1 - Real.cos (a * q i)) fun i _ => ?_
    have hi : Continuous (fun q : K₃ => q i) := (EuclideanSpace.proj i).continuous
    exact continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul hi))
  have hnorm : 0 < ‖k‖ := norm_pos_iff.mpr hne
  have hE := (show 0 < 4 * (J * S * a ^ 2 / Real.pi ^ 2) * ‖k‖ ^ 2 by positivity).trans_le
    (magnon_lower_periodic J S a hJ hS k hk)
  have hden : Real.exp (magnonEnergy J S a k / T) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hE hT))).ne'
  have he : Continuous (fun q : K₃ => Real.exp (magnonEnergy J S a q / T) - 1) :=
    (Real.continuous_exp.comp (hcont.div_const T)).sub continuous_const
  exact continuousAt_const.div he.continuousAt hden

private lemma periodic_dominator_integrable (D T : ℝ) (hD : 0 < D) (hT : 0 < T) :
    Integrable (blochIntegrand D T) := by
  have hm : Measurable (blochIntegrand D T) := by unfold blochIntegrand; fun_prop
  have hp (k : K₃) : 0 ≤ blochIntegrand D T k := by
    unfold blochIntegrand
    exact div_nonneg zero_le_one (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hp), lintegral_bloch_scaling hD hT]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_blochIntegrand_lt_top

private lemma gridOccupation_bound (J S a T : ℝ)
    (hJ : 0 < J) (hS : 0 < S) (ha : 0 < a) (hT : 0 < T) (n : ℕ) (k : K₃) (hne : k ≠ 0) :
    ‖gridOccupation J S a T n k‖ ≤ blochIntegrand (J * S * a ^ 2 / Real.pi ^ 2) T k := by
  let D := J * S * a ^ 2 / Real.pi ^ 2
  have hD : 0 < D := by positivity
  have hq : 0 < ‖k‖ := norm_pos_iff.mpr hne
  have hp : 0 ≤ blochIntegrand D T k := by
    unfold blochIntegrand
    exact div_nonneg zero_le_one (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))
  by_cases hk : k ∈ halfOpenZone a
  · obtain ⟨m, hm⟩ := exists_gridCell a ha n k hk
    rw [gridOccupation_eq J S a T ha n k m hm]
    by_cases hz : m = zeroIndex n
    · subst m
      simpa [periodicMode_zero, spinWaveBoseOccupation, magnonEnergy_eq] using hp
    let q := spinWavePeriodicMode a n m
    have hn : ‖k‖ ≤ 2 * ‖q‖ := by
      calc
        ‖k‖ = ‖(k - q) + q‖ := by rw [sub_add_cancel]
        _ ≤ ‖k - q‖ + ‖q‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_sub_rev]
          linarith only [gridCell_dist a ha n m k hm, gridMode_norm_ge_width a ha n m hz]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hzone := zone_contains_halfOpen a ha
      (gridCell_subset a ha n m (periodicMode_mem_cell a ha n m))
    have hlower := magnon_lower_periodic J S a hJ hS q hzone
    have hE : D * ‖k‖ ^ 2 ≤ magnonEnergy J S a q := by
      have hr := mul_le_mul_of_nonneg_left hsq hD.le
      calc
        _ ≤ D * (2 * ‖q‖) ^ 2 := hr
        _ = 4 * D * ‖q‖ ^ 2 := by ring
        _ ≤ _ := hlower
    have hnE : 0 ≤ magnonEnergy J S a q := magnonEnergy_nonneg hJ.le hS.le a q
    have hnB : 0 ≤ spinWaveBoseOccupation J S a T q :=
      div_nonneg zero_le_one (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg hnE hT.le)))
    rw [Real.norm_of_nonneg hnB]
    change 1 / (Real.exp (magnonEnergy J S a q / T) - 1) ≤
      1 / (Real.exp (D * ‖k‖ ^ 2 / T) - 1)
    exact one_div_le_one_div_of_le
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
      (sub_le_sub_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hE hT.le)) 1)
  · rw [gridOccupation_zero_off J S a T ha n k hk, norm_zero]
    exact hp

private lemma gridOccupation_pointwise (J S a T : ℝ)
    (hJ : 0 < J) (hS : 0 < S) (ha : 0 < a) (hT : 0 < T) (k : K₃) (hne : k ≠ 0) :
    Tendsto (fun n => gridOccupation J S a T n k) atTop
      (𝓝 ((halfOpenZone a).indicator (spinWaveBoseOccupation J S a T) k)) := by
  by_cases hk : k ∈ halfOpenZone a
  · choose m hm using fun n => exists_gridCell a ha n k hk
    have hmode : Tendsto (fun n => spinWavePeriodicMode a n (m n)) atTop (𝓝 k) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp (gridWidth_tendsto a) ε hε)] with n hn
      have hn' : gridWidth a n < ε := by
        simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos (gridWidth_pos a ha n)] using hn
      exact (gridCell_dist a ha n (m n) k (hm n)).trans_lt hn'
    rw [indicator_of_mem hk]
    have h := (bose_periodic_continuousAt J S a T hJ hS ha hT k
      (zone_contains_halfOpen a ha hk) hne).tendsto.comp hmode
    exact h.congr' (Eventually.of_forall fun n => (gridOccupation_eq J S a T ha n k (m n) (hm n)).symm)
  · rw [indicator_of_notMem hk]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (gridOccupation_zero_off J S a T ha n k hk).symm)

/-- The zero-mode-omitted periodic density of the actual cosine magnon band
converges to its normalized first-zone volume integral. -/
theorem spin_wave_periodic_density_tendsto (J S a T : ℝ)
    (hJ : 0 < J) (hS : 0 < S) (ha : 0 < a) (hT : 0 < T) :
    Tendsto (spinWavePeriodicDensity J S a T) atTop (𝓝 (spinWaveBrillouinDensity J S a T)) := by
  have hnonzero : ∀ᵐ k : K₃ ∂volume, k ≠ 0 := by
    rw [ae_iff]
    simp
  have hlim : Tendsto (fun n => ∫ k : K₃, gridOccupation J S a T n k) atTop
      (𝓝 (∫ k in halfOpenZone a, spinWaveBoseOccupation J S a T k)) := by
    rw [← integral_indicator (halfOpenZone_measurable a)]
    apply tendsto_integral_filter_of_dominated_convergence
      (blochIntegrand (J * S * a ^ 2 / Real.pi ^ 2) T)
    · exact Eventually.of_forall fun n =>
        (integrable_finsetSum Finset.univ
          (fun m _ => cellOccupation_integrable J S a T ha n m)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => hnonzero.mono (gridOccupation_bound J S a T hJ hS ha hT n)
    · exact periodic_dominator_integrable _ _ (by positivity) hT
    · exact hnonzero.mono (gridOccupation_pointwise J S a T hJ hS ha hT)
  have h := hlim.mul_const (1 / (2 * Real.pi) ^ 3)
  rw [setIntegral_congr_set (zone_ae_eq_halfOpen a ha)] at h
  have hlimit : (∫ k in spinWaveBrillouinZone a, spinWaveBoseOccupation J S a T k) *
      (1 / (2 * Real.pi) ^ 3) = spinWaveBrillouinDensity J S a T := by
    unfold spinWaveBrillouinDensity
    exact mul_comm _ _
  rw [hlimit] at h
  exact h.congr' (Eventually.of_forall (gridOccupation_integral J S a T ha))

end Coelestis.MaterialsResponse
