import Coelestis.ClassicalDynamics.LJClusterSeparation

/-!
# MD-10 · Existence of finite Lennard–Jones cluster minimizers

For a finite collision-free cluster in positive dimension, compress each coordinate by keeping
the portions of the axis within one unit to the right of a particle coordinate. The resulting
configuration lies in a fixed box. Distances that change remain at or above the pair-potential
minimum, so the energy does not increase. A collinear trial configuration has nonpositive
energy. The sublevel separation bound then permits minimization on a compact subset of the box
away from collisions.

Local formalization: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open GeneralSoundnessKernel (Config CollisionFree sqDist unorderedPairs)
open GeneralRigidityUniqueness (GlobalMinimizer)
open LJ2DSeparationAndWitness (ljEnergy ljPair ljPair_strictMonoOn)
open MeasureTheory Set
open scoped BigOperators ENNReal

private theorem coordinateCompression {N : ℕ} (f : Fin N → ℝ) :
    ∃ g : Fin N → ℝ, (∀ i, g i ∈ Icc 0 (N : ℝ)) ∧
      ∀ i j, min 1 |f i - f j| ≤ |g i - g j| ∧ |g i - g j| ≤ |f i - f j| := by
  let intervals (i : Fin N) := Ioc (f i) (f i + 1)
  let S : Set ℝ := ⋃ i, intervals i
  let slice (x : ℝ) := S ∩ Iic x
  let G (x : ℝ) := volume.real (slice x)
  have hS : MeasurableSet S := MeasurableSet.iUnion (fun _ => measurableSet_Ioc)
  have hfinite : volume S ≠ ∞ := by
    apply ne_of_lt
    exact (measure_iUnion_fintype_le volume intervals).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ => measure_Ioc_lt_top)
  have hordered (i j : Fin N) (hij : f i ≤ f j) :
      min 1 (f j - f i) ≤ G (f j) - G (f i) ∧ G (f j) - G (f i) ≤ f j - f i := by
    have hslice : slice (f i) ⊆ slice (f j) :=
      fun _ hx => ⟨hx.1, hx.2.trans hij⟩
    have hdiff : slice (f j) \ slice (f i) = S ∩ Ioc (f i) (f j) := by
      ext x
      constructor
      · rintro ⟨⟨hSx, hxj⟩, hxi⟩
        exact ⟨hSx, lt_of_not_ge (fun hx => hxi ⟨hSx, hx⟩), hxj⟩
      · rintro ⟨hSx, hxi, hxj⟩
        exact ⟨⟨hSx, hxj⟩, fun hx => hxi.not_ge hx.2⟩
    have hvolume : G (f j) - G (f i) = volume.real (S ∩ Ioc (f i) (f j)) := by
      rw [← hdiff]
      exact (measureReal_sdiff hslice (hS.inter measurableSet_Iic)
        (measure_ne_top_of_subset inter_subset_left hfinite)).symm
    have hincl : Ioc (f i) (min (f i + 1) (f j)) ⊆ S ∩ Ioc (f i) (f j) := by
      intro x hx
      exact ⟨mem_iUnion.mpr ⟨i, hx.1, hx.2.trans (min_le_left _ _)⟩,
        hx.1, hx.2.trans (min_le_right _ _)⟩
    have hshort : f i ≤ min (f i + 1) (f j) := le_min (by linarith) hij
    constructor
    · calc
        min 1 (f j - f i) = volume.real (Ioc (f i) (min (f i + 1) (f j))) := by
          rw [Real.volume_real_Ioc_of_le hshort, ← min_sub_sub_right, add_sub_cancel_left]
        _ ≤ volume.real (S ∩ Ioc (f i) (f j)) :=
          measureReal_mono hincl (measure_ne_top_of_subset inter_subset_left hfinite)
        _ = G (f j) - G (f i) := hvolume.symm
    · rw [hvolume, ← Real.volume_real_Ioc_of_le hij]
      exact measureReal_mono inter_subset_right measure_Ioc_lt_top.ne
  refine ⟨G ∘ f, ?_, ?_⟩
  · intro i
    refine ⟨measureReal_nonneg, ?_⟩
    calc
      G (f i) ≤ volume.real S := measureReal_mono inter_subset_left hfinite
      _ ≤ ∑ j, volume.real (intervals j) := measureReal_iUnion_fintype_le intervals
      _ = N := by simp [intervals, Real.volume_real_Ioc]
  · intro i j
    change min 1 |f i - f j| ≤ |G (f i) - G (f j)| ∧
      |G (f i) - G (f j)| ≤ |f i - f j|
    rcases le_total (f i) (f j) with hij | hji
    · have h := hordered i j hij
      have hG := (le_min (by norm_num : (0 : ℝ) ≤ 1) (sub_nonneg.mpr hij)).trans h.1
      rw [abs_sub_comm (f i) (f j), abs_sub_comm (G (f i)) (G (f j)),
        abs_of_nonneg (sub_nonneg.mpr hij), abs_of_nonneg hG]
      exact h
    · have h := hordered j i hji
      have hG := (le_min (by norm_num : (0 : ℝ) ≤ 1) (sub_nonneg.mpr hji)).trans h.1
      rw [abs_of_nonneg (sub_nonneg.mpr hji), abs_of_nonneg hG]
      exact h

private theorem compressCluster {d N : ℕ} (X : Config d N) (hX : CollisionFree X) :
    ∃ Y : Config d N, (∀ i k, Y i k ∈ Icc 0 (N : ℝ)) ∧ CollisionFree Y ∧
      ljEnergy d N Y ≤ ljEnergy d N X := by
  classical
  choose g hg hdiff using fun k : Fin d => coordinateCompression (fun i => X i k)
  let Y : Config d N := fun i k => g k i
  have hdist (i j : Fin N) : sqDist Y i j ≤ sqDist X i j :=
    Finset.sum_le_sum fun k _ => sq_le_sq.mpr (hdiff k i j).2
  have hchange (i j : Fin N) : sqDist Y i j = sqDist X i j ∨ 1 ≤ sqDist Y i j := by
    by_cases hsmall : ∀ k : Fin d, |X i k - X j k| ≤ 1
    · left
      unfold sqDist
      refine Finset.sum_congr rfl fun k _ => ?_
      have h := hdiff k i j
      rw [min_eq_right (hsmall k)] at h
      exact le_antisymm (sq_le_sq.mpr h.2) (sq_le_sq.mpr h.1)
    · push_neg at hsmall
      obtain ⟨k, hk⟩ := hsmall
      right
      have h := (hdiff k i j).1
      rw [min_eq_left hk.le] at h
      calc
        1 ≤ (Y i k - Y j k) ^ 2 := by
          simpa only [one_pow] using
            (sq_le_sq.mpr (by simpa only [abs_one] using h) :
              (1 : ℝ) ^ 2 ≤ (Y i k - Y j k) ^ 2)
        _ ≤ sqDist Y i j :=
          Finset.single_le_sum (f := fun a => (Y i a - Y j a) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  refine ⟨Y, fun i k => hg k i, ?_, ?_⟩
  · intro i j hij
    rcases hchange i j with hsame | hfar
    · rw [hsame]
      exact hX i j hij
    · exact zero_lt_one.trans_le hfar
  · unfold ljEnergy
    refine Finset.sum_le_sum fun p _ => ?_
    rcases hchange p.1 p.2 with hsame | hfar
    · rw [hsame]
    · have hle := hdist p.1 p.2
      exact ljPair_strictMonoOn.monotoneOn hfar (hfar.trans hle) hle

private theorem ljPair_nonpos {q : ℝ} (hq : 1 ≤ q) : ljPair q ≤ 0 := by
  have hinv : 0 ≤ q⁻¹ := inv_nonneg.mpr (zero_le_one.trans hq)
  have hpow : q⁻¹ ^ 3 ≤ 1 := by
    simpa using pow_le_pow_left₀ hinv (inv_le_one_of_one_le₀ hq) 3
  have hprod : q⁻¹ ^ 3 * (2 - q⁻¹ ^ 3) ≥ 0 :=
    mul_nonneg (pow_nonneg hinv _) (by linarith)
  unfold ljPair
  nlinarith only [hprod]

/-- The finite collision-free Lennard–Jones problem has a global minimizer. -/
theorem ljCluster_global_minimizer_exists {d N : ℕ} (hd : 0 < d) :
    ∃ X : Config d N, GlobalMinimizer (ljEnergy d N) X := by
  classical
  let t : ℝ := (N.choose 2 : ℝ)
  let a : ℝ := (t + 2)⁻¹
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have ha : 0 < a := inv_pos.mpr (by linarith)
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hcut : (0 : ℝ) + (N.choose 2 : ℝ) - 1 < ljPair a := by
    change 0 + t - 1 < ljPair ((t + 2)⁻¹)
    have hcube : t + 2 ≤ (t + 2) ^ 3 := le_self_pow₀ (by linarith) (by decide)
    have hsquare : t + 1 ≤ (t + 1) ^ 2 := le_self_pow₀ (by linarith) (by decide)
    have hmono : (t + 1) ^ 2 ≤ ((t + 2) ^ 3 - 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    simp only [ljPair, inv_inv]
    nlinarith only [hsquare, hmono]
  let T : Config d N := fun i _ => (i.val : ℝ)
  have htrial (i j : Fin N) (hij : i ≠ j) : 1 ≤ sqDist T i j := by
    let k : Fin d := ⟨0, hd⟩
    have habs : 1 ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (show i.val < j.val from hlt)
        have hsign : (i.val : ℝ) - (j.val : ℝ) ≤ 0 := by linarith
        rw [abs_of_nonpos hsign]
        linarith
      · have h : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (show j.val < i.val from hgt)
        have hsign : 0 ≤ (i.val : ℝ) - (j.val : ℝ) := by linarith
        rw [abs_of_nonneg hsign]
        linarith
    calc
      1 ≤ (T i k - T j k) ^ 2 := by
        simpa only [one_pow] using
          (sq_le_sq.mpr (by simpa only [abs_one] using habs) :
            (1 : ℝ) ^ 2 ≤ ((i.val : ℝ) - (j.val : ℝ)) ^ 2)
      _ ≤ sqDist T i j :=
        Finset.single_le_sum (f := fun b => (T i b - T j b) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  let B : Set (Config d N) := Icc (fun _ _ => 0) (fun _ _ => (N : ℝ))
  let K : Set (Config d N) := B ∩ ⋂ i : Fin N, ⋂ j : Fin N,
    ⋂ _ : i ≠ j, {X | a ≤ sqDist X i j}
  have hcont (i j : Fin N) : Continuous (fun X : Config d N => sqDist X i j) := by
    unfold sqDist
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_apply_apply i k).sub (continuous_apply_apply j k)).pow 2
  have hK : IsCompact K := by
    refine (show IsCompact B from isCompact_Icc).inter_right ?_
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_le continuous_const (hcont i j)
  have hKsep {X : Config d N} (hX : X ∈ K) (i j : Fin N) (hij : i ≠ j) :
      a ≤ sqDist X i j :=
    mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hX.2 i) j) hij
  have hT : T ∈ K := by
    refine ⟨⟨fun i _ => Nat.cast_nonneg _, fun i _ => ?_⟩, ?_⟩
    · change (i.val : ℝ) ≤ (N : ℝ)
      exact_mod_cast i.isLt.le
    · exact mem_iInter.mpr fun i => mem_iInter.mpr fun j => mem_iInter.mpr fun hij =>
        ha₁.trans (htrial i j hij)
  have hTE : ljEnergy d N T ≤ 0 := by
    unfold ljEnergy
    refine Finset.sum_nonpos fun p hp => ljPair_nonpos (htrial p.1 p.2 ?_)
    exact (Finset.mem_filter.mp hp).2.ne
  have hE : ContinuousOn (ljEnergy d N) K := by
    unfold ljEnergy ljPair
    refine continuousOn_finsetSum _ fun p hp => ?_
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
    have hi := (hcont p.1 p.2).continuousOn.inv₀
      (fun X hX => (ha.trans_le (hKsep hX p.1 p.2 hne)).ne')
    exact (hi.pow 6).sub (continuousOn_const.mul (hi.pow 3))
  obtain ⟨X, hX, hmin⟩ := hK.exists_isMinOn ⟨T, hT⟩ hE
  have hbound := isMinOn_iff.mp hmin
  refine ⟨X, fun i j hij => ha.trans_le (hKsep hX i j hij), ?_⟩
  intro Z hZ
  by_cases hZE : ljEnergy d N Z ≤ 0
  · obtain ⟨Y, hYbox, hYfree, hYE⟩ := compressCluster Z hZ
    have hsep := ljCluster_sublevel_separation Y hYfree (hYE.trans hZE) ha ha₁ hcut
    have hY : Y ∈ K := by
      refine ⟨⟨fun i k => (hYbox i k).1, fun i k => (hYbox i k).2⟩, ?_⟩
      exact mem_iInter.mpr fun i => mem_iInter.mpr fun j => mem_iInter.mpr fun hij =>
        (hsep i j hij).le
    exact (hbound Y hY).trans hYE
  · exact (hbound T hT).trans (hTE.trans (le_of_not_ge hZE))

end Coelestis.ClassicalDynamics
