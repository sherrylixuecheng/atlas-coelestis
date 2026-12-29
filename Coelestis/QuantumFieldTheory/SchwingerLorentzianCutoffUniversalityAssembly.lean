import Coelestis.QuantumFieldTheory.SchwingerLorentzianFourierProjectionAssembly

/-!
# Shape independence of the projected Schwinger imaginary density

A finite longitudinal set fits inside the known crossing, switching,
and two-tail partition. The finite projected Dirac determinant has
nonnegative channel logarithms, so arbitrary finite masks between
a crossing-and-switching core and a rectangular enclosure inherit
the imaginary density of the two extremal cutoffs. The transverse
core only needs to cover each fixed bounded momentum region
eventually. The cutoffs may be non-nested and may mix longitudinal
and transverse momenta.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace Coelestis.QuantumFieldTheory

/-- One pair of tail lengths encloses every member of a prescribed
finite set of longitudinal indices. -/
theorem schwinger_longitudinal_bins_enclose_finite
    (b L T r : ℝ) (hb : 0 < b) (hL : 0 < L) (hr : 0 ≤ r) (hWidth : 2 * r ≤ T)
    (J : Finset ℤ) :
    ∃ N : ℕ, J ⊆ schwingerSwitchedLongitudinalBins b L T r N N := by
  classical
  let Δ := 2 * Real.pi / L
  let P := b * r
  have hΔ : 0 < Δ := by dsimp only [Δ]; positivity
  have hP : 0 ≤ P := mul_nonneg hb.le hr
  have hT : 0 ≤ T := by linarith
  let q (j : ℤ) := Δ * (j : ℝ)
  have hEach (j : ℤ) : ∃ N : ℕ, j ∈ schwingerSwitchedLongitudinalBins b L T r N N := by
    by_cases hPlus : P < q j
    · have hJ : ⌊P / Δ⌋ < j := Int.floor_lt.mpr
        ((div_lt_iff₀ hΔ).mpr (by simpa only [q, mul_comm] using hPlus))
      let a := j - (⌊P / Δ⌋ + 1)
      let i := a.toNat
      have ha : 0 ≤ a := by dsimp only [a]; omega
      have hi : (i : ℤ) = a := Int.toNat_of_nonneg ha
      have hIndex : schwingerPositiveTailIndex L (b * r) i = j := by
        change ⌊P / Δ⌋ + 1 + (i : ℤ) = j
        rw [hi]
        dsimp only [a]
        omega
      refine ⟨i + 1, Finset.mem_union_left _ (Finset.mem_union_right _ ?_)⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self _), hIndex⟩
    by_cases hMinus : q j + b * T < -P
    · have hJ : j < ⌈(-P - b * T) / Δ⌉ := Int.lt_ceil.mpr
        ((lt_div_iff₀ hΔ).mpr (by dsimp only [q] at hMinus; linarith))
      let a := ⌈(-P - b * T) / Δ⌉ - 1 - j
      let i := a.toNat
      have ha : 0 ≤ a := by dsimp only [a]; omega
      have hi : (i : ℤ) = a := Int.toNat_of_nonneg ha
      have hIndex : schwingerNegativeTailIndex b L T (b * r) i = j := by
        change ⌈(-P - b * T) / Δ⌉ - 1 - (i : ℤ) = j
        rw [hi]
        dsimp only [a]
        omega
      refine ⟨i + 1, Finset.mem_union_right _ ?_⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self _), hIndex⟩
    have hEdge (he : j ∈ schwingerSwitchEdgeBins b L T P) :
        j ∈ schwingerSwitchedLongitudinalBins b L T r 0 0 :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ he))
    have hFloor (a : ℝ) (ha : q j ≤ a) : j ≤ ⌊a / Δ⌋ :=
      Int.le_floor.mpr ((le_div_iff₀ hΔ).mpr (by simpa only [q, mul_comm] using ha))
    have hCeil (a : ℝ) (ha : a ≤ q j) : ⌈a / Δ⌉ ≤ j :=
      Int.ceil_le.mpr ((div_le_iff₀ hΔ).mpr (by simpa only [q, mul_comm] using ha))
    by_cases hStart : -P ≤ q j
    · exact ⟨0, hEdge (Finset.mem_union_left _
        (Finset.mem_Icc.mpr ⟨hCeil _ hStart, hFloor _ (le_of_not_gt hPlus)⟩))⟩
    by_cases hEnd : q j + b * T ≤ P
    · exact ⟨0, hEdge (Finset.mem_union_right _
        (Finset.mem_Icc.mpr ⟨hCeil _ (by linarith [le_of_not_gt hMinus]),
          hFloor _ (by linarith)⟩))⟩
    let i := (-j).toNat
    have hj : j ≤ 0 := by
      have hq : q j < 0 := (lt_of_not_ge hStart).trans_le (neg_nonpos.mpr hP)
      have hj' : (j : ℝ) < 0 := neg_of_mul_neg_right hq hΔ.le
      exact_mod_cast hj'.le
    have hi : (i : ℤ) = -j := Int.toNat_of_nonneg (neg_nonneg.mpr hj)
    have hiR : (i : ℝ) = -(j : ℝ) := by exact_mod_cast hi
    have hCross : b * schwingerCrossingTime b L i = -q j := by
      simp only [schwingerCrossingTime, hiR, q, Δ]
      field_simp [hb.ne', hL.ne', Real.pi_ne_zero] <;> ring
    have hCore : i ∈ schwingerInteriorBins b L T r :=
      (schwinger_interior_bins_mem b L T r hb hL hr hWidth i).mpr
        ⟨(mul_lt_mul_iff_right₀ hb).mp (by dsimp only [P] at hStart; linarith [lt_of_not_ge hStart]),
          (mul_le_mul_iff_right₀ hb).mp (by dsimp only [P] at hEnd; linarith [lt_of_not_ge hEnd])⟩
    refine ⟨0, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))⟩
    exact Finset.mem_image.mpr ⟨i, hCore, by omega⟩
  choose N hN using hEach
  refine ⟨J.sup N, fun j hj => ?_⟩
  have hLe : N j ≤ J.sup N := Finset.le_sup hj
  have hSub (U V : ℕ) (huv : U ≤ V) :
      schwingerSwitchedLongitudinalBins b L T r U U ⊆
        schwingerSwitchedLongitudinalBins b L T r V V := by
    unfold schwingerSwitchedLongitudinalBins
    exact Finset.union_subset_union
      (Finset.union_subset_union (Finset.Subset.refl _) (Finset.image_subset_image (Finset.range_mono huv)))
      (Finset.image_subset_image (Finset.range_mono huv))
  exact hSub _ _ hLe (hN j)

/-- The negative logarithm of vacuum persistence for a finite Fourier mask equals
the sum of its nonnegative two-spin channel logarithms. -/
theorem schwinger_projected_switched_det_log_loss
    (b m L T : ℝ) (hb : 0 < b) (hm : 0 < m) (hT : 0 ≤ T)
    (n : ℕ) (S : Finset ((ℤ × ℤ) × ℤ))
    (U : (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
    (hU : ∀ j k, (U j k)ᴴ * U j k = 1)
    (u v uVac vVac : (ℤ × ℤ) → ℤ → ℝ → ℂ) :
    let M := fun j =>
      let x := schwingerTransverseCellPoint n j
      Real.sqrt (m ^ 2 + x.1 ^ 2 + x.2 ^ 2)
    let p := fun k : ℤ => (2 * Real.pi / L) * (k : ℝ)
    (∀ j k, IsSchwingerDiracMode b (p k) (M j) (u j k) (v j k) ∧
      (∀ t, Complex.normSq (u j k t) + Complex.normSq (v j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p k) (M j) (u j k 0) (v j k 0) = 0) →
    (∀ j k, IsSchwingerDiracMode 0 (p k) (M j) (uVac j k) (vVac j k) ∧
      (∀ t, Complex.normSq (uVac j k t) + Complex.normSq (vVac j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p k) (M j) (uVac j k 0) (vVac j k 0) = 0) →
    let loss := fun i : (ℤ × ℤ) × ℤ =>
      -Real.log (1 - schwingerPositiveEnergyWeight (p i.2 + b * T) (M i.1)
        (u i.1 i.2 T) (v i.1 i.2 T))
    (∀ i, 0 ≤ loss i) ∧
    -Real.log (Complex.normSq (schwingerProjectedSwitchedDet b m L T n S U u v uVac vVac)) =
      ∑ i ∈ S, (2 : ℝ) * loss i := by
  dsimp only
  intro hMode hVac
  classical
  let M := fun j =>
    let x := schwingerTransverseCellPoint n j
    Real.sqrt (m ^ 2 + x.1 ^ 2 + x.2 ^ 2)
  let p := fun k : ℤ => (2 * Real.pi / L) * (k : ℝ)
  let q (i : (ℤ × ℤ) × ℤ) := schwingerPositiveEnergyWeight (p i.2 + b * T) (M i.1)
    (u i.1 i.2 T) (v i.1 i.2 T)
  let α (i : (ℤ × ℤ) × ℤ) :=
    schwingerDiracBoundaryRatioDet (p i.2 + b * T) (p i.2) (M i.1) T
      (u i.1 i.2) (v i.1 i.2) (uVac i.1 i.2) (vVac i.1 i.2)
  have hM (j : ℤ × ℤ) : 0 < M j := by dsimp only [M]; positivity
  have hUnit (j : ℤ × ℤ) (k : ℤ) :
      ‖schwingerNegativeBandAmplitude (p k) (M j) (uVac j k T) (vVac j k T)‖ = 1 :=
    schwinger_prepared_zero_slope_unit_modulus (p k) (M j) T (hM j) hT
      (uVac j k) (vVac j k) (hVac j k).1 (hVac j k).2.1 (hVac j k).2.2
  have hRef (j : ℤ × ℤ) (k : ℤ) :
      schwingerNegativeBandAmplitude (p k) (M j) (uVac j k T) (vVac j k T) ≠ 0 :=
    norm_pos_iff.mp (by rw [hUnit]; norm_num)
  have hSafe (i : (ℤ × ℤ) × ℤ) : 0 < 1 - q i := by
    have h := schwinger_fixed_upper_row_nonzero b (p i.2) (M i.1) T (p i.2 + b * T)
      hb.le (hM i.1) hT le_rfl (u i.1 i.2) (v i.1 i.2) (hMode i.1 i.2).1
      (hMode i.1 i.2).2.1 (hMode i.1 i.2).2.2
    rw [← schwinger_negative_band_amplitude_normSq _ _ (hM i.1) _ _ ((hMode i.1 i.2).2.1 T)]
    exact Complex.normSq_pos.mpr h
  have hNonneg (i : (ℤ × ℤ) × ℤ) : 0 ≤ q i :=
    (schwinger_energy_weight_angular_deriv_bound b (p i.2) (M i.1) hb (hM i.1)
      (u i.1 i.2) (v i.1 i.2) (hMode i.1 i.2).1 (hMode i.1 i.2).2.1 T).2.1.1
  have hSq (i : (ℤ × ℤ) × ℤ) : Complex.normSq (α i) = 1 - q i := by
    dsimp only [α]
    rw [schwinger_dirac_boundary_ratio_det _ _ _ _ _ _ _ _ (hRef i.1 i.2),
      Complex.normSq_div, Complex.normSq_eq_norm_sq (schwingerNegativeBandAmplitude (p i.2) (M i.1)
        (uVac i.1 i.2 T) (vVac i.1 i.2 T)), hUnit, one_pow, div_one]
    exact schwinger_negative_band_amplitude_normSq _ _ (hM i.1) _ _ ((hMode i.1 i.2).2.1 T)
  refine ⟨fun i => neg_nonneg.mpr (Real.log_nonpos (hSafe i).le (by linarith [hNonneg i])), ?_⟩
  change _ = ∑ i ∈ S, (2 : ℝ) * (-Real.log (1 - q i))
  rw [schwinger_projected_switched_det_eq b m L T n S U hU u v uVac vVac hRef,
    (schwinger_two_spin_overlap_determinant S α (fun _ => 0)).2]
  simp_rw [hSq]
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (hSafe i).ne'), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_pow]
  push_cast
  ring

/-- The normalized imaginary determinant density has the same
limit for any finite shape containing the crossing-and-switching
core on an eventual transverse compact cover. A finite mask may
have arbitrary holes outside that core, and may retain different
longitudinal frequencies at different transverse points. -/
theorem schwinger_projected_cutoff_shape_universality
    (b m : ℝ) (hb : 0 < b) (hm : 0 < m)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (S : ℕ → Finset ((ℤ × ℤ) × ℤ)) (cells : ℕ → Finset (ℤ × ℤ))
    (U : ℕ → (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
    (hU : ∀ n j k, (U n j k)ᴴ * U n j k = 1)
    (u v uVac vVac : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ) :
    let J := fun n (x : ℝ × ℝ) => (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    (∀ K : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K → J n x ∈ cells n) →
    (∀ᶠ n in atTop, (cells n).product (schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) 0 0)
      ⊆ S n) →
    (∀ n j k, IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
      (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0) →
    (∀ n j k, IsSchwingerDiracMode 0 (p n k) (M n j) (uVac n j k) (vVac n j k) ∧
      (∀ t, Complex.normSq (uVac n j k t) + Complex.normSq (vVac n j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p n k) (M n j) (uVac n j k 0) (vVac n j k 0) = 0) →
    Tendsto (fun n =>
      -Real.log (Complex.normSq (schwingerProjectedSwitchedDet b m (L n) (T n) n
        (S n) (U n) (u n) (v n) (uVac n) (vVac n))) /
        (L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2)) atTop
      (𝓝 (limUnder (𝓝[>] (0 : ℝ)) (fun ε => 2 * (schwingerClockwiseInfiniteIntegral b m 0 ε).im))) := by
  dsimp only
  intro hCover hBelow hMode hVac
  classical
  let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
    (schwingerTransverseCellPoint n j).2 ^ 2)
  let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
  let q (n : ℕ) (i : (ℤ × ℤ) × ℤ) :=
    schwingerPositiveEnergyWeight (p n i.2 + b * T n) (M n i.1)
      (u n i.1 i.2 (T n)) (v n i.1 i.2 (T n))
  let loss (n : ℕ) (i : (ℤ × ℤ) × ℤ) := -Real.log (1 - q n i)
  let V (n : ℕ) := L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2
  let P (n : ℕ) (F : Finset ((ℤ × ℤ) × ℤ)) := (∑ i ∈ F, (2 : ℝ) * loss n i) / V n
  have hT (n : ℕ) : 0 < T n := (mul_pos two_pos (hr n)).trans_le (hWidth n)
  have hV (n : ℕ) : 0 < V n := by
    dsimp only [V]
    exact mul_pos (mul_pos (mul_pos (hL n) (hT n)) (by positivity)) (by positivity)
  have hM (n : ℕ) (j : ℤ × ℤ) : 0 < M n j := by dsimp only [M]; positivity
  have hQ (n : ℕ) (i : (ℤ × ℤ) × ℤ) : q n i < 1 := by
    have h := schwinger_fixed_upper_row_nonzero b (p n i.2) (M n i.1) (T n)
      (p n i.2 + b * T n) hb.le (hM n i.1) (hT n).le le_rfl (u n i.1 i.2) (v n i.1 i.2)
      (hMode n i.1 i.2).1 (hMode n i.1 i.2).2.1 (hMode n i.1 i.2).2.2
    have hSq := schwinger_negative_band_amplitude_normSq (p n i.2 + b * T n)
      (M n i.1) (hM n i.1) (u n i.1 i.2 (T n)) (v n i.1 i.2 (T n))
      ((hMode n i.1 i.2).2.1 (T n))
    change Complex.normSq _ = 1 - q n i at hSq
    linarith only [hSq, Complex.normSq_pos.mpr h]
  have hLog (n : ℕ) (F : Finset ((ℤ × ℤ) × ℤ)) :=
    schwinger_projected_switched_det_log_loss b m (L n) (T n) hb hm (hT n).le n F
      (U n) (hU n) (u n) (v n) (uVac n) (vVac n) (hMode n) (hVac n)
  have hMono (n : ℕ) : Monotone (P n) := by
    intro A B hAB
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg hAB
        (fun i _ _ => mul_nonneg two_pos.le ((hLog n B).1 i))) (hV n).le
  let canonical (n a c : ℕ) (C : Finset (ℤ × ℤ)) :=
    C.product (schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) a c)
  have hCanonical (A B : ℕ → ℕ) (C : ℕ → Finset (ℤ × ℤ))
      (hC : ∀ K : ℝ, ∀ᶠ n in atTop,
        ∀ x : ℝ × ℝ, ‖x‖ ≤ K → (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋) ∈ C n) :
      Tendsto (fun n => P n (canonical n (A n) (B n) (C n))) atTop
        (𝓝 (schwingerCausalProperTimeDecay b m 0)) := by
    apply (schwinger_switched_joint_cell_integral_tendsto b m 0 hb hm L T r hL hr hWidth
      hGrowL hGrowT hMargin hRelative hThin hVolume A B C u v hC
        (fun n j k _ => hMode n j k)).congr
    intro n
    rw [schwinger_switched_cell_integral_eq_determinant b m (L n) (T n) (r n) hb hm (hT n).le
        (A n) (B n) n (C n) (u n) (v n) (fun j _ k _ => hMode n j k),
      schwinger_switched_mesh_action_imaginary b m (L n) (T n) (r n) hb hm (hT n).le
        (A n) (B n) n (C n) (u n) (v n) (fun j _ k _ => hMode n j k)]
    change -Real.log (spinorVacuumProduct (canonical n (A n) (B n) (C n)) (fun _ => 2) (q n)) /
      V n = P n (canonical n (A n) (B n) (C n))
    rw [spinorVacuumProduct_rate _ _ _ _ (fun i _ => hQ n i)]
    simp only [P, Finset.sum_div, Nat.cast_ofNat]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hEnclose (n : ℕ) := schwinger_longitudinal_bins_enclose_finite b (L n) (T n) (r n)
    hb (hL n) (hr n).le (hWidth n) ((S n).image Prod.snd)
  choose N hN using hEnclose
  let upper (n : ℕ) := cells n ∪ (S n).image Prod.fst
  have hAbove (n : ℕ) : S n ⊆ canonical n (N n) (N n) (upper n) := by
    intro i hi
    exact Finset.mem_product.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi), hN n (Finset.mem_image_of_mem _ hi)⟩
  have hUpperCover (K : ℝ) := (hCover K).mono
    (fun n hn x hx => Finset.mem_union_left ((S n).image Prod.fst) (hn x hx))
  have hMiddle : Tendsto (fun n => P n (S n)) atTop (𝓝 (schwingerCausalProperTimeDecay b m 0)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hCanonical (fun _ => 0) (fun _ => 0) cells hCover)
      (hCanonical N N upper (fun K => hUpperCover K))
      (hBelow.mono fun n hn => hMono n hn)
      (Eventually.of_forall fun n => hMono n (hAbove n))
  rw [(schwinger_clockwise_full_decay b m hb hm).limUnder_eq]
  apply hMiddle.congr
  intro n
  change P n (S n) =
    -Real.log (Complex.normSq (schwingerProjectedSwitchedDet b m (L n) (T n) n
      (S n) (U n) (u n) (v n) (uVac n) (vVac n))) / V n
  rw [(hLog n (S n)).2] <;> rfl

/-- Uniformity over moving finite masks implies summability over the
whole lattice at sufficiently large volume and controls the
thermodynamic limit of its full sum. -/
private theorem schwinger_nonnegative_exhaustion_full_sum {ι : Type*}
    (f : ℕ → ι → ℝ) (hf : ∀ n i, 0 ≤ f n i) (C : ℕ → Finset ι) (a : ℝ)
    (hCut : ∀ S : ℕ → Finset ι, (∀ᶠ n in atTop, C n ⊆ S n) →
      Tendsto (fun n => ∑ i ∈ S n, f n i) atTop (𝓝 a)) :
    (∀ᶠ n in atTop, Summable (f n)) ∧ Tendsto (fun n => ∑' i, f n i) atTop (𝓝 a) := by
  classical
  have hUniform (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ S : Finset ι, (∑ i ∈ S, f n i) ≤ a + ε := by
    let Bad (n : ℕ) := ∃ S : Finset ι, a + ε < ∑ i ∈ S, f n i
    let Y (n : ℕ) := if h : Bad n then Classical.choose h else ∅
    let X (n : ℕ) := C n ∪ Y n
    have hX := hCut X (Eventually.of_forall fun n => Finset.subset_union_left)
    filter_upwards [hX.eventually_lt_const (lt_add_of_pos_right _ hε)] with n hn
    intro S
    by_contra! h
    have hb : Bad n := ⟨S, h⟩
    have hY : a + ε < ∑ i ∈ Y n, f n i := by
      simpa only [Y, dif_pos hb] using Classical.choose_spec hb
    have hXY : (∑ i ∈ Y n, f n i) ≤ ∑ i ∈ X n, f n i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun i _ _ => hf n i)
    exact (not_lt_of_ge hXY) (hn.trans hY)
  have hSummable : ∀ᶠ n in atTop, Summable (f n) :=
    (hUniform 1 one_pos).mono fun n h => summable_of_sum_le (hf n) h
  refine ⟨hSummable, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hLower := hCut C (Eventually.of_forall fun _ => (Finset.Subset.refl _))
  filter_upwards [hSummable, hUniform (ε / 2) (half_pos hε),
    hLower.eventually_const_lt (sub_lt_self _ (half_pos hε))] with n hs hu hl
  have hBelow : (∑ i ∈ C n, f n i) ≤ ∑' i, f n i :=
    hs.sum_le_tsum (C n) (fun i _ => hf n i)
  have hAbove : (∑' i, f n i) ≤ a + ε / 2 := hs.tsum_le_of_sum_le hu
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The normalized imaginary density of the full periodic box is
defined independently of the proper-time expression by the
directed limit over all finite Fourier projections of its Dirac
mixed-boundary determinant. -/
noncomputable def schwingerFullBoxImaginaryDensity (b m L T : ℝ) (n : ℕ)
    (U : (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
    (u v uVac vVac : (ℤ × ℤ) → ℤ → ℝ → ℂ) : ℝ :=
  limUnder (atTop : Filter (Finset ((ℤ × ℤ) × ℤ)))
    (fun S => -Real.log (Complex.normSq
      (schwingerProjectedSwitchedDet b m L T n S U u v uVac vVac)) /
      (L * T * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2))

/-- For sufficiently large boxes the complete Fourier-mode imaginary
action is a convergent directed limit. Its thermodynamic limit
coincides with the full clockwise proper-time imaginary density.
The finite Fourier cutoffs in the inner limit are independent of
the outer large-box path. -/
theorem schwinger_full_box_imaginary_density_limit
    (b m : ℝ) (hb : 0 < b) (hm : 0 < m)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (cells : ℕ → Finset (ℤ × ℤ))
    (U : ℕ → (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
    (hU : ∀ n j k, (U n j k)ᴴ * U n j k = 1)
    (u v uVac vVac : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ) :
    let J := fun n (x : ℝ × ℝ) => (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    (∀ K : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K → J n x ∈ cells n) →
    (∀ n j k, IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
      (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0) →
    (∀ n j k, IsSchwingerDiracMode 0 (p n k) (M n j) (uVac n j k) (vVac n j k) ∧
      (∀ t, Complex.normSq (uVac n j k t) + Complex.normSq (vVac n j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p n k) (M n j) (uVac n j k 0) (vVac n j k 0) = 0) →
    (∀ᶠ n in atTop,
      Tendsto (fun S => -Real.log (Complex.normSq (schwingerProjectedSwitchedDet
        b m (L n) (T n) n S (U n) (u n) (v n) (uVac n) (vVac n))) /
        (L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2)) atTop
        (𝓝 (schwingerFullBoxImaginaryDensity b m (L n) (T n) n
          (U n) (u n) (v n) (uVac n) (vVac n)))) ∧
    Tendsto (fun n => schwingerFullBoxImaginaryDensity b m (L n) (T n) n
      (U n) (u n) (v n) (uVac n) (vVac n)) atTop
      (𝓝 (limUnder (𝓝[>] (0 : ℝ)) (fun ε => 2 * (schwingerClockwiseInfiniteIntegral b m 0 ε).im))) := by
  dsimp only
  intro hCover hMode hVac
  classical
  let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
    (schwingerTransverseCellPoint n j).2 ^ 2)
  let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
  let q (n : ℕ) (i : (ℤ × ℤ) × ℤ) :=
    schwingerPositiveEnergyWeight (p n i.2 + b * T n) (M n i.1)
      (u n i.1 i.2 (T n)) (v n i.1 i.2 (T n))
  let V (n : ℕ) := L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2
  let f (n : ℕ) (i : (ℤ × ℤ) × ℤ) := (2 : ℝ) * (-Real.log (1 - q n i)) / V n
  let D (n : ℕ) (S : Finset ((ℤ × ℤ) × ℤ)) :=
    -Real.log (Complex.normSq (schwingerProjectedSwitchedDet
      b m (L n) (T n) n S (U n) (u n) (v n) (uVac n) (vVac n))) / V n
  let C (n : ℕ) := (cells n).product (schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) 0 0)
  let a := limUnder (𝓝[>] (0 : ℝ)) (fun ε => 2 * (schwingerClockwiseInfiniteIntegral b m 0 ε).im)
  have hT (n : ℕ) : 0 < T n := (mul_pos two_pos (hr n)).trans_le (hWidth n)
  have hLog (n : ℕ) (S : Finset ((ℤ × ℤ) × ℤ)) :=
    schwinger_projected_switched_det_log_loss b m (L n) (T n) hb hm (hT n).le n S
      (U n) (hU n) (u n) (v n) (uVac n) (vVac n) (hMode n) (hVac n)
  have hNonneg (n : ℕ) (i : (ℤ × ℤ) × ℤ) : 0 ≤ f n i :=
    div_nonneg (mul_nonneg two_pos.le ((hLog n ∅).1 i)) (by
      dsimp only [V]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hL n).le (hT n).le) (sq_nonneg _)) (sq_nonneg _))
  have hEq (n : ℕ) (S : Finset ((ℤ × ℤ) × ℤ)) : D n S = ∑ i ∈ S, f n i := by
    dsimp only [D, f]
    rw [(hLog n S).2, Finset.sum_div]
  have hCut (S : ℕ → Finset ((ℤ × ℤ) × ℤ)) (hSub : ∀ᶠ n in atTop, C n ⊆ S n) :
      Tendsto (fun n => ∑ i ∈ S n, f n i) atTop (𝓝 a) :=
    (schwinger_projected_cutoff_shape_universality b m hb hm L T r hL hr hWidth
      hGrowL hGrowT hMargin hRelative hThin hVolume S cells U hU u v uVac vVac
      hCover hSub hMode hVac).congr (fun n => hEq n (S n))
  obtain ⟨hSum, hLimit⟩ := schwinger_nonnegative_exhaustion_full_sum f hNonneg C a hCut
  have hAtBox (n : ℕ) (hs : Summable (f n)) : Tendsto (D n) atTop (𝓝 (∑' i, f n i)) := by
    have h : Tendsto (fun S : Finset ((ℤ × ℤ) × ℤ) => ∑ i ∈ S, f n i) atTop (𝓝 (∑' i, f n i)) :=
      hs.hasSum
    exact h.congr (fun S => (hEq n S).symm)
  have hFull (n : ℕ) (hs : Summable (f n)) :
      schwingerFullBoxImaginaryDensity b m (L n) (T n) n (U n) (u n) (v n) (uVac n) (vVac n) =
        ∑' i, f n i := (hAtBox n hs).limUnder_eq
  refine ⟨hSum.mono ?_, hLimit.congr' (hSum.mono fun n hs => (hFull n hs).symm)⟩
  intro n hs
  rw [hFull n hs]
  exact hAtBox n hs

end Coelestis.QuantumFieldTheory
