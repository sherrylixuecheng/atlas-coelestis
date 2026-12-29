import Coelestis.QuantumFieldTheory.SchwingerSwitchedEdgeBands
import Coelestis.QuantumFieldTheory.SchwingerSwitchedInteriorOccupation
import Coelestis.QuantumFieldTheory.SchwingerSwitchedNoncrossing
import Coelestis.QuantumFieldTheory.SchwingerProductLimit

/-!
# Switched Schwinger longitudinal vacuum persistence (QF-25)

At one fixed transverse mass, the regulated periodic longitudinal box
contains the interior crossings, the two switching bands and finite
portions of both far noncrossing tails. Each momentum label is counted
once, including when an interior crossing meets the closed edge band.
All physical occupations are measured after evolving a normalized
negative-energy preparation. The positive no-pair floor on each finite
mode justifies the log-product identity. Growing the longitudinal box,
pulse duration and switching margin under the stated simultaneous
limits gives the fixed-transverse-channel Schwinger logarithmic rate.
The noncrossing estimates are uniform in both longitudinal tail cutoffs.

The transverse continuum and identification with the imaginary part of
the renormalized effective action involve further limits.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

/-- First positive-tail index and its successive larger momenta. -/
noncomputable def schwingerPositiveTailIndex (L P : ℝ) (i : ℕ) : ℤ :=
  ⌊P / (2 * Real.pi / L)⌋ + 1 + (i : ℤ)

/-- First negative-tail index and its successive smaller momenta. -/
noncomputable def schwingerNegativeTailIndex (b L T P : ℝ) (i : ℕ) : ℤ :=
  ⌈(-P - b * T) / (2 * Real.pi / L)⌉ - 1 - (i : ℤ)

/-- The regulated set of periodic longitudinal momenta. The two tail
cutoffs can be sent to infinity at arbitrary rates. -/
noncomputable def schwingerSwitchedLongitudinalBins
    (b L T r : ℝ) (Npos Nneg : ℕ) : Finset ℤ :=
  ((schwingerInteriorBins b L T r).image (fun j : ℕ => -(j : ℤ)) ∪
    schwingerSwitchEdgeBins b L T (b * r)) ∪
    (Finset.range Npos).image (schwingerPositiveTailIndex L (b * r)) ∪
    (Finset.range Nneg).image (schwingerNegativeTailIndex b L T (b * r))

private theorem schwinger_positive_tail_spacing (L P : ℝ) (hL : 0 < L) (i : ℕ) :
    P + (2 * Real.pi / L) * (i : ℝ) <
      (2 * Real.pi / L) * (schwingerPositiveTailIndex L P i : ℝ) := by
  let Δ := 2 * Real.pi / L
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hFloor := Int.lt_floor_add_one (P / Δ)
  have hh := (div_lt_iff₀ hΔ).mp hFloor
  change P + Δ * (i : ℝ) < Δ * (schwingerPositiveTailIndex L P i : ℝ)
  simp only [schwingerPositiveTailIndex, Int.cast_add, Int.cast_one, Int.cast_natCast]
  change P + Δ * (i : ℝ) < Δ * ((⌊P / Δ⌋ : ℝ) + 1 + (i : ℝ))
  nlinarith only [hh]

private theorem schwinger_negative_tail_spacing (b L T P : ℝ) (hL : 0 < L) (i : ℕ) :
    (2 * Real.pi / L) * (schwingerNegativeTailIndex b L T P i : ℝ) + b * T <
      -(P + (2 * Real.pi / L) * (i : ℝ)) := by
  let Δ := 2 * Real.pi / L
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hCeil := Int.ceil_lt_add_one ((-P - b * T) / Δ)
  have hh := (lt_div_iff₀ hΔ).mp
    (show (⌈(-P - b * T) / Δ⌉ : ℝ) - 1 < (-P - b * T) / Δ by linarith)
  change Δ * (schwingerNegativeTailIndex b L T P i : ℝ) + b * T < -(P + Δ * (i : ℝ))
  simp only [schwingerNegativeTailIndex, Int.cast_sub, Int.cast_one, Int.cast_natCast]
  change Δ * ((⌈(-P - b * T) / Δ⌉ : ℝ) - 1 - (i : ℝ)) + b * T < -(P + Δ * (i : ℝ))
  nlinarith only [hh]

private theorem schwinger_edge_momentum_bound (b L T P : ℝ) (hL : 0 < L)
    (j : ℤ) (hj : j ∈ schwingerSwitchEdgeBins b L T P) :
    |(2 * Real.pi / L) * (j : ℝ)| ≤ P ∨ |(2 * Real.pi / L) * (j : ℝ) + b * T| ≤ P := by
  let Δ := 2 * Real.pi / L
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  change j ∈ Finset.Icc ⌈(-P) / Δ⌉ ⌊P / Δ⌋ ∪
    Finset.Icc ⌈(-P - b * T) / Δ⌉ ⌊(P - b * T) / Δ⌋ at hj
  change |Δ * (j : ℝ)| ≤ P ∨ |Δ * (j : ℝ) + b * T| ≤ P
  rcases Finset.mem_union.mp hj with hs | ht
  · obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hs
    have hh₀ := (div_le_iff₀ hΔ).mp (Int.ceil_le.mp hl)
    have hh₁ := (le_div_iff₀ hΔ).mp (Int.le_floor.mp hu)
    exact Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)
  · obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ht
    have hh₀ := (div_le_iff₀ hΔ).mp (Int.ceil_le.mp hl)
    have hh₁ := (le_div_iff₀ hΔ).mp (Int.le_floor.mp hu)
    exact Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)

/-- For masses in a fixed positive compact interval, the physical
longitudinal log-persistence rate tracks its mass-dependent Schwinger
reference. Both longitudinal tail cutoffs may vary independently. -/
theorem schwinger_switched_longitudinal_mass_family_tendsto (b m Mmax : ℝ) (hb : 0 < b)
    (hm : 0 < m) (hRange : m ≤ Mmax) (M : ℕ → ℝ) (hM : ∀ n, m ≤ M n ∧ M n ≤ Mmax)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hT : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (Npos Nneg : ℕ → ℕ) (u v : ℕ → ℤ → ℝ → ℂ)
    (hMode : ∀ n j, j ∈ schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n) →
      IsSchwingerDiracMode b ((2 * Real.pi / L n) * (j : ℝ)) (M n) (u n j) (v n j))
    (hNorm : ∀ n j, j ∈ schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n) →
      ∀ x, Complex.normSq (u n j x) + Complex.normSq (v n j x) = 1)
    (hPrepare : ∀ n j, j ∈ schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n) →
      schwingerPositiveEnergyWeight ((2 * Real.pi / L n) * (j : ℝ)) (M n) (u n j 0) (v n j 0) = 0) :
    let bins := fun n => schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n)
    let q := fun n (j : ℤ) => schwingerPositiveEnergyWeight
      ((2 * Real.pi / L n) * (j : ℝ) + b * T n) (M n) (u n j (T n)) (v n j (T n))
    (∀ n j, j ∈ bins n → q n j < 1) ∧
      Tendsto (fun n =>
        -Real.log (spinorVacuumProduct (bins n) (fun _ => 1) (q n)) / (L n * T n) -
          (b / (2 * Real.pi)) * (-Real.log (1 - Real.exp (-Real.pi * (M n) ^ 2 / b))))
        atTop (𝓝 0) := by
  dsimp only
  classical
  let Δ (n : ℕ) := 2 * Real.pi / L n
  let P (n : ℕ) := b * r n
  let volume (n : ℕ) := L n * T n
  let i (j : ℕ) : ℤ := -(j : ℤ)
  let I (n : ℕ) := schwingerInteriorBins b (L n) (T n) (r n)
  let C (n : ℕ) := (I n).image i
  let E (n : ℕ) := schwingerSwitchEdgeBins b (L n) (T n) (P n)
  let Fpos (n : ℕ) := schwingerPositiveTailIndex (L n) (P n)
  let Fneg (n : ℕ) := schwingerNegativeTailIndex b (L n) (T n) (P n)
  let A (n : ℕ) := (Finset.range (Npos n)).image (Fpos n)
  let B (n : ℕ) := (Finset.range (Nneg n)).image (Fneg n)
  let J (n : ℕ) := ((C n ∪ E n) ∪ A n) ∪ B n
  let reference (n : ℕ) := (b / (2 * Real.pi)) * (-Real.log (1 - Real.exp (-Real.pi * (M n) ^ 2 / b)))
  let q (n : ℕ) (j : ℤ) := schwingerPositiveEnergyWeight (Δ n * (j : ℝ) + b * T n) (M n)
    (u n j (T n)) (v n j (T n))
  let loss (n : ℕ) (j : ℤ) := -Real.log (1 - q n j)
  let rate (n : ℕ) (S : Finset ℤ) := (∑ j ∈ S, loss n j) / volume n
  have hMass (n : ℕ) : 0 < M n := hm.trans_le (hM n).1
  have hMax : 0 < Mmax := hm.trans_le hRange
  have hTime (n : ℕ) : 0 < T n := by linarith [hr n, hT n]
  have hVol (n : ℕ) : 0 < volume n := mul_pos (hL n) (hTime n)
  have hP (n : ℕ) : 0 < P n := mul_pos hb (hr n)
  have hΔ (n : ℕ) : 0 < Δ n := div_pos (mul_pos two_pos Real.pi_pos) (hL n)
  have hSubC (n : ℕ) : C n ⊆ J n := fun _ hj =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hj))
  have hSubE (n : ℕ) : E n ⊆ J n := fun _ hj =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hj))
  have hSubA (n : ℕ) : A n ⊆ J n := fun _ hj =>
    Finset.mem_union_left _ (Finset.mem_union_right _ hj)
  have hSubB (n : ℕ) : B n ⊆ J n := fun _ hj => Finset.mem_union_right _ hj
  have hPreparedLoss (n : ℕ) (j : ℤ) (hj : j ∈ J n) :
      q n j < 1 ∧ 0 ≤ loss n j := by
    let k := Δ n * (j : ℝ)
    have hEdge : -|k| ≤ k + b * 0 ∨ k + b * T n ≤ |k| :=
      Or.inl (by simpa only [mul_zero, add_zero] using neg_abs_le k)
    have hh := schwinger_switch_edge_log_loss_bound b k (M n) 0 (T n) |k|
      hb (hMass n) (hTime n).le (abs_nonneg _) hEdge (u n j) (v n j)
      (hMode n j hj) (hNorm n j hj) (by simpa using hPrepare n j hj)
    have hq : q n j < 1 := sub_pos.mp (hh.1.trans_le hh.2.1)
    exact ⟨hq, hh.2.2.1⟩
  refine ⟨fun n j hj => (hPreparedLoss n j hj).1, ?_⟩
  have hK (n j : ℕ) : Δ n * (i j : ℝ) = -(b * schwingerCrossingTime b (L n) j) := by
    dsimp [Δ, i, schwingerCrossingTime]
    push_cast
    field_simp [hb.ne', (hL n).ne', Real.pi_ne_zero]
    <;> ring
  have hCoreBounds (n : ℕ) (j : ℤ) (hj : j ∈ C n) :
      Δ n * (j : ℝ) ≤ -P n ∧ P n ≤ Δ n * (j : ℝ) + b * T n := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hLeft, hRight⟩ := (schwinger_interior_bins_mem b (L n) (T n) (r n)
      hb (hL n) (hr n).le (hT n) m).mp hm
    rw [hK]
    exact ⟨neg_le_neg (mul_le_mul_of_nonneg_left hLeft.le hb.le), by
      have hh := mul_le_mul_of_nonneg_left (show r n ≤ T n - schwingerCrossingTime b (L n) m
        by linarith) hb.le
      dsimp [P]
      linarith⟩
  have hPlus (n : ℕ) (j : ℤ) (hj : j ∈ A n) : P n < Δ n * (j : ℝ) := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
    exact (le_add_of_nonneg_right (mul_nonneg (hΔ n).le (Nat.cast_nonneg _))).trans_lt
      (schwinger_positive_tail_spacing (L n) (P n) (hL n) m)
  have hNeg (n : ℕ) (j : ℤ) (hj : j ∈ B n) : Δ n * (j : ℝ) + b * T n < -P n := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
    exact (schwinger_negative_tail_spacing b (L n) (T n) (P n) (hL n) m).trans_le
      (neg_le_neg (le_add_of_nonneg_right (mul_nonneg (hΔ n).le (Nat.cast_nonneg _))))
  have hSepPlus (n : ℕ) : Disjoint (C n ∪ E n) (A n) := by
    refine Finset.disjoint_left.2 fun j hj ha => ?_
    have hA := hPlus n j ha
    rcases Finset.mem_union.mp hj with hc | he
    · linarith [(hCoreBounds n j hc).1, hP n]
    · rcases schwinger_edge_momentum_bound b (L n) (T n) (P n) (hL n) j he with hs | ht
      · linarith [(abs_le.mp hs).2]
      · linarith [(abs_le.mp ht).2, mul_pos hb (hTime n)]
  have hSepNeg (n : ℕ) : Disjoint ((C n ∪ E n) ∪ A n) (B n) := by
    refine Finset.disjoint_left.2 fun j hj hz => ?_
    have hB := hNeg n j hz
    rcases Finset.mem_union.mp hj with hc | ha
    · rcases Finset.mem_union.mp hc with hcore | he
      · linarith [(hCoreBounds n j hcore).2, hP n]
      · rcases schwinger_edge_momentum_bound b (L n) (T n) (P n) (hL n) j he with hs | ht
        · linarith [(abs_le.mp hs).1, mul_pos hb (hTime n)]
        · linarith [(abs_le.mp ht).1]
    · linarith [hPlus n j ha, hP n, mul_pos hb (hTime n)]
  have hCoreLim : Tendsto (fun n => rate n (C n) - reference n) atTop (𝓝 0) := by
    have hCoreMem (n j : ℕ) (hj : j ∈ I n) : i j ∈ J n :=
      hSubC n (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    have hh := (schwinger_switched_interior_mass_family_box_tendsto b m Mmax hb hm hRange M hM L T r
      hL hr hT hMargin hRelative hVolume (fun n j => u n (i j)) (fun n j => v n (i j))
      (fun n j hj => by
        rw [← hK n j]
        exact hMode n (i j) (hCoreMem n j hj))
      (fun n j hj => hNorm n (i j) (hCoreMem n j hj))
      (fun n j hj => by
        rw [← hK n j]
        exact hPrepare n (i j) (hCoreMem n j hj))).2
    refine hh.congr fun n => ?_
    congr 1
    unfold rate C
    rw [Finset.sum_image (f := loss n) (fun x _ y _ hxy => by
      exact_mod_cast neg_injective hxy)]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    simp only [loss, q, hK, volume]
  have hEdgeLim : Tendsto (fun n => rate n (E n)) atTop (𝓝 0) := by
    have hPT : Tendsto (fun n => P n / T n) atTop (𝓝 0) := by
      simpa only [P, mul_div_assoc, mul_zero] using hRelative.const_mul b
    have hPV : Tendsto (fun n => P n / volume n) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hPT
      filter_upwards [hGrowL.eventually_ge_atTop 1] with n hn
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hP n).le (hVol n).le)]
      exact div_le_div_of_nonneg_left (hP n).le (hTime n)
        (le_mul_of_one_le_left (hTime n).le hn)
    have hInv : Tendsto (fun n => (volume n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hVolume
    have hBound : Tendsto (fun n => 2 * (P n * L n / Real.pi + 1) *
        (3 + 2 * P n / m) / volume n) atTop (𝓝 0) := by
      have hSum := (((hPT.const_mul (6 / Real.pi)).add
        (hThin.const_mul (4 / (Real.pi * m)))).add (hInv.const_mul (6 : ℝ))).add
        (hPV.const_mul (4 / m))
      simp only [mul_zero, add_zero] at hSum
      apply hSum.congr (fun n => ?_)
      dsimp only [P, volume]
      field_simp [(hL n).ne', (hTime n).ne', hm.ne', Real.pi_ne_zero] <;> ring
    refine squeeze_zero_norm (fun n => ?_) hBound
    obtain ⟨hNonneg, hUpper⟩ := schwinger_switch_edge_box_log_loss_bound
      b (M n) (L n) (T n) (P n) hb (hMass n) (hL n) (hTime n) (hP n).le (u n) (v n)
      (fun j hj => hMode n j (hSubE n hj))
      (fun j hj => hNorm n j (hSubE n hj))
      (fun j hj => hPrepare n j (hSubE n hj))
    have hRate : 0 ≤ rate n (E n) := hNonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hRate]
    have hFrac : 2 * P n / M n ≤ 2 * P n / m :=
      div_le_div_of_nonneg_left (mul_nonneg two_pos.le (hP n).le) hm (hM n).1
    have hFactor : 0 ≤ 2 * (P n * L n / Real.pi + 1) := by
      have hLn := hL n
      have hPn := hP n
      positivity
    exact hUpper.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hFrac]) hFactor) (hVol n).le)
  have hEdgeTrimLim : Tendsto (fun n => rate n (E n \ C n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hEdgeLim
    have hEdgeNonneg (j : ℤ) (hj : j ∈ E n) : 0 ≤ loss n j :=
      (hPreparedLoss n j (hSubE n hj)).2
    have hsub : E n \ C n ⊆ E n := Finset.sdiff_subset
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ rate n (E n \ C n) from
      div_nonneg (Finset.sum_nonneg fun j hj => hEdgeNonneg j (hsub hj)) (hVol n).le)]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hEdgeNonneg j hj)) (hVol n).le
  have hFarLim (N : ℕ → ℕ) (F : ℕ → ℕ → ℤ)
      (hInject : ∀ n, Function.Injective (F n))
      (hSub : ∀ n, (Finset.range (N n)).image (F n) ⊆ J n)
      (hSide : ∀ n, (∀ j < N n, P n + Δ n * (j : ℝ) ≤ Δ n * (F n j : ℝ)) ∨
        (∀ j < N n, Δ n * (F n j : ℝ) + b * T n ≤ -(P n + Δ n * (j : ℝ)))) :
      Tendsto (fun n => rate n ((Finset.range (N n)).image (F n))) atTop (𝓝 0) := by
    let d := 2 * Mmax
    have hd : 0 < d := by dsimp [d]; positivity
    have hInvV : Tendsto (fun n => (volume n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hVolume
    have hInvT : Tendsto (fun n => (T n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hGrowT
    have hUpper : Tendsto (fun n => 2 * Mmax ^ 2 * (1 / (d ^ 2 * volume n) +
        1 / (2 * Real.pi * d * T n))) atTop (𝓝 0) := by
      have hh := ((hInvV.const_mul (d ^ 2)⁻¹).add
        (hInvT.const_mul (2 * Real.pi * d)⁻¹)).const_mul (2 * Mmax ^ 2)
      simp only [mul_zero, add_zero] at hh
      refine hh.congr (fun n => ?_)
      simp only [one_div, mul_inv_rev]
      ring
    refine squeeze_zero_norm' ?_ hUpper
    filter_upwards [(hMargin.const_mul_atTop hb).eventually_ge_atTop d] with n hn
    have hAdd (j : ℕ) : d + Δ n * (j : ℝ) ≤ P n + Δ n * (j : ℝ) := by
      change d ≤ P n at hn
      linarith only [hn]
    have hSide' : (∀ j < N n, d + Δ n * (j : ℝ) ≤ Δ n * (F n j : ℝ)) ∨
        (∀ j < N n, Δ n * (F n j : ℝ) + b * T n ≤ -(d + Δ n * (j : ℝ))) :=
      (hSide n).imp (fun h j hj => (hAdd j).trans (h j hj))
        (fun h j hj => (h j hj).trans (neg_le_neg (hAdd j)))
    have hMem (j : ℕ) (hj : j < N n) : F n j ∈ J n :=
      hSub n (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
    have hh := schwinger_noncrossing_box_log_loss_bound b (M n) (L n) (T n) d (N n)
      hb (hMass n) (hL n) (hTime n) (mul_le_mul_of_nonneg_left (hM n).2 two_pos.le) (fun j => Δ n * (F n j : ℝ))
      (fun j => u n (F n j)) (fun j => v n (F n j)) hSide'
      (fun j hj => hMode n (F n j) (hMem j hj))
      (fun j hj => hNorm n (F n j) (hMem j hj))
      (fun j hj => hPrepare n (F n j) (hMem j hj))
    unfold rate
    rw [Finset.sum_image (f := loss n) (fun x _ y _ hxy => hInject n hxy), Real.norm_eq_abs]
    rw [abs_of_nonneg hh.1]
    exact hh.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (hMass n).le hMax.le).mpr (hM n).2) two_pos.le)
      (by
        have hVn := hVol n
        have hTn := hTime n
        positivity))
  have hALim : Tendsto (fun n => rate n (A n)) atTop (𝓝 0) :=
    hFarLim Npos Fpos (fun n x y hxy => by
      dsimp [Fpos, schwingerPositiveTailIndex] at hxy
      omega) hSubA
      (fun n => Or.inl fun j _ => (schwinger_positive_tail_spacing (L n) (P n) (hL n) j).le)
  have hBLim : Tendsto (fun n => rate n (B n)) atTop (𝓝 0) :=
    hFarLim Nneg Fneg (fun n x y hxy => by
      dsimp [Fneg, schwingerNegativeTailIndex] at hxy
      omega) hSubB
      (fun n => Or.inr fun j _ => (schwinger_negative_tail_spacing b (L n) (T n) (P n) (hL n) j).le)
  have hTotal := ((hCoreLim.add hEdgeTrimLim).add hALim).add hBLim
  simp only [add_zero] at hTotal
  refine hTotal.congr fun n => ?_
  have hSplit : C n ∪ E n = C n ∪ (E n \ C n) := by
    ext j
    by_cases hj : j ∈ C n <;> simp [hj]
  have hCD : Disjoint (C n) (E n \ C n) :=
    Finset.disjoint_left.2 fun _ hj hsd => (Finset.mem_sdiff.mp hsd).2 hj
  have hSum : rate n (J n) = rate n (C n) + rate n (E n \ C n) +
      rate n (A n) + rate n (B n) := by
    rw [show J n = ((C n ∪ E n) ∪ A n) ∪ B n from rfl]
    simp only [rate, Finset.sum_union (hSepNeg n), Finset.sum_union (hSepPlus n)]
    rw [hSplit, Finset.sum_union hCD]
    simp only [add_div]
  have hProduct := spinorVacuumProduct_rate (J n) (fun _ => 1) (q n) (volume n)
    (fun j hj => (hPreparedLoss n j hj).1)
  change _ = -Real.log (spinorVacuumProduct (J n) (fun _ => 1) (q n)) / volume n - reference n
  have hRates : rate n (C n) - reference n + rate n (E n \ C n) + rate n (A n) + rate n (B n) =
      rate n (J n) - reference n := by rw [hSum]; ring
  rw [hRates, hProduct]
  congr 1
  unfold rate
  rw [Finset.sum_div]
  simp only [loss, Nat.cast_one]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The switched product made from physical positive-energy occupation
at the end of the pulse has the fixed-transverse-channel Schwinger rate. -/
theorem schwinger_switched_longitudinal_product_tendsto (b M : ℝ) (hb : 0 < b) (hM : 0 < M)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hT : ∀ n, 2 * r n ≤ T n) (hFar : ∀ n, 2 * M ≤ b * r n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (Npos Nneg : ℕ → ℕ) (u v : ℕ → ℤ → ℝ → ℂ)
    (hMode : ∀ n j, j ∈ schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n) →
      IsSchwingerDiracMode b ((2 * Real.pi / L n) * (j : ℝ)) M (u n j) (v n j))
    (hNorm : ∀ n j, j ∈ schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n) →
      ∀ x, Complex.normSq (u n j x) + Complex.normSq (v n j x) = 1)
    (hPrepare : ∀ n j, j ∈ schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n) →
      schwingerPositiveEnergyWeight ((2 * Real.pi / L n) * (j : ℝ)) M (u n j 0) (v n j 0) = 0) :
    let bins := fun n => schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n)
    let q := fun n (j : ℤ) => schwingerPositiveEnergyWeight
      ((2 * Real.pi / L n) * (j : ℝ) + b * T n) M (u n j (T n)) (v n j (T n))
    (∀ n j, j ∈ bins n → q n j < 1) ∧
      Tendsto (fun n => -Real.log (spinorVacuumProduct (bins n) (fun _ => 1) (q n)) / (L n * T n))
        atTop (𝓝 ((b / (2 * Real.pi)) * (-Real.log (1 - Real.exp (-Real.pi * M ^ 2 / b))))) := by
  obtain ⟨hSafe, hError⟩ := schwinger_switched_longitudinal_mass_family_tendsto b M M hb hM le_rfl
    (fun _ => M) (fun _ => ⟨le_rfl, le_rfl⟩) L T r hL hr hT hGrowL hGrowT hMargin hRelative
    hThin hVolume Npos Nneg u v hMode hNorm hPrepare
  refine ⟨hSafe, ?_⟩
  have h := hError.add (tendsto_const_nhds (x := (b / (2 * Real.pi)) *
    (-Real.log (1 - Real.exp (-Real.pi * M ^ 2 / b)))))
  simp only [zero_add] at h
  refine h.congr fun n => ?_
  dsimp only
  ring

end Coelestis.QuantumFieldTheory
