import Coelestis.SoftMatter.TubeRouseReptation

/-!
# PS-11 · Complete erasure of an original sliding tube segment

The signed contour walk erases sections of its original interval as it
moves past them. Once vacated a section is regarded as lost. The original
interval of length `N` is gone when the span of the signed walk reaches
`N`. The same nonnegative waits run on this walk and the two bounding
symmetric absorbing walks. Bounding the erasure time by those exit
times gives the cubic order under Rouse drag.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Coelestis.SoftMatter

/-- Unabsorbed signed displacement after the first `k` tosses. -/
def tubeSignedContour : ℕ → (ℕ → Bool) → ℤ
  | 0, _ => 0
  | k + 1, path =>
      (if path 0 then 1 else -1) + tubeSignedContour k (fun j => path (j + 1))

/-- The accumulated waits before the running span reaches the length of
the original tube. A wait at index `k` precedes toss `k`. -/
noncomputable def tubeRangeErasureWait (N : ℕ) (state : TubeResetState) : ℝ≥0∞ := by
  classical
  exact ⨆ n : ℕ, ∑ k ∈ (Finset.range n).filter (fun k =>
    ∀ i ≤ k, ∀ j ≤ k, tubeSignedContour i state.1 - tubeSignedContour j state.1 < (N : ℤ)),
    state.2 k

private theorem tubeCoinCappedExit_gt_iff (m n i k : ℕ) (path : ℕ → Bool) :
    k < tubeCoinCappedExit m i (fun j : Fin n => path j.val) ↔
      k < n ∧ ∀ j ≤ k,
        0 < (i : ℤ) + tubeSignedContour j path ∧
          (i : ℤ) + tubeSignedContour j path < (m : ℤ) := by
  induction n generalizing i k path with
  | zero => simp [tubeCoinCappedExit]
  | succ n ih =>
    by_cases hStart : 0 < i ∧ i < m
    · have hIntStart : 0 < (i : ℤ) ∧ (i : ℤ) < m := by exact_mod_cast hStart
      cases k with
      | zero =>
        simp [tubeCoinCappedExit, hStart, hIntStart, tubeSignedContour]
      | succ k =>
        let i' : ℕ := if path 0 then i + 1 else i - 1
        let tail : ℕ → Bool := fun j => path (j + 1)
        have hShift : (i' : ℤ) = (i : ℤ) + (if path 0 then 1 else -1) := by
          cases h : path 0 with
          | false => simp [i', h]; omega
          | true => simp [i', h]
        have hCap : tubeCoinCappedExit m i (fun j : Fin (n + 1) => path j.val) =
            1 + tubeCoinCappedExit m i' (fun j : Fin n => tail j.val) := by
          simp only [tubeCoinCappedExit, ite_eq_left hStart]
          rfl
        rw [hCap, Nat.add_comm 1, Nat.succ_lt_succ_iff, ih i' k tail, Nat.succ_lt_succ_iff]
        refine and_congr_right fun _ => ⟨?_, ?_⟩
        · intro h j hj
          cases j with
          | zero => simpa [tubeSignedContour] using hIntStart
          | succ j =>
            simpa only [tubeSignedContour, ← add_assoc, ← hShift, tail] using h j (by omega)
        · intro h j hj
          simpa only [tubeSignedContour, ← add_assoc, ← hShift, tail] using h (j + 1) (by omega)
    · simp only [tubeCoinCappedExit, ite_eq_right hStart, Nat.not_lt_zero, false_iff]
      exact fun h => hStart (by exact_mod_cast (by simpa [tubeSignedContour] using h.2 0 (Nat.zero_le k) :
        0 < (i : ℤ) ∧ (i : ℤ) < m))

private theorem tubeCoinCappedExit_le_length (m n i : ℕ) (path : ℕ → Bool) :
    tubeCoinCappedExit m i (fun j : Fin n => path j.val) ≤ n := by
  by_contra! h
  exact (Nat.lt_irrefl n) ((tubeCoinCappedExit_gt_iff m n i n path).1 h).1

/-- A span of `N` cannot be reached while the path remains strictly within
radius `⌈N/2⌉`. First contact with radius `N` has already erased the tube. -/
theorem tube_range_erasure_between_exits (N : ℕ) (state : TubeResetState) :
    tubeCoinPhysicalExit (2 * ((N + 1) / 2)) ((N + 1) / 2) state ≤
      tubeRangeErasureWait N state ∧
    tubeRangeErasureWait N state ≤ tubeCoinPhysicalExit (2 * N) N state := by
  classical
  let r := (N + 1) / 2
  have hRadius : (2 : ℤ) * (r : ℤ) ≤ (N : ℤ) + 1 := by
    have hr : 2 * r ≤ N + 1 := by dsimp [r]; omega
    exact_mod_cast hr
  let admissible (k : ℕ) : Prop :=
    ∀ i ≤ k, ∀ j ≤ k, tubeSignedContour i state.1 - tubeSignedContour j state.1 < (N : ℤ)
  let cap (r n : ℕ) := tubeCoinCappedExit (2 * r) r (fun j : Fin n => state.1 j.val)
  have hSmall (n : ℕ) :
      Finset.range (cap r n) ⊆ (Finset.range n).filter admissible := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hInterior := (tubeCoinCappedExit_gt_iff (2 * r) n r k state.1).1 hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hInterior.1, ?_⟩
    intro i hi j hj
    have hiBounds := hInterior.2 i hi
    have hjBounds := hInterior.2 j hj
    push_cast at hiBounds hjBounds
    omega
  have hLarge (n : ℕ) :
      (Finset.range n).filter admissible ⊆ Finset.range (cap N n) := by
    intro k hk
    obtain ⟨hkSize, hkRange⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_range] at hkSize ⊢
    refine (tubeCoinCappedExit_gt_iff (2 * N) n N k state.1).2 ⟨hkSize, ?_⟩
    intro j hj
    have hUpper := hkRange j hj 0 (Nat.zero_le k)
    have hLower := hkRange 0 (Nat.zero_le k) j hj
    simp only [tubeSignedContour, sub_zero, zero_sub] at hUpper hLower
    push_cast
    omega
  refine ⟨?_, ?_⟩
  · exact iSup_mono fun n => Finset.sum_le_sum_of_subset (hSmall n)
  · exact iSup_mono fun n => Finset.sum_le_sum_of_subset (hLarge n)

/-- Rouse hopping yields two-sided cubic bounds on the mean time for
complete erasure of the original tube in the sliding lattice model. -/
theorem tube_rouse_mean_range_erasure (N : ℕ) (hN : 0 < N)
    (a ζ θ : ℝ) (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ)
    (forward backward : ℝ → ℝ) (hBack : DifferentiableAt ℝ backward 0)
    (hBalance : forward =ᶠ[𝓝 (0 : ℝ)] fun f => Real.exp (a * f / θ) * backward f)
    (hDrag : HasDerivAt
      (fun f => ∑ _ : Fin N, ζ * (a * (forward f - backward f))) 1 0)
    (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hHoldLaw : ν = tubeExponentialHopLaw (forward 0 + backward 0)) :
    let μ := tubeCoinClockMeasure ν
    ENNReal.ofReal ((a ^ 2 * ζ / (8 * θ)) * (N : ℝ) ^ 3) ≤
        (∫⁻ state, tubeRangeErasureWait N state ∂μ) ∧
      (∫⁻ state, tubeRangeErasureWait N state ∂μ) ≤
        ENNReal.ofReal ((a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3) := by
  obtain ⟨hForward, hBackward⟩ :=
    tube_rouse_unbiased_rate hN a ζ θ ha hζ hθ forward backward hBack hBalance hDrag
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hRate : 0 < forward 0 + backward 0 := by
    rw [hBackward, hForward]
    positivity
  have hMean := tube_exponential_hop_mean (forward 0 + backward 0) hRate
  rw [← hHoldLaw] at hMean
  have hMean' : (∫⁻ t, t ∂ν) = ENNReal.ofReal (a ^ 2 * ζ * (N : ℝ) / (2 * θ)) := by
    rw [hMean, hBackward, hForward]
    congr 1
    field_simp [ha.ne', hζ.ne', hθ.ne', hNreal.ne']; ring
  have hExit (r : ℕ) (hr : 0 < r) :
      (∫⁻ state, tubeCoinPhysicalExit (2 * r) r state ∂tubeCoinClockMeasure ν) =
        ENNReal.ofReal ((r : ℝ) ^ 2 * (a ^ 2 * ζ * (N : ℝ) / (2 * θ))) := by
    have hRadius : (r : ℝ) * (((2 * r : ℕ) : ℝ) - r) = (r : ℝ) ^ 2 := by
      push_cast
      ring
    rw [tube_coin_physical_exit_lintegral ν _ _ (by omega) (by omega), hMean',
      hRadius, ← ENNReal.ofReal_mul (sq_nonneg (r : ℝ))]
  let r := (N + 1) / 2
  have hr : 0 < r := by dsimp [r]; omega
  have hPair := fun state => tube_range_erasure_between_exits N state
  have hLower := lintegral_mono (μ := tubeCoinClockMeasure ν) (fun state => (hPair state).1)
  have hUpper := lintegral_mono (μ := tubeCoinClockMeasure ν) (fun state => (hPair state).2)
  change (∫⁻ state, tubeCoinPhysicalExit (2 * r) r state ∂tubeCoinClockMeasure ν) ≤ _ at hLower
  rw [hExit r hr] at hLower
  rw [hExit N hN] at hUpper
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) hLower, le_trans hUpper (ENNReal.ofReal_le_ofReal ?_)⟩
  · have hR : (N : ℝ) ≤ 2 * r := by
      exact_mod_cast (show N ≤ 2 * r by dsimp [r]; omega)
    have hR2 : (N : ℝ) ^ 2 ≤ 4 * (r : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ 2 * (r : ℝ) + N by positivity)]
    have h := mul_le_mul_of_nonneg_right hR2
      (show 0 ≤ a ^ 2 * ζ * (N : ℝ) / (2 * θ) by positivity)
    have heq : (a ^ 2 * ζ / (8 * θ)) * (N : ℝ) ^ 3 =
        (N : ℝ) ^ 2 * (a ^ 2 * ζ * (N : ℝ) / (2 * θ)) / 4 := by
      field_simp <;> ring
    rw [heq, div_le_iff₀ (by norm_num : 0 < (4 : ℝ))]
    linear_combination h
  · exact le_of_eq (by ring)

end Coelestis.SoftMatter
