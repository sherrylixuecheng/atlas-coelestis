import Coelestis.CriticalPhenomena.PlanarXYFreeLimit
import Coelestis.CriticalPhenomena.PlanarXYDiamond
import Coelestis.CriticalPhenomena.SimonLiebDecay

/-!
# Free-box diamond contraction for planar XY (CP-22)

A subunit sum of free-box correlations over the diamond boundary gives
exponential decay if the free infinite-volume correlation satisfies the
translated Lieb–Rivasseau cut inequality with these weights. The cutoff
uses the Manhattan distance and the final bound uses the square radius.

The cut inequality is an explicit hypothesis. A proof of it for these
weights, finiteness of the endpoint, spatial comparison inequalities and
low-temperature power-law decay are separate steps.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- A strict finite-volume diamond test and a translated cut inequality
give uniform exponential decay, with a finite prefactor. -/
theorem planarXY_exponential_of_diamond_cut
    {β : ℝ} (hβ : 0 ≤ β) {n m : ℕ} (hn : 0 < n) (hm : 2 * n ≤ m)
    (hSubunit : planarXYDiamondSum m n β < 1)
    (hCut : ∀ x y : ℤ × ℤ,
      2 * n < (x.1 - y.1).natAbs + (x.2 - y.2).natAbs →
      FreeXY.freeCorrelation β x y ≤ ∑ z ∈ planarXYDiamond n,
        planarXYCorrelation m β (0, 0) z * FreeXY.freeCorrelation β (x + z) y) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ x y : ℤ × ℤ,
      FreeXY.freeCorrelation β x y ≤ A * Real.exp (-c * planarXYRadius x y) := by
  let d (x y : ℤ × ℤ) := (x.1 - y.1).natAbs + (x.2 - y.2).natAbs
  let R := 2 * n + 1
  let q := max (1 / 2 : ℝ) (planarXYDiamondSum m n β)
  let shift (x : ℤ × ℤ) : (ℤ × ℤ) ↪ (ℤ × ℤ) :=
    ⟨fun z => x + z, fun _ _ h => add_left_cancel h⟩
  let boundary x := (planarXYDiamond n).map (shift x)
  let weight (x z : ℤ × ℤ) := planarXYCorrelation m β (0, 0) (z - x)
  have hWeightShift (x z : ℤ × ℤ) : weight x (x + z) = planarXYCorrelation m β (0, 0) z := by
    dsimp only [weight]
    rw [add_comm x z, add_sub_cancel_right]
  have hR : 0 < R := by dsimp [R]; omega
  have hq : 0 < q := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
  have hqOne : q < 1 := max_lt (by norm_num) hSubunit
  have hTriangle (x z y : ℤ × ℤ) : d x y ≤ d x z + d z y := by
    have h₁ : (x.1 - y.1).natAbs ≤ (x.1 - z.1).natAbs + (z.1 - y.1).natAbs := by
      rw [← sub_add_sub_cancel x.1 z.1 y.1]
      exact Int.natAbs_add_le _ _
    have h₂ : (x.2 - y.2).natAbs ≤ (x.2 - z.2).natAbs + (z.2 - y.2).natAbs := by
      rw [← sub_add_sub_cancel x.2 z.2 y.2]
      exact Int.natAbs_add_le _ _
    dsimp only [d]
    omega
  have hNonneg (z : ℤ × ℤ) (hz : z ∈ planarXYDiamond n) :
      0 ≤ planarXYCorrelation m β (0, 0) z := by
    have hzBox := planarXYDiamond_subset_box hn hm hz
    have h0Box : (0, 0) ∈ planarXYBox m := by simp [planarXYBox]
    have hne : (0, 0) ≠ z := by
      intro he
      subst z
      have := (planarXYDiamond_mem hn (0, 0)).mp hz
      simp at this
      omega
    rw [← planarXY_zero_off_diagonal m (0, 0) z h0Box hzBox hne]
    exact FreeXY.planarXY_box_beta_mono le_rfl le_rfl hβ h0Box hzBox
  have hRange (x z : ℤ × ℤ) (hz : z ∈ boundary x) : d x z ≤ R := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
    change d x (x + u) ≤ R
    have hMem := (planarXYDiamond_mem hn u).mp hu
    have hHop : d x (x + u) = u.1.natAbs + u.2.natAbs := by simp [d]
    rw [hHop, hMem]
    exact Nat.le_succ _
  have hWeight (x z : ℤ × ℤ) (hz : z ∈ boundary x) : 0 ≤ weight x z := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
    change 0 ≤ weight x (x + u)
    rw [hWeightShift]
    exact hNonneg u hu
  have hMass (x : ℤ × ℤ) : (∑ z ∈ boundary x, weight x z) ≤ q := by
    change (∑ z ∈ (planarXYDiamond n).map (shift x), weight x z) ≤ q
    rw [Finset.sum_map]
    change (∑ z ∈ planarXYDiamond n, weight x (x + z)) ≤ q
    simp_rw [hWeightShift]
    change planarXYDiamondSum m n β ≤ q
    exact le_max_right (1 / 2 : ℝ) (planarXYDiamondSum m n β)
  have hTranslated (x y : ℤ × ℤ) (hxy : R ≤ d x y) :
      FreeXY.freeCorrelation β x y ≤
        ∑ z ∈ boundary x, weight x z * FreeXY.freeCorrelation β z y := by
    change _ ≤ ∑ z ∈ (planarXYDiamond n).map (shift x), _
    rw [Finset.sum_map]
    change _ ≤ ∑ z ∈ planarXYDiamond n, weight x (x + z) * FreeXY.freeCorrelation β (x + z) y
    simp_rw [hWeightShift]
    exact hCut x y hxy
  have hUpper (x y : ℤ × ℤ) : FreeXY.freeCorrelation β x y ≤ 1 :=
    (FreeXY.freeCorrelation_bounds hβ le_rfl x y).2.2
  have hBound := simonLieb_le_exp d (FreeXY.freeCorrelation β) boundary weight R q
    hR hq hqOne hTriangle hRange hWeight hMass hUpper hTranslated
  have hRealR : 0 < (R : ℝ) := by exact_mod_cast hR
  have hLog : Real.log q < 0 := Real.log_neg hq hqOne
  refine ⟨Real.exp (-Real.log q), -Real.log q / R, Real.exp_pos _, div_pos (neg_pos.mpr hLog) hRealR, ?_⟩
  intro x y
  have hd : (planarXYRadius x y : ℝ) ≤ d x y := by
    exact_mod_cast (show planarXYRadius x y ≤ d x y from by
      dsimp only [d, planarXYRadius]
      omega)
  refine (hBound x y).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hdiv : (planarXYRadius x y : ℝ) / R ≤ (d x y : ℝ) / R :=
    div_le_div_of_nonneg_right hd hRealR.le
  have hMul := mul_le_mul_of_nonpos_right hdiv hLog.le
  calc
    _ ≤ ((planarXYRadius x y : ℝ) / R - 1) * Real.log q := by linarith
    _ = _ := by ring

end Coelestis.CriticalPhenomena
