import Coelestis.ChemicalEngineering.FenskeKremserStages
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Murphree stages and the binary minimum reflux ratio (CE-03)

Theory. Staged separations. (i) Countercurrent stages with a linear equilibrium `y* = m x` and a
constant Murphree vapour efficiency `E`. (ii) The rectifying section of a binary column with
constant relative volatility `α`, total condenser and saturated-liquid feed.

Setting for (i). Stage `j + 1` receives liquid `x j` and vapour `y (j + 2)` and delivers liquid
`x (j + 1)` and vapour `y (j + 1)`; flows `L`, `V` are constant. The driving force
`d j = y (j + 1) - m x j` satisfies `d j = (1 + E (λ - 1)) d (j + 1)` with `λ = m V / L`.

Setting for (ii). `x 0 = xD` and the equilibrium vapour of liquid `x (n + 1)` lies on the
operating line at `x n`: `y*(x (n + 1)) = (R x n + xD) / (R + 1)`. Feed composition `xF < xD < 1`.

Main results.
* `murphree_driving_force`: geometric law over `N` stages.
* `murphree_stage_ratio`: an ideal cascade of `n` stages has the same ratio of terminal driving
  forces as `N` real ones exactly when `n log λ = N log (1 + E (λ - 1))`.
* `rectifying_stages_finite_iff`: the stepped liquid composition falls below `xF` after finitely
  many stages exactly when `xD - y*(xF) < R (y*(xF) - xF)`, that is `R > R_min`.

Proof sketch. (i) eliminate `x (j + 1)`, induct, take logarithms. (ii) If the inequality holds,
the gap between equilibrium curve and operating line is bounded below on `[xF, xD]` (a concave
quadratic is bounded by its end values), so `y*(x n)` drops by a fixed amount per stage. If it
fails, `xF` lies on or below the line and `xF ≤ x n` propagates by monotonicity.

Not covered: stripping section, other feed conditions, tangent pinches of nonideal equilibrium
curves, multicomponent mixtures (Underwood), efficiency varying from stage to stage.

Catalogue id: CE-03. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open Set

/-- **Murphree cascade.** Terminal driving forces of `N` stages differ by the `N`-th power of
`1 + E (m V / L - 1)`. -/
theorem murphree_driving_force (L V m E : ℝ) (hL : L ≠ 0) (x y : ℕ → ℝ)
    (hBalance : ∀ j, L * (x (j + 1) - x j) = V * (y (j + 2) - y (j + 1)))
    (hEfficiency : ∀ j, y (j + 2) - y (j + 1) = E * (y (j + 2) - m * x (j + 1))) (N : ℕ) :
    y 1 - m * x 0 = (1 + E * (m * V / L - 1)) ^ N * (y (N + 1) - m * x N) := by
  let k := 1 + E * (m * V / L - 1)
  let d (j : ℕ) := y (j + 1) - m * x j
  have hRec (j : ℕ) : d j = k * d (j + 1) := by
    have hBalance' : x (j + 1) - x j = V * (y (j + 2) - y (j + 1)) / L :=
      (eq_div_iff hL).mpr (by linarith [hBalance j])
    change y (j + 1) - m * x j = k * (y (j + 2) - m * x (j + 1))
    calc
      _ = y (j + 2) - m * x (j + 1) -
          (y (j + 2) - y (j + 1)) + m * (x (j + 1) - x j) := by ring
      _ = _ := by rw [hBalance', hEfficiency]; unfold k; ring
  change d 0 = k ^ N * d N
  induction N with
  | zero => simp
  | succ n ih =>
    calc
      d 0 = k ^ n * d n := ih
      _ = k ^ (n + 1) * d (n + 1) := by rw [hRec n, pow_succ, mul_assoc]

/-- **Overall efficiency.** `n` ideal stages and `N` stages of Murphree efficiency `E` give the
same ratio of terminal driving forces exactly when `n log λ = N log (1 + E (λ - 1))`. -/
theorem murphree_stage_ratio (r E n : ℝ) (N : ℕ) (hr : 0 < r) (hE : 0 < 1 + E * (r - 1)) :
    r ^ n = (1 + E * (r - 1)) ^ N ↔ n * Real.log r = N * Real.log (1 + E * (r - 1)) := by
  rw [← Real.log_rpow hr n, ← Real.log_pow]
  exact ⟨congrArg Real.log, Real.log_injOn_pos (Real.rpow_pos_of_pos hr _) (pow_pos hE _)⟩

/-- The constant-volatility equilibrium curve is strictly increasing on `[0, ∞)`. -/
theorem relVolEquilibrium_le_iff {α u v : ℝ} (hα : 1 < α) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    relVolEquilibrium α u ≤ relVolEquilibrium α v ↔ u ≤ v := by
  have hDen (x : ℝ) (hx : 0 ≤ x) : 0 < 1 + (α - 1) * x :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hα.le) hx)
  unfold relVolEquilibrium
  rw [div_le_div_iff₀ (hDen u hu) (hDen v hv)]
  have hProduct :
      α * v * (1 + (α - 1) * u) - α * u * (1 + (α - 1) * v) = α * (v - u) := by ring
  rw [← sub_nonneg, hProduct, mul_nonneg_iff_of_pos_left (zero_lt_one.trans hα), sub_nonneg]

/-- **Minimum reflux.** The stepped liquid composition passes below the feed composition after
finitely many stages exactly when the reflux ratio exceeds
`(xD - y*(xF)) / (y*(xF) - xF)`. -/
theorem rectifying_stages_finite_iff {α R xF xD : ℝ} (hα : 1 < α) (hR : 0 ≤ R) (hF : 0 < xF)
    (hFD : xF < xD) (hD : xD < 1) (x : ℕ → ℝ) (h0 : x 0 = xD)
    (hMem : ∀ n, x n ∈ Icc (0 : ℝ) 1)
    (hStep : ∀ n, relVolEquilibrium α (x (n + 1)) = (R * x n + xD) / (R + 1)) :
    (∃ n, x n < xF) ↔
      xD - relVolEquilibrium α xF < R * (relVolEquilibrium α xF - xF) := by
  let Y := relVolEquilibrium α
  let line (u : ℝ) := (R * u + xD) / (R + 1)
  let den (u : ℝ) := 1 + (α - 1) * u
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hR1 : 0 < R + 1 := by linarith
  have hD0 : 0 < xD := hF.trans hFD
  have hden (u : ℝ) (hu : 0 ≤ u) : 0 < den u := by
    dsimp [den]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hα.le) hu)
  have hCut : xD - Y xF < R * (Y xF - xF) ↔ line xF < Y xF := by
    unfold line
    rw [div_lt_iff₀ hR1]
    constructor <;> intro h <;> linarith
  have hLineMono : Monotone line := by
    intro u v huv
    exact div_le_div_of_nonneg_right
      (add_le_add_left (mul_le_mul_of_nonneg_left huv hR) _) hR1.le
  have hLineEnd : line xD = xD := by
    unfold line
    apply (div_eq_iff hR1.ne').mpr
    ring
  have hYEnd : xD < Y xD := by
    change xD < α * xD / den xD
    rw [lt_div_iff₀ (hden xD hD0.le)]
    have hp := mul_pos (mul_pos hD0 (sub_pos.mpr hα)) (sub_pos.mpr hD)
    dsimp [den]
    nlinarith only [hp]
  have hUpper (j : ℕ) : x j ≤ xD := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      apply (relVolEquilibrium_le_iff hα (hMem _).1 hD0.le).mp
      change relVolEquilibrium α (x (j + 1)) ≤ Y xD
      rw [hStep j]
      exact ((hLineMono ih).trans_eq hLineEnd).trans hYEnd.le
  change (∃ n, x n < xF) ↔ xD - Y xF < R * (Y xF - xF)
  rw [hCut]
  constructor
  · contrapose!
    intro hPinch j
    induction j with
    | zero => simpa [h0] using hFD.le
    | succ j ih =>
      apply (relVolEquilibrium_le_iff hα hF.le (hMem _).1).mp
      change Y xF ≤ relVolEquilibrium α (x (j + 1))
      rw [hStep j]
      exact hPinch.trans (hLineMono ih)
  · intro hGap
    by_contra! hNever
    let g (u : ℝ) := (R + 1) * (α * u) - (R * u + xD) * den u
    have hGapEq (u : ℝ) (hu : 0 ≤ u) :
        Y u - line u = g u / ((R + 1) * den u) := by
      change α * u / den u - (R * u + xD) / (R + 1) = _
      unfold g
      field_simp [(hden u hu).ne', hR1.ne'] <;> ring
    have hG (u : ℝ) (hu : 0 ≤ u) (hy : line u < Y u) : 0 < g u := by
      have hp := sub_pos.mpr hy
      rw [hGapEq u hu] at hp
      exact (div_pos_iff_of_pos_right (mul_pos hR1 (hden u hu))).mp hp
    let m := min (g xF) (g xD)
    have hm : 0 < m := lt_min (hG xF hF.le hGap) (hG xD hD0.le (by rw [hLineEnd]; exact hYEnd))
    let M := (R + 1) * α
    have hM : 0 < M := mul_pos hR1 hα0
    let δ := m / M
    have hδ : 0 < δ := div_pos hm hM
    have hDrop (j : ℕ) : δ ≤ Y (x j) - Y (x (j + 1)) := by
      let u := x j
      have hLower : xF ≤ u := hNever j
      have hHigh : u ≤ xD := hUpper j
      have hChord :
          (xD - u) * g xF + (u - xF) * g xD +
            (xD - xF) * R * (α - 1) * (u - xF) * (xD - u) =
            (xD - xF) * g u := by
        dsimp [g, den]
        ring
      have hAbove : m ≤ g u := by
        have ha := mul_le_mul_of_nonneg_left (min_le_left (g xF) (g xD)) (sub_nonneg.mpr hHigh)
        have hb := mul_le_mul_of_nonneg_left (min_le_right (g xF) (g xD)) (sub_nonneg.mpr hLower)
        have hc : 0 ≤ (xD - xF) * R * (α - 1) * (u - xF) * (xD - u) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hFD.le) hR)
            (sub_nonneg.mpr hα.le)) (sub_nonneg.mpr hLower)) (sub_nonneg.mpr hHigh)
        apply le_of_mul_le_mul_left ?_ (sub_pos.mpr hFD)
        change (xD - xF) * m ≤ (xD - xF) * g u
        change (xD - u) * m ≤ _ at ha
        change (u - xF) * m ≤ _ at hb
        nlinarith only [ha, hb, hc, hChord]
      have hDenBound : (R + 1) * den u ≤ M := by
        unfold M
        apply mul_le_mul_of_nonneg_left _ hR1.le
        have hp := mul_nonneg (sub_nonneg.mpr hα.le) (sub_nonneg.mpr (hMem j).2)
        dsimp [den, u]
        nlinarith only [hp]
      have hDenPos := mul_pos hR1 (hden u (hMem j).1)
      have hNext : Y (x (j + 1)) = line u := hStep j
      rw [hNext, hGapEq u (hMem j).1]
      calc
        δ = m / M := rfl
        _ ≤ m / ((R + 1) * den u) := div_le_div_of_nonneg_left hm.le hDenPos hDenBound
        _ ≤ g u / ((R + 1) * den u) := div_le_div_of_nonneg_right hAbove hDenPos.le
    have hDecay (j : ℕ) : Y (x j) ≤ Y (x 0) - (j : ℝ) * δ := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.cast_succ]
        linarith [hDrop j]
    obtain ⟨j, hj⟩ := exists_nat_gt (Y (x 0) / δ)
    have hNeg : Y (x 0) - (j : ℝ) * δ < 0 :=
      sub_neg.mpr ((div_lt_iff₀ hδ).mp hj)
    have hNonneg : 0 ≤ Y (x j) :=
      div_nonneg (mul_nonneg hα0.le (hMem j).1) (hden _ (hMem j).1).le
    linarith [hDecay j]

end Coelestis.ChemicalEngineering
