import Coelestis.ChemicalEngineering.FenskeKremserStages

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

Catalogue id: CE-03. Draft author: Claude Opus 5.6. Unbuilt.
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
  have hStep (j : ℕ) : y (j + 1) - m * x j =
      (1 + E * (m * V / L - 1)) * (y (j + 2) - m * x (j + 1)) := by
    have hLiquid : x j = x (j + 1) - V / L * (E * (y (j + 2) - m * x (j + 1))) := by
      have hb := hBalance j
      rw [hEfficiency j] at hb
      field_simp
      linarith
    have hVapour : y (j + 1) = y (j + 2) - E * (y (j + 2) - m * x (j + 1)) := by
      linarith [hEfficiency j]
    have hForm : y (j + 1) - m * x j =
        (y (j + 2) - E * (y (j + 2) - m * x (j + 1))) -
          m * (x (j + 1) - V / L * (E * (y (j + 2) - m * x (j + 1)))) := by
      rw [← hLiquid, ← hVapour]
    rw [hForm]
    ring
  induction N with
  | zero => simp
  | succ N ih =>
    change _ = _ * (y (N + 2) - m * x (N + 1))
    rw [ih, hStep N, pow_succ]
    ring

/-- **Overall efficiency.** `n` ideal stages and `N` stages of Murphree efficiency `E` give the
same ratio of terminal driving forces exactly when `n log λ = N log (1 + E (λ - 1))`. -/
theorem murphree_stage_ratio (r E n : ℝ) (N : ℕ) (hr : 0 < r) (hE : 0 < 1 + E * (r - 1)) :
    r ^ n = (1 + E * (r - 1)) ^ N ↔ n * Real.log r = N * Real.log (1 + E * (r - 1)) := by
  rw [← Real.log_rpow hr, ← Real.log_pow]
  constructor
  · intro h
    rw [h]
  · intro h
    exact Real.log_injOn_pos (mem_Ioi.mpr (Real.rpow_pos_of_pos hr n))
      (mem_Ioi.mpr (pow_pos hE N)) h

/-- The constant-volatility equilibrium curve is strictly increasing on `[0, ∞)`. -/
theorem relVolEquilibrium_le_iff {α u v : ℝ} (hα : 1 < α) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    relVolEquilibrium α u ≤ relVolEquilibrium α v ↔ u ≤ v := by
  have hαs : 0 < α - 1 := by linarith
  have hdu : 0 < 1 + (α - 1) * u := by linarith [mul_nonneg hαs.le hu]
  have hdv : 0 < 1 + (α - 1) * v := by linarith [mul_nonneg hαs.le hv]
  unfold relVolEquilibrium
  rw [div_le_div_iff₀ hdu hdv]
  constructor
  · intro h
    have hScaled : α * u ≤ α * v := by nlinarith
    exact le_of_mul_le_mul_left hScaled (by linarith)
  · intro h
    have hScaled : α * u ≤ α * v := mul_le_mul_of_nonneg_left h (by linarith)
    nlinarith

/-- Polynomial numerator of the gap between equilibrium curve and rectifying line. -/
private lemma rectifying_gap_lower {α R xF xD x : ℝ} (hα : 1 < α) (hR : 0 ≤ R)
    (hFD : xF < xD) (hx : x ∈ Icc xF xD) {g : ℝ}
    (hEndF : g ≤ α * xF * (R + 1) - (R * xF + xD) * (1 + (α - 1) * xF))
    (hEndD : g ≤ α * xD * (R + 1) - (R * xD + xD) * (1 + (α - 1) * xD)) :
    g ≤ α * x * (R + 1) - (R * x + xD) * (1 + (α - 1) * x) := by
  have hWidth : 0 < xD - xF := by linarith
  have hLeft : 0 ≤ x - xF := by linarith [hx.1]
  have hRight : 0 ≤ xD - x := by linarith [hx.2]
  have hChord : (xD - xF) * (α * x * (R + 1) - (R * x + xD) * (1 + (α - 1) * x)) =
      (xD - x) * (α * xF * (R + 1) - (R * xF + xD) * (1 + (α - 1) * xF)) +
        (x - xF) * (α * xD * (R + 1) - (R * xD + xD) * (1 + (α - 1) * xD)) +
        R * (α - 1) * ((x - xF) * (xD - x)) * (xD - xF) := by ring
  have hBulge : 0 ≤ R * (α - 1) * ((x - xF) * (xD - x)) * (xD - xF) := by
    have h1 : 0 ≤ α - 1 := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg hR h1) (mul_nonneg hLeft hRight)) hWidth.le
  have hF := mul_le_mul_of_nonneg_left hEndF hRight
  have hD := mul_le_mul_of_nonneg_left hEndD hLeft
  have hTotal : (xD - xF) * g ≤
      (xD - xF) * (α * x * (R + 1) - (R * x + xD) * (1 + (α - 1) * x)) := by
    rw [hChord]
    nlinarith
  exact le_of_mul_le_mul_left hTotal hWidth

/-- **Minimum reflux.** The stepped liquid composition passes below the feed composition after
finitely many stages exactly when the reflux ratio exceeds
`(xD - y*(xF)) / (y*(xF) - xF)`. -/
theorem rectifying_stages_finite_iff {α R xF xD : ℝ} (hα : 1 < α) (hR : 0 ≤ R) (hF : 0 < xF)
    (hFD : xF < xD) (hD : xD < 1) (x : ℕ → ℝ) (h0 : x 0 = xD)
    (hMem : ∀ n, x n ∈ Icc (0 : ℝ) 1)
    (hStep : ∀ n, relVolEquilibrium α (x (n + 1)) = (R * x n + xD) / (R + 1)) :
    (∃ n, x n < xF) ↔
      xD - relVolEquilibrium α xF < R * (relVolEquilibrium α xF - xF) := by
  have hR1 : 0 < R + 1 := by linarith
  have hαs : 0 < α - 1 := by linarith
  have hD0 : 0 < xD := hF.trans hFD
  constructor
  · intro hBelow
    by_contra hNot
    have hPinch : R * (relVolEquilibrium α xF - xF) ≤ xD - relVolEquilibrium α xF :=
      not_lt.mp hNot
    have hAbove (n : ℕ) : xF ≤ x n := by
      induction n with
      | zero => rw [h0]; exact hFD.le
      | succ n ih =>
        rw [← relVolEquilibrium_le_iff hα hF.le (hMem (n + 1)).1, hStep n, le_div_iff₀ hR1]
        have hMono := mul_le_mul_of_nonneg_left ih hR
        nlinarith
    obtain ⟨n, hn⟩ := hBelow
    exact absurd (hAbove n) (not_le.mpr hn)
  · intro hReflux
    by_contra hNone
    have hAbove (n : ℕ) : xF ≤ x n := by
      by_contra h
      exact hNone ⟨n, not_le.mp h⟩
    have hdF : 0 < 1 + (α - 1) * xF := by linarith [mul_nonneg hαs.le hF.le]
    have hEqF : relVolEquilibrium α xF * (1 + (α - 1) * xF) = α * xF := by
      unfold relVolEquilibrium
      exact div_mul_cancel₀ _ hdF.ne'
    have hEndF : 0 < α * xF * (R + 1) - (R * xF + xD) * (1 + (α - 1) * xF) := by
      have h := mul_pos (sub_pos.mpr hReflux) hdF
      have hId : (R * (relVolEquilibrium α xF - xF) - (xD - relVolEquilibrium α xF)) *
          (1 + (α - 1) * xF) =
          α * xF * (R + 1) - (R * xF + xD) * (1 + (α - 1) * xF) := by
        linear_combination (R + 1) * hEqF
      rwa [hId] at h
    have hEndD : 0 < α * xD * (R + 1) - (R * xD + xD) * (1 + (α - 1) * xD) := by
      have hId : α * xD * (R + 1) - (R * xD + xD) * (1 + (α - 1) * xD) =
          xD * (R + 1) * ((α - 1) * (1 - xD)) := by ring
      rw [hId]
      exact mul_pos (mul_pos hD0 hR1) (mul_pos hαs (sub_pos.mpr hD))
    obtain ⟨g, hg, hgF, hgD⟩ : ∃ g : ℝ, 0 < g ∧
        g ≤ α * xF * (R + 1) - (R * xF + xD) * (1 + (α - 1) * xF) ∧
        g ≤ α * xD * (R + 1) - (R * xD + xD) * (1 + (α - 1) * xD) :=
      ⟨_, lt_min hEndF hEndD, min_le_left _ _, min_le_right _ _⟩
    have hα0 : 0 < α := by linarith
    have hDrop (z : ℝ) (hz : z ∈ Icc xF xD) :
        (R * z + xD) / (R + 1) ≤ relVolEquilibrium α z - g / ((R + 1) * α) := by
      have hz0 : 0 ≤ z := hF.le.trans hz.1
      have hz1 : z ≤ 1 := hz.2.trans hD.le
      have hdz : 0 < 1 + (α - 1) * z := by linarith [mul_nonneg hαs.le hz0]
      have hdzle : 1 + (α - 1) * z ≤ α := by
        nlinarith [mul_nonneg hαs.le (sub_nonneg.mpr hz1)]
      have hGap := rectifying_gap_lower hα hR hFD hz hgF hgD
      have hDiff : relVolEquilibrium α z - (R * z + xD) / (R + 1) =
          (α * z * (R + 1) - (R * z + xD) * (1 + (α - 1) * z)) /
            ((R + 1) * (1 + (α - 1) * z)) := by
        unfold relVolEquilibrium
        field_simp
      have hLower : g / ((R + 1) * α) ≤
          (α * z * (R + 1) - (R * z + xD) * (1 + (α - 1) * z)) /
            ((R + 1) * (1 + (α - 1) * z)) := by
        rw [div_le_div_iff₀ (mul_pos hR1 hα0) (mul_pos hR1 hdz)]
        have h1 : g * ((R + 1) * (1 + (α - 1) * z)) ≤ g * ((R + 1) * α) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdzle hR1.le) hg.le
        have h2 := mul_le_mul_of_nonneg_right hGap (mul_pos hR1 hα0).le
        exact h1.trans h2
      linarith
    set e : ℝ := g / ((R + 1) * α)
    have he : 0 < e := div_pos hg (mul_pos hR1 hα0)
    have hDescent (n : ℕ) : x n ≤ xD ∧
        relVolEquilibrium α (x n) ≤ relVolEquilibrium α xD - n * e := by
      induction n with
      | zero =>
        rw [h0]
        constructor
        · exact le_rfl
        · simp
      | succ n ih =>
        have hNext := hDrop (x n) ⟨hAbove n, ih.1⟩
        rw [← hStep n] at hNext
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hne : 0 ≤ (n : ℝ) * e := mul_nonneg hn0 he.le
        have hTotal : relVolEquilibrium α (x (n + 1)) ≤
            relVolEquilibrium α xD - ((n : ℝ) * e + e) := by linarith [ih.2]
        constructor
        · rw [← relVolEquilibrium_le_iff hα (hMem (n + 1)).1 hD0.le]
          linarith
        · push_cast
          linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((relVolEquilibrium α xD - relVolEquilibrium α xF) / e)
    rw [div_lt_iff₀ he] at hn
    have hLow := (relVolEquilibrium_le_iff hα hF.le (hMem n).1).mpr (hAbove n)
    linarith [(hDescent n).2]

end Coelestis.ChemicalEngineering
