import Coelestis.ChemicalEngineering.GraetzFirstModeSimple

open Coelestis.ChemicalEngineering Set

/-! Tests for CE-10 `GraetzFirstModeSimple` (simplicity of the positive first mode). -/

/-- Witness: two distinct positive modes exist together (the constructed mode and its
double), so the hypotheses of `graetz_first_mode_simple` hold jointly. -/
example : ∃ q : ℝ, ∃ R J : ℝ → ℝ, IsGraetzPositiveMode q R J ∧
    IsGraetzPositiveMode q (fun r => 2 * R r) (fun r => 2 * J r) := by
  obtain ⟨q, R, J, -, -, hRc, hJc, hJ0, hR1, hpos, hd⟩ := graetz_positive_mode_exists
  have h : IsGraetzPositiveMode q R J := ⟨hRc, hJc, hJ0, hR1, hpos, hd⟩
  exact ⟨q, R, J, h, graetz_positive_mode_smul q 2 R J two_pos h⟩

/-- Known answer: comparing a mode with its double recovers the constant `2` at `r = 1/2`,
where the profile is positive, so the constant is forced. -/
example (q : ℝ) (R J : ℝ → ℝ) (h : IsGraetzPositiveMode q R J) :
    ∃ c : ℝ, c = 2 ∧ ∀ r ∈ Icc (0 : ℝ) 1, 2 * R r = c * R r ∧ 2 * J r = c * J r := by
  obtain ⟨c, hc, hrel⟩ := graetz_first_mode_simple_of_eq q R J (fun r => 2 * R r)
    (fun r => 2 * J r) h (graetz_positive_mode_smul q 2 R J two_pos h)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hpos : 0 < R (1 / 2) := h.2.2.2.2.1 _ hhalf
  have h2 := (hrel (1 / 2) (Ioo_subset_Icc_self hhalf)).1
  have hc2 : c = 2 := by
    have := mul_right_cancel₀ hpos.ne' h2
    linarith
  exact ⟨c, hc2, hrel⟩

/-- Known answer: the Wronskian of a mode with itself vanishes on `[0,1]`. -/
example (q : ℝ) (R J : ℝ → ℝ) (h : IsGraetzPositiveMode q R J) :
    ∀ r ∈ Icc (0 : ℝ) 1, R r * J r - R r * J r = 0 :=
  graetz_positive_mode_wronskian_zero q R J R J h h

/-- Sanity check: a negative multiple of a positive mode is not a positive mode. -/
example (q : ℝ) (R J : ℝ → ℝ) (h : IsGraetzPositiveMode q R J) :
    ¬ IsGraetzPositiveMode q (fun r => -R r) (fun r => -J r) := by
  rintro ⟨-, -, -, -, hneg, -⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h1 := hneg _ hhalf
  have h2 := h.2.2.2.2.1 _ hhalf
  simp only at h1
  linarith

/-- Every positive mode is a positive multiple of the constructed one on `[0,1]`. -/
example (q : ℝ) (R J : ℝ → ℝ) (h : IsGraetzPositiveMode q R J) :
    ∃ q₀ : ℝ, ∃ R₀ J₀ : ℝ → ℝ, q = q₀ ∧ 0 < q₀ ∧ q₀ < 16 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc (0 : ℝ) 1, R r = c * R₀ r ∧ J r = c * J₀ r := by
  obtain ⟨q₀, R₀, J₀, hq, hq16, hRc, hJc, hJ0, hR1, hpos, hd⟩ := graetz_positive_mode_exists
  obtain ⟨hqq, hrest⟩ := graetz_first_mode_simple q₀ q R₀ J₀ R J
    ⟨hRc, hJc, hJ0, hR1, hpos, hd⟩ h
  exact ⟨q₀, R₀, J₀, hqq.symm, hq, hq16, hrest⟩
