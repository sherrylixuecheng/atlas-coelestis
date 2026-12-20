import Coelestis.ChemicalEngineering.GraetzFirstModeSigned

set_option autoImplicit false

open Set Coelestis.ChemicalEngineering

private theorem negativeModeEquations (q : ℝ) (R J : ℝ → ℝ)
    (h : IsGraetzPositiveMode q R J) :
    ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x => -R x) ((-J r) / r) r ∧
      HasDerivAt (fun x => -J x) (-q * (r * (1 - r ^ 2)) * (-R r)) r := by
  intro r hr
  have hEq := h.2.2.2.2.2 r hr
  exact ⟨by simpa only [neg_div, Pi.neg_def] using hEq.1.neg,
    by simpa only [mul_neg, Pi.neg_def] using hEq.2.neg⟩

/-- A positive regular reference exists and its negative realizes the signed case. -/
example : ∃ q : ℝ, ∃ R J : ℝ → ℝ, IsGraetzPositiveMode q R J ∧
    (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x => -R x) ((-J r) / r) r ∧
      HasDerivAt (fun x => -J x) (-q * (r * (1 - r ^ 2)) * (-R r)) r) := by
  obtain ⟨q, R, J, -, -, hR, hJ, hAxis, hWall, hPos, hEq⟩ := graetz_positive_mode_exists
  have h : IsGraetzPositiveMode q R J := ⟨hR, hJ, hAxis, hWall, hPos, hEq⟩
  exact ⟨q, R, J, h, negativeModeEquations q R J h⟩

/-- Applying the signed theorem to the negative mode recovers minus one. -/
example (q : ℝ) (R J : ℝ → ℝ) (h : IsGraetzPositiveMode q R J) :
    ∃ c : ℝ, c = -1 ∧ ∀ r ∈ Icc (0 : ℝ) 1, -R r = c * R r ∧ -J r = c * J r := by
  have ⟨hR, hJ, hAxis, hWall, hPos, _⟩ := h
  have hHalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine ⟨-(R (1 / 2)) / R (1 / 2), ?_, ?_⟩
  · rw [neg_div, div_self (hPos _ hHalf).ne']
  · exact graetz_first_mode_signed q R J (fun r => -R r) (fun r => -J r) h hR.neg hJ.neg
      (by simp [hAxis]) (by simp [hWall]) (negativeModeEquations q R J h)
