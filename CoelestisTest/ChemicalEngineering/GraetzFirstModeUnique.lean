import Coelestis.ChemicalEngineering.GraetzFirstModeUnique

open Coelestis.ChemicalEngineering Set

/-! Tests for CE-10 `GraetzFirstModeUnique`. -/

/-- Witness: the hypotheses of `graetz_first_mode_unique` hold together, since the mode
built by `graetz_positive_mode_exists` satisfies `IsGraetzPositiveMode`. -/
example : ∃ q : ℝ, ∃ R J : ℝ → ℝ, 0 < q ∧ q < 16 ∧ IsGraetzPositiveMode q R J := by
  obtain ⟨q, R, J, hq, hq16, hRc, hJc, hJ0, hR1, hpos, hd⟩ := graetz_positive_mode_exists
  exact ⟨q, R, J, hq, hq16, hRc, hJc, hJ0, hR1, hpos, hd⟩

/-- Lagrange identity at `r = 1/2` between the constructed first mode `(q, R, J)` and the
explicit `q = 0` solution `R ≡ 1`, `J ≡ 0`: every hypothesis is discharged, and the identity
reduces to the flux equation `(−J)' = q r (1 − r²) R`. -/
example : ∃ q : ℝ, ∃ R J : ℝ → ℝ, IsGraetzPositiveMode q R J ∧
    HasDerivAt (fun x => R x * 0 - 1 * J x)
      ((q - 0) * ((1 / 2) * (1 - (1 / 2) ^ 2) * R (1 / 2) * 1)) (1 / 2) := by
  obtain ⟨q, R, J, -, -, hRc, hJc, hJ0, hR1, hpos, hd⟩ := graetz_positive_mode_exists
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨q, R, J, ⟨hRc, hJc, hJ0, hR1, hpos, hd⟩, ?_⟩
  exact graetz_lagrange_identity q 0 (1 / 2) R J (fun _ => 1) (fun _ => 0)
    (hd _ hr).1 (hd _ hr).2 (by simpa using hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ))
    (by simpa using hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ))

/-- `graetz_first_mode_unique` applied to two constructed positive modes. -/
example : ∃ q₁ q₂ : ℝ, ∃ R₁ J₁ R₂ J₂ : ℝ → ℝ, IsGraetzPositiveMode q₁ R₁ J₁ ∧
    IsGraetzPositiveMode q₂ R₂ J₂ ∧ q₁ = q₂ := by
  obtain ⟨q, R, J, -, -, hRc, hJc, hJ0, hR1, hpos, hd⟩ := graetz_positive_mode_exists
  have h : IsGraetzPositiveMode q R J := ⟨hRc, hJc, hJ0, hR1, hpos, hd⟩
  exact ⟨q, q, R, J, R, J, h, h, graetz_first_mode_unique q q R J R J h h⟩

/-- Known answer: the overlap weight `∫₀¹ r (1 − r²) dr = 1/4` (both profiles `≡ 1`). -/
example : ∫ r in (0 : ℝ)..1, r * (1 - r ^ 2) * (fun _ => (1 : ℝ)) r * (fun _ => (1 : ℝ)) r
    = 1 / 4 := by
  simp only [mul_one, mul_sub, ← pow_succ']
  rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
    (intervalIntegral.intervalIntegrable_pow _)]
  simp [integral_pow]
  norm_num

/-- Sanity check: the profile `R ≡ 1` with flux `J ≡ 0` solves the equation for `q = 0`
but violates the wall condition, so it is not a positive mode. -/
example : ¬ IsGraetzPositiveMode 0 (fun _ => 1) (fun _ => 0) := by
  rintro ⟨-, -, -, h1, -⟩
  exact one_ne_zero h1

/-- The first eigenvalue is unique: any positive mode has the eigenvalue of the
constructed one. -/
example (q : ℝ) (R J : ℝ → ℝ) (h : IsGraetzPositiveMode q R J) : 0 < q ∧ q < 16 := by
  obtain ⟨q₀, ⟨⟨R₀, J₀, h₀⟩, hq, hq16⟩, -⟩ := graetz_first_eigenvalue_existsUnique
  rw [graetz_first_mode_unique q q₀ R J R₀ J₀ h h₀]
  exact ⟨hq, hq16⟩
