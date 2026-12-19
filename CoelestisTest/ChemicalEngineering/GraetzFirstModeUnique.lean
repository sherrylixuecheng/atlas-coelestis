import Coelestis.ChemicalEngineering.GraetzFirstModeUnique

open Coelestis.ChemicalEngineering Set

/-! Tests for CE-10 `GraetzFirstModeUnique`. -/

/-- Witness: the hypotheses of `graetz_first_mode_unique` hold together, since the mode
built by `graetz_positive_mode_exists` satisfies `IsGraetzPositiveMode`. -/
example : ∃ q : ℝ, ∃ R J : ℝ → ℝ, 0 < q ∧ q < 16 ∧ IsGraetzPositiveMode q R J := by
  obtain ⟨q, R, J, hq, hq16, hRc, hJc, hJ0, hR1, hpos, hd⟩ := graetz_positive_mode_exists
  exact ⟨q, R, J, hq, hq16, hRc, hJc, hJ0, hR1, hpos, hd⟩

/-- Known answer: the Lagrange identity for one mode against itself gives zero derivative
of `R J − R J`, matching `(q − q) · … = 0`. -/
example (q r : ℝ) (R J : ℝ → ℝ) (hR : HasDerivAt R (J r / r) r)
    (hJ : HasDerivAt J (-q * (r * (1 - r ^ 2)) * R r) r) :
    HasDerivAt (fun x => R x * J x - R x * J x) 0 r := by
  simpa using graetz_lagrange_identity q q r R J R J hR hJ hR hJ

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
