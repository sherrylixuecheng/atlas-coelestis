import Coelestis.AdvancedQuantum.CookOutgoingInteraction

open Coelestis.AdvancedQuantum
open scoped BoundedContinuousFunction

example (u : ℝ →ᵇ ℂ) (k x : ℝ) : cookInteraction (fun _ => 0) k u x = 0 := by
  simp [cookInteraction]

example (φ : ℝ →ᵇ ℂ) :
    ∃! u : ℝ →ᵇ ℂ, ∀ x, u x = φ x + cookInteraction (fun _ => 0) 1 u x :=
  cook_outgoing_solution (by simp) zero_lt_one le_rfl (by simp) φ

example (x y : ℝ) : ‖cookOutgoing Real.pi x y‖ = 1 := by
  rw [cook_outgoing_norm Real.pi_pos, div_self Real.pi_ne_zero]

/-! ## QA-56: the non-zero Gaussian potential `V(y) = exp(-y²)`

`π ∫ |V| = π^{3/2} < 6`, so the outgoing Lippmann–Schwinger equation is uniquely solvable for
every momentum `k ≥ 6` and every bounded continuous source, and a source of modulus at most `1`
(the plane wave) gives a solution of norm at most `6/(6 - π^{3/2})`. -/

open MeasureTheory

private noncomputable def gaussW (y : ℝ) : ℝ := Real.exp (-y ^ 2)

private theorem gaussW_integrable : Integrable gaussW := by
  have h := integrable_exp_neg_mul_sq (b := 1) one_pos
  simp only [neg_mul, one_mul] at h
  exact h

private theorem gaussW_weak : Real.pi * (∫ y, |gaussW y|) < 6 := by
  have hInt : (∫ y, |gaussW y|) = Real.sqrt Real.pi := by
    simp_rw [gaussW, abs_of_pos (Real.exp_pos _)]
    simpa using integral_gaussian 1
  rw [hInt]
  have hpi := Real.pi_lt_d2
  have hsq : Real.sqrt Real.pi < 1.78 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  nlinarith [Real.sqrt_nonneg Real.pi, Real.pi_pos]

/-- The plane wave `exp(2πi·7x)` as a bounded continuous source. -/
private noncomputable def wave7 : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => Complex.exp (((2 * Real.pi * 7 * x : ℝ) : ℂ) * Complex.I))
    (by fun_prop) 1 (fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

/-- Unique solvability and the amplitude bound at `k = 7` for a non-zero potential. -/
example : ∃ u : ℝ →ᵇ ℂ, (∀ x, u x = wave7 x + cookInteraction gaussW 7 u x) ∧
    ‖u‖ ≤ 6 / (6 - Real.pi * (∫ y, |gaussW y|)) := by
  obtain ⟨u, hu, _⟩ := cook_outgoing_solution gaussW_integrable (by norm_num : (0 : ℝ) < 6)
    (by norm_num : (6 : ℝ) ≤ 7) gaussW_weak wave7
  exact ⟨u, hu, cook_outgoing_amplitude gaussW_integrable (by norm_num : (0 : ℝ) < 6)
    (by norm_num : (6 : ℝ) ≤ 7) gaussW_weak wave7 u
    (fun _ => (Complex.norm_exp_ofReal_mul_I _).le) hu⟩
