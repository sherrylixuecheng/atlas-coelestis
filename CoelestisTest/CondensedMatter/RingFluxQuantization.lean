import Coelestis.CondensedMatter.RingFluxQuantization
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

open Coelestis.CondensedMatter

-- The linear phase makes one turn and produces one positive flux quantum.
example : ∃ n : ℤ, Real.pi = n * Real.pi := by
  have h := ring_flux_quantized (fun x => 2 * Real.pi * x) (fun _ => Real.pi)
    1 1 1 (by norm_num) (by norm_num) (by norm_num) (intervalIntegrable_const)
    (fun x _ => by simpa only [div_one, mul_one] using (hasDerivAt_const_mul (x := x) (2 * Real.pi))) (by
      simp only [mul_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      exact Complex.exp_eq_one_iff.mpr ⟨1, by push_cast; ring⟩)
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  simpa [show 2 * Real.pi * 1 / (2 * 1) = Real.pi by ring] using hn

example : (∫ x in (0 : ℝ)..1, (fun _ : ℝ => Real.pi) x) =
    (1 : ℤ) * (2 * Real.pi * 1 / (2 * 1)) := by
  simp

/-! CD-19 restore: the loop law from vanishing supercurrent, on the real line as contour. -/

-- Non-vacuity: `γ = id`, `A ≡ π`, `∇θ ≡ 2π` (`e = ℏ = K = 1`) has zero supercurrent and one turn.
example : ∃ n : ℤ, (∫ s in (0 : ℝ)..1, inner ℝ ((fun _ : ℝ => Real.pi) (id s)) (deriv id s)) =
    n * (2 * Real.pi * 1 / (2 * 1)) := by
  refine ring_flux_quantized_of_zero_supercurrent (E := ℝ) id (fun _ => 2 * Real.pi)
    (fun _ => Real.pi) (fun s => 2 * Real.pi * s) 1 1 1 1 one_ne_zero (by norm_num) one_pos one_pos
    (fun s _ => ?_) (fun s _ => ?_) ?_ ?_
  · simpa [Real.inner_apply] using hasDerivAt_const_mul (x := s) (2 * Real.pi)
  · simp
  · simp
  · simp only [mul_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    exact Complex.exp_eq_one_iff.mpr ⟨1, by push_cast; ring⟩

-- Known answer: the tangential vector potential `⟪π, 1⟫` integrates to `π` over `[0,1]`.
example : (∫ s in (0 : ℝ)..1, inner ℝ ((fun _ : ℝ => Real.pi) (id s)) (deriv id s)) = Real.pi := by
  simp
