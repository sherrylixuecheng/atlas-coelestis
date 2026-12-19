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
