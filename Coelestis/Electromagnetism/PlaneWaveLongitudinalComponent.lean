import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# Longitudinal component of a vacuum plane wave (EL-48)

For a smooth electric profile E(phase), each spatial derivative contributes
its corresponding wave-covector coefficient. Gauss's vacuum equation then
makes the longitudinal profile constant. One zero longitudinal datum
eliminates this constant and yields transversality at every phase.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset

/-- Vacuum divergence fixes the longitudinal component of a plane wave across phases. -/
theorem plane_wave_longitudinal_constant {n : ℕ} (k : Fin n → ℝ)
    (E : Fin n → ℝ → ℝ) (hE : ∀ i, Differentiable ℝ (E i))
    (hGauss : ∀ z : ℝ, (∑ i, deriv (fun t : ℝ => E i (z + k i * t)) 0) = 0) :
    ∀ z z' : ℝ, (∑ i, k i * E i z) = ∑ i, k i * E i z'  := by
  have hComp (i : Fin n) (z : ℝ) :
      deriv (fun t : ℝ => E i (z + k i * t)) 0 = k i * deriv (E i) z := by
    have hLine : HasDerivAt (fun t : ℝ => z + k i * t) (k i) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (k i)).const_add z)
    have h := ((hE i z).hasDerivAt).comp_of_eq 0 hLine (by simp)
    simpa [Function.comp_def, mul_comm] using h.deriv
  have hLong (z : ℝ) : HasDerivAt (fun s => ∑ i, k i * E i s) 0 z := by
    have h := HasDerivAt.fun_sum (u := univ) fun i _ => ((hE i z).hasDerivAt).const_mul (k i)
    exact h.congr_deriv (by simpa only [hComp] using hGauss z)
  exact is_const_of_deriv_eq_zero (fun z => (hLong z).differentiableAt) (fun z => (hLong z).deriv)

end Coelestis.Electromagnetism
