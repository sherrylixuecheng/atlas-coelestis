import Coelestis.Plasma.WoltjerHelicityFlow

set_option autoImplicit false
namespace Coelestis.Plasma

example (t : ℝ) : (∑ _ : Fin 1, (1 : ℝ) * 2 ^ 2) / 1 ≤ ∑ _ : Fin 1, (2 : ℝ) ^ 2 := by
  refine woltjer_induction_energy (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ _ => 2)
    (fun _ _ _ => 0) (by simp) (by simp) ?_ one_pos (by simp) t
  intro u i
  simpa using (hasDerivAt_const u (2 : ℝ))

/-- PL-75: a genuinely evolving two-mode flow. With unit eigenvalues and weights and the skew
coupling `K = [[0, 1], [-1, 0]]`, the solution `x(t) = (sin t, cos t)` rotates, yet the helicity
`∑ xᵢ² = 1` is the same at all times; at `t = π/2` versus `0` this compares `(1, 0)` with
`(0, 1)`. -/
example (s t : ℝ) :
    (∑ i, (1 : ℝ) * (![Real.sin t, Real.cos t] : Fin 2 → ℝ) i ^ 2) =
      ∑ i, (1 : ℝ) * (![Real.sin s, Real.cos s] : Fin 2 → ℝ) i ^ 2 := by
  refine woltjer_induction_helicity (fun _ : Fin 2 => 1) (fun _ => 1)
    (fun u => ![Real.sin u, Real.cos u]) (fun _ => !![0, 1; -1, 0]) (by simp) ?_ ?_ s t
  · intro _ i j
    fin_cases i <;> fin_cases j <;> simp
  · intro u i
    fin_cases i
    · simpa [Fin.sum_univ_two] using Real.hasDerivAt_sin u
    · simpa [Fin.sum_univ_two] using Real.hasDerivAt_cos u

end Coelestis.Plasma
