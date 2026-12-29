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

/-- PL-75: opposite curl eigenvalues turn the skew coupling into a hyperbolic flow.
The signed helicity stays fixed while the mode energy grows between zero and one. -/
example :
    ∃ (x : ℝ → Fin 2 → ℝ) (K : ℝ → Fin 2 → Fin 2 → ℝ),
      (∀ t i j, K t i j = -K t j i) ∧
      (∀ t i, HasDerivAt (fun u => x u i)
        ((![1, -1] : Fin 2 → ℝ) i * ∑ j, K t i j * x t j) t) ∧
      (∀ t, (∑ i, (![1, -1] : Fin 2 → ℝ) i * x t i ^ 2) = 1) ∧
      (∑ i, x 0 i ^ 2) < ∑ i, x 1 i ^ 2 := by
  let x : ℝ → Fin 2 → ℝ := fun t => ![Real.cosh t, Real.sinh t]
  let K : ℝ → Fin 2 → Fin 2 → ℝ := fun _ => !![0, 1; -1, 0]
  let curlEigenvalue : Fin 2 → ℝ := ![1, -1]
  have hskew (t : ℝ) (i j : Fin 2) : K t i j = -K t j i := by
    fin_cases i <;> fin_cases j <;> simp [K]
  have hflow (t : ℝ) (i : Fin 2) :
      HasDerivAt (fun u => x u i) (curlEigenvalue i * ∑ j, K t i j * x t j) t := by
    fin_cases i
    · simpa [x, K, curlEigenvalue, Fin.sum_univ_two] using Real.hasDerivAt_cosh t
    · simpa [x, K, curlEigenvalue, Fin.sum_univ_two] using Real.hasDerivAt_sinh t
  refine ⟨x, K, hskew, hflow, ?_, ?_⟩
  · intro t
    have hinv (i : Fin 2) : curlEigenvalue i * curlEigenvalue i = 1 := by
      fin_cases i <;> norm_num [curlEigenvalue]
    rw [woltjer_induction_helicity curlEigenvalue curlEigenvalue x K hinv hskew hflow 0 t]
    norm_num [x, curlEigenvalue, Fin.sum_univ_two]
  · have hcosh : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
    norm_num [x, Fin.sum_univ_two]
    nlinarith [sq_nonneg (Real.sinh 1)]

end Coelestis.Plasma
