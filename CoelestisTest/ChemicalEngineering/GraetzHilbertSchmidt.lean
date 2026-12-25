import Coelestis.ChemicalEngineering.GraetzHilbertSchmidt

open Coelestis.ChemicalEngineering Set

-- Known answer: the logarithmic kernel vanishes on the wall row `r = 1`.
example (s : ℝ) (hs : s ≤ 1) : graetzLogKernel 1 s = 0 := by
  simp [graetzLogKernel, max_eq_left hs]

-- Known answer: the kernel at `r = 1/2`, `s = 1/4` is `log 2`.
example : graetzLogKernel (1 / 2) (1 / 4) = Real.log 2 := by
  rw [graetzLogKernel, max_eq_left (by norm_num), one_div, Real.log_inv, neg_neg]

-- Non-vacuity of the kernel identity and the Hilbert–Schmidt bound for the first eigenvalue.
example : ∃ q : ℝ, graetzSeries q 1 = 0 ∧
    (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzLogKernel (1 / 2) s * graetzMode q s) =
      graetzMode q (1 / 2) / q ∧ (q ^ 2)⁻¹ ≤ 1 := by
  obtain ⟨q, -, -, hWall, -⟩ := graetz_first_mode_series
  refine ⟨q, hWall, graetz_mode_kernel_identity q hWall ⟨by norm_num, by norm_num⟩, ?_⟩
  simpa using graetz_inv_sq_sum_le {q} (by simpa using hWall)

-- Non-vacuity of the weighted Bessel inequality: one mode against itself.
example : ∃ q : ℝ, graetzSeries q 1 = 0 ∧
    (∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode q r * graetzMode q r) ^ 2 /
        (∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode q r * graetzMode q r) ≤
      ∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode q r * graetzMode q r := by
  obtain ⟨q, -, -, hWall, -⟩ := graetz_first_mode_series
  refine ⟨q, hWall, ?_⟩
  have h := graetz_weighted_bessel (graetzMode q) {q} graetzMode (graetzMode_continuous q)
    (fun k _ => graetzMode_continuous k)
    (fun k hk j hj hkj => by
      rw [Finset.mem_singleton] at hk hj; exact absurd (hk.trans hj.symm) hkj)
    (fun k hk => by
      rw [Finset.mem_singleton] at hk; subst hk
      simpa [sq, mul_assoc] using graetz_mode_norm_pos k)
  simpa using h

-- Known answer: the eigenvalues below `7` (none, by CE-10.2) form a finite set.
example : {q : ℝ | graetzSeries q 1 = 0 ∧ q ≤ 7}.Finite := graetz_eigenvalues_le_finite 7
