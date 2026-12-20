import Coelestis.Plasma.MHDLineTiedScopeClosed

namespace Coelestis.Plasma

example :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 : ℝ) := by norm_num

example :
    (0 : ℝ) ≤ ∫ x in (0 : ℝ)..1, (1 : ℝ) * (0 : ℝ) ^ 2 := by
  simp

example :
    (∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → v 0 = 0 → v 1 = 0 →
      0 ≤ ∫ s in (0 : ℝ)..1, (1 : ℝ) * deriv v s ^ 2) := by
  intro v hv h0 h1
  exact intervalIntegral.integral_nonneg (by norm_num)
    (fun s hs => mul_nonneg (by norm_num) (sq_nonneg _))

example :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 : ℝ)) ∧
      0 ≤ ∫ x in (0 : ℝ)..1, (1 : ℝ) * (0 : ℝ) ^ 2 ∧
      (1 : ℝ) * (∫ x in (0 : ℝ)..1, (0 : ℝ) ^ 2) ≤
        (1 : ℝ) ^ 2 * ∫ x in (0 : ℝ)..1, (1 : ℝ) * (0 : ℝ) ^ 2 := by
  apply mhd_line_tied_scope_closed_energy_criterion 1 1 (by norm_num) (by norm_num)
    (fun _ => 1) continuous_const (by intro x hx; norm_num)
    (fun _ => 0) (fun x => by simpa using (hasDerivAt_const x 0)) continuous_const (by norm_num)
  intro v hv h0 h1
  exact intervalIntegral.integral_nonneg (by norm_num)
    (fun s hs => mul_nonneg (by norm_num) (sq_nonneg _))

#check mhd_line_tied_scope_closed_energy_criterion

end Coelestis.Plasma
