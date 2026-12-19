import Coelestis.Nonequilibrium.NetworkCurrentBound

/-! NE-16 · Two parallel transitions sharing the same endpoints.
Only the first is counted. The corrected variance rate is 3/2, while
the uncorrected traffic would give 3. -/

set_option autoImplicit false
namespace Coelestis.Nonequilibrium

example : 2 * (1 : ℝ) ^ 2 ≤ (3 / 2 : ℝ) *
    ((2 - 1) * Real.log (2 / 1) + (1 - 2) * Real.log (1 / 2)) := by
  let a : Fin 2 → ℝ := ![2,1]
  let b : Fin 2 → ℝ := ![1,2]
  let w : Fin 2 → ℝ := ![1,0]
  let π : Fin 2 → ℝ := ![1/2,1/2]
  let φ : Fin 2 → ℝ := ![1/4,-1/4]
  have h := network_current_bound (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
    a b w π φ (by intro e; fin_cases e <;> norm_num [a])
    (by intro e; fin_cases e <;> norm_num [b])
    (by intro f; norm_num [Fin.sum_univ_two, a, b] <;> ring)
    (by norm_num [Fin.sum_univ_two, π, φ])
    (by intro f; norm_num [Fin.sum_univ_two, a, b, w, π, φ] <;> ring)
    (3/2) (by norm_num [Fin.sum_univ_two, a, b, w, φ])
  norm_num [Fin.sum_univ_two, a, b, w] at h ⊢
  exact h

end Coelestis.Nonequilibrium
