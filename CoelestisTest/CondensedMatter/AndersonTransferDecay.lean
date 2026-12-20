import Coelestis.CondensedMatter.AndersonTransferDecay

set_option autoImplicit false
open Filter
open scoped Topology Matrix
namespace Coelestis.CondensedMatter

example : anderson_transfer (fun _ : ℕ => 3) 0 0 = !![(-3 : ℝ), -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [anderson_transfer]

example :
    ∀ n, |(0 : ℝ)| ≤ |(0 : ℝ)| * (1 / 2 : ℝ) ^ n := by
  intro n
  simp


example :
    let V : ℕ → ℝ := fun _ => 3
    let u : ℕ → ℝ := fun _ => 0
    ∀ n, |u n| ≤ |u 0| * (1 / 2 : ℝ) ^ n := by
  dsimp
  intro n
  exact anderson_transfer_decay_conditional
    (fun _ => 3) (fun _ => 0) 0 (1 / 2) (by norm_num) (by norm_num)
    (by intro n; norm_num) (by intro n; norm_num)
    (by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

example : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

end Coelestis.CondensedMatter
