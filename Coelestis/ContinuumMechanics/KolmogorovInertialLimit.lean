import Coelestis.ContinuumMechanics.KolmogorovViscousBalance
import Mathlib

/-!
# FL-15 · Inertial limit at a moving separation

For a sequence of viscosity-corrected radial balances, evaluate S₃/r along
any positive separations inside the balance range. A gradient envelope G
with νG/r tending to zero controls the normalized viscous remainder. The
velocity-equation derivation and the envelope itself are additional inputs.
-/

set_option autoImplicit false
open Filter
open scoped Topology
namespace Coelestis.ContinuumMechanics

theorem kolmogorov_moving_separation
    (S₂ S₃ D₂ : ℕ → ℝ → ℝ) (ν ε R r G : ℕ → ℝ) (e : ℝ)
    (hν : ∀ n, 0 ≤ ν n) (hr : ∀ n, r n ∈ Set.Ioo 0 (R n))
    (hd : ∀ n s, s ∈ Set.Ioo 0 (R n) → HasDerivAt (S₂ n) (D₂ n s) s)
    (hc : ∀ n, ContinuousAt (fun t => S₃ n t - 6 * ν n * D₂ n t) 0)
    (hb : ∀ n s, s ∈ Set.Ioo 0 (R n) →
      HasDerivAt (fun t => t ^ 4 * (S₃ n t - 6 * ν n * D₂ n t)) (-4 * ε n * s ^ 4) s)
    (hg : ∀ n, |D₂ n (r n)| ≤ G n)
    (hsmall : Tendsto (fun n => ν n * G n / r n) atTop (𝓝 0))
    (he : Tendsto ε atTop (𝓝 e)) :
    Tendsto (fun n => S₃ n (r n) / r n) atTop (𝓝 (-(4 / 5 : ℝ) * e)) := by
  have hlim : Tendsto (fun n => ν n * D₂ n (r n) / r n) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ hsmall
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (hν n), abs_of_pos (hr n).1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hg n) (hν n)) (hr n).1.le
  have h := (hlim.const_mul 6).sub (he.const_mul (4 / 5 : ℝ))
  rw [mul_zero, zero_sub, ← neg_mul] at h
  apply h.congr'
  filter_upwards with n
  have hp := (hr n).1.trans (hr n).2
  rw [kolmogorov_viscous_correction hp (hd n) (hc n) (hb n) (hr n), (hd n _ (hr n)).deriv]
  field_simp [(hr n).1.ne']
  <;> ring

end Coelestis.ContinuumMechanics
