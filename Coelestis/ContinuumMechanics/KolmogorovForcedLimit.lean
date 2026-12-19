import Coelestis.ContinuumMechanics.KolmogorovLongitudinal

/-!
# FL-15 · Four-fifths law with forcing and a moving viscous scale

The longitudinal velocity increment g takes values in a real Hilbert
space (e.g. scalar L²). Its gradient energy is bounded by the total G.
Uniform RMS increment and force bounds, finite limiting dissipation and
the sufficient separation condition √ν/r → 0 remove both remainders.
The stationary two-point transport and isotropic identities are explicit
inputs. This does not construct a family of turbulent solutions, prove a
nonzero dissipation anomaly, or assert a sharp dissipative cutoff.
-/

set_option autoImplicit false
open Filter Set Topology
open scoped InnerProductSpace
namespace Coelestis.ContinuumMechanics

/-- Estimate the viscous correction from the derivative of the actual
longitudinal second moment, with no uniform bound on the velocity gradient. -/
theorem khm_viscous_rms {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ℝ → E} {v : E} {r ν G U D : ℝ} (hr : 0 < r) (hν : 0 ≤ ν)
    (hd : HasDerivAt g v r) (hD : HasDerivAt (fun s => ‖g s‖ ^ 2) D r)
    (hu : ‖g r‖ ≤ U) (hg : ‖v‖^2 ≤ G) :
    |6 * ν * D / r| ≤ 12 * U * (Real.sqrt ν / r * Real.sqrt (ν * G)) := by
  have hd' : D = 2 * ⟪g r, v⟫_ℝ := hD.unique hd.norm_sq
  have hU := (norm_nonneg _).trans hu
  have hc := (abs_real_inner_le_norm (g r) v).trans
    (mul_le_mul hu (Real.le_sqrt_of_sq_le hg) (norm_nonneg _) hU)
  rw [hd', abs_div, abs_of_pos hr, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 * ν),
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 6 * ν * (2 * (U * Real.sqrt G)) / r :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) hr.le
    _ = _ := by
      rw [Real.sqrt_mul hν G]
      conv_lhs => rw [← Real.sq_sqrt hν]
      ring

/-- The normalized longitudinal third moment at moving separations.
Here νG is the dissipation rate, and e may be zero. -/
theorem khm_forced_four_fifths_limit
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν G R r : ℕ → ℝ) (A : ∀ n, KHMTrace H (ν n) (G n) (R n))
    (I : ∀ n, KHMIsotropy (A n)) (g : ℕ → ℝ → E) (v : ℕ → E)
    (U L e : ℝ) (hν : ∀ n, 0 ≤ ν n) (hr : ∀ n, r n ∈ Ioc 0 (R n))
    (hu : ∀ n s, s ∈ Icc 0 (R n) → ‖(A n).u s‖ ≤ U)
    (hf : ∀ n s, s ∈ Icc 0 (R n) → ‖(A n).force s‖ ≤ L * s)
    (hd : ∀ n, HasDerivAt (g n) (v n) (r n))
    (hD : ∀ n, HasDerivAt (fun s => ‖g n s‖ ^ 2) ((I n).D₂ (r n)) (r n))
    (hLong : ∀ n, ‖g n (r n)‖ ≤ U) (hgrad : ∀ n, ‖v n‖ ^ 2 ≤ G n)
    (hsep : Tendsto r atTop (𝓝 0))
    (hscale : Tendsto (fun n => Real.sqrt (ν n) / r n) atTop (𝓝 0))
    (he : Tendsto (fun n => ν n * G n) atTop (𝓝 e)) :
    Tendsto (fun n => (I n).S₃ (r n) / r n) atTop (𝓝 (-(4/5 : ℝ) * e)) := by
  have hvis : Tendsto (fun n => 6 * ν n * (I n).D₂ (r n) / r n) atTop (𝓝 0) := by
    have h := (hscale.mul he.sqrt).const_mul (12 * U)
    rw [zero_mul, mul_zero] at h
    refine squeeze_zero_norm (fun n => ?_) h
    rw [Real.norm_eq_abs]
    exact khm_viscous_rms (hr n).1 (hν n) (hd n) (hD n) (hLong n) (hgrad n)
  have hfor : Tendsto (fun n =>
      ((I n).S₃ (r n) - 6 * ν n * (I n).D₂ (r n)) / r n +
        (4/5 : ℝ) * (ν n * G n)) atTop (𝓝 0) := by
    have h := (hsep.const_mul (U * L)).div_const 4
    rw [mul_zero, zero_div] at h
    refine squeeze_zero_norm (fun n => ?_) h
    rw [Real.norm_eq_abs]
    exact khm_four_fifths_error (I n) U L (hu n) (hf n) (hr n)
  have h := (hfor.add hvis).sub (he.const_mul (4/5 : ℝ))
  rw [zero_add, zero_sub, ← neg_mul] at h
  apply h.congr'
  filter_upwards with n
  ring

end Coelestis.ContinuumMechanics
