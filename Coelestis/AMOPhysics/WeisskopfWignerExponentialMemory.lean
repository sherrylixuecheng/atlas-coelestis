import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# AM-07 · A Markov error bound for one exponential memory kernel

A real rotating-frame amplitude c decays through a lag variable z,
with c' = −γ z, z' = λ(c − z), c(0) = 1 and z(0) = 0. The lag is
the causal convolution with λ exp(−λt). The quadratic energy
c² + (γ/λ)z² decreases and bounds c, so scalar comparison bounds the
lag. The shifted amplitude c − (γ/λ)z satisfies a forced Markov
equation with a small bounded forcing. Every supplied differentiable
trajectory thus stays within 2γ/λ of exp(−γt) on the interval considered.
The exponential memory shape, resonant real amplitude and existence
of the trajectory are inputs. No claim about deriving a general
continuum mode kernel is made.
-/

set_option autoImplicit false

open Set

namespace Coelestis.AMOPhysics

private theorem exponential_memory_upper_comparison (a L T : ℝ) (u d : ℝ → ℝ)
    (hu : ∀ s ∈ Icc 0 T, HasDerivAt u (d s) s)
    (hRate : ∀ s ∈ Icc 0 T, d s ≤ a * (L - u s)) (hInit : u 0 ≤ L)
    (t : ℝ) (ht : t ∈ Icc 0 T) : u t ≤ L := by
  let F (s : ℝ) := Real.exp (a * s) * (u s - L)
  have hD (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt F (Real.exp (a * s) * (a * (u s - L) + d s)) s := by
    have hExp := ((hasDerivAt_id' s).const_mul a).exp
    apply (hExp.mul ((hu s hs).sub_const L)).congr_deriv
    simp only [mul_one]
    ring
  have hAnti : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun s hs => (hD s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hD s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hD s (interior_subset hs)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith only [hRate s (interior_subset hs)])
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h := hAnti h0 ht ht.1
  have hEnd : Real.exp (a * t) * (u t - L) ≤ 0 :=
    h.trans (by simpa [F] using sub_nonpos.mpr hInit)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hEnd (Real.exp_pos _))

private theorem exponential_memory_forced_bound (a L T : ℝ) (u f : ℝ → ℝ)
    (hL : 0 ≤ L) (hu : ∀ s ∈ Icc 0 T, HasDerivAt u (f s - a * u s) s)
    (hForce : ∀ s ∈ Icc 0 T, |f s| ≤ a * L) (hInit : u 0 = 0)
    (t : ℝ) (ht : t ∈ Icc 0 T) : |u t| ≤ L := by
  apply abs_le.mpr
  constructor
  · have h := exponential_memory_upper_comparison a L T (fun s => -u s)
      (fun s => -(f s - a * u s)) (fun s hs => (hu s hs).neg)
      (fun s hs => by
        have hh := (abs_le.mp (hForce s hs)).1
        linarith only [hh]) (by simpa [hInit] using hL) t ht
    linarith only [h]
  · exact exponential_memory_upper_comparison a L T u (fun s => f s - a * u s) hu
      (fun s hs => by
        have hh := (abs_le.mp (hForce s hs)).2
        linarith only [hh]) (by simpa [hInit] using hL) t ht

/-- The auxiliary lag is precisely convolution with the normalized causal
exponential kernel, conditional on the supplied differentiable trajectory. -/
theorem weisskopfWigner_exponential_memory_lag (rate T : ℝ) (c z : ℝ → ℝ)
    (hc : ContinuousOn c (Icc 0 T))
    (hz : ∀ s ∈ Icc 0 T, HasDerivAt z (rate * (c s - z s)) s)
    (hz0 : z 0 = 0) (t : ℝ) (ht : t ∈ Icc 0 T) :
    z t = ∫ s in (0 : ℝ)..t, rate * Real.exp (-rate * (t - s)) * c s := by
  have hu (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) t) : s ∈ Icc (0 : ℝ) T := by
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hD (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) t) :
      HasDerivAt (fun r => Real.exp (rate * r) * z r) (rate * Real.exp (rate * s) * c s) s := by
    apply ((((hasDerivAt_id' s).const_mul rate).exp).mul (hz s (hu s hs))).congr_deriv
    simp only [mul_one]
    ring
  have hCont : Continuous (fun s : ℝ => rate * Real.exp (rate * s)) := by fun_prop
  have hInt : IntervalIntegrable (fun s : ℝ => rate * Real.exp (rate * s) * c s)
      MeasureTheory.volume 0 t :=
    (hCont.continuousOn.mul (hc.mono hu)).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hInt
  simp only [hz0, mul_zero, sub_zero] at hFTC
  have hField : (fun s : ℝ => rate * Real.exp (-rate * (t - s)) * c s) =
      fun s => Real.exp (-(rate * t)) * (rate * Real.exp (rate * s) * c s) := by
    funext s
    rw [show -rate * (t - s) = -(rate * t) + rate * s by ring, Real.exp_add]
    ring
  rw [hField, intervalIntegral.integral_const_mul, hFTC, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]

/-- The compression of an exponential kernel gives a uniform error bound
on the specified time interval for its real amplitude and the Markov amplitude. -/
theorem weisskopfWigner_exponential_memory_markov_error (γ rate T : ℝ) (c z : ℝ → ℝ)
    (hγ : 0 < γ) (hRate : 0 < rate)
    (hc : ∀ s ∈ Icc 0 T, HasDerivAt c (-γ * z s) s)
    (hz : ∀ s ∈ Icc 0 T, HasDerivAt z (rate * (c s - z s)) s)
    (hc0 : c 0 = 1) (hz0 : z 0 = 0) (t : ℝ) (ht : t ∈ Icc 0 T) :
    |c t - Real.exp (-γ * t)| ≤ 2 * γ / rate := by
  let M := γ / rate
  have hM : 0 ≤ M := (div_pos hγ hRate).le
  let E (s : ℝ) := c s ^ 2 + M * z s ^ 2
  have hEnergyDeriv (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt E (-2 * γ * z s ^ 2) s := by
    apply (((hc s hs).fun_pow 2).add (((hz s hs).fun_pow 2).const_mul M)).congr_deriv
    norm_num [M]
    field_simp [hRate.ne'] <;> ring
  have hEnergy : AntitoneOn E (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun s hs => (hEnergyDeriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hEnergyDeriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hEnergyDeriv s (interior_subset hs)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hγ.le) (sq_nonneg _)
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hC (s : ℝ) (hs : s ∈ Icc 0 T) : |c s| ≤ 1 := by
    have he := hEnergy h0 hs hs.1
    have hsq : c s ^ 2 ≤ 1 := by
      calc
        _ ≤ E s := le_add_of_nonneg_right (mul_nonneg hM (sq_nonneg _))
        _ ≤ _ := by simpa [E, hc0, hz0] using he
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).1 (by simpa only [sq_abs, one_pow] using hsq)
  have hZ (s : ℝ) (hs : s ∈ Icc 0 T) : |z s| ≤ 1 := by
    apply exponential_memory_forced_bound rate 1 T z (fun r => rate * c r) (by norm_num)
    · intro r hr
      exact (hz r hr).congr_deriv (by ring)
    · intro r hr
      rw [abs_mul, abs_of_pos hRate, mul_one]
      exact mul_le_of_le_one_right hRate.le (hC r hr)
    · exact hz0
    · exact hs
  let r (s : ℝ) := c s - M * z s - Real.exp (-γ * s)
  have hR (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt r (-(γ * M) * z s - γ * r s) s := by
    have hExp := ((hasDerivAt_id' s).const_mul (-γ)).exp
    apply (((hc s hs).sub ((hz s hs).const_mul M)).sub hExp).congr_deriv
    dsimp only [r, M]
    field_simp [hRate.ne'] <;> ring
  have hRbound : |r t| ≤ M := by
    apply exponential_memory_forced_bound γ M T r (fun s => -(γ * M) * z s) hM hR
    · intro s hs
      rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hγ.le hM)]
      exact mul_le_of_le_one_right (mul_nonneg hγ.le hM) (hZ s hs)
    · simp [r, hc0, hz0]
    · exact ht
  calc
    _ = |r t + M * z t| := by unfold r; congr 1; ring
    _ ≤ |r t| + |M * z t| := abs_add_le _ _
    _ ≤ M + M := by
      rw [abs_mul, abs_of_nonneg hM]
      exact add_le_add hRbound (mul_le_of_le_one_right hM (hZ t ht))
    _ = _ := by unfold M; ring

end Coelestis.AMOPhysics
