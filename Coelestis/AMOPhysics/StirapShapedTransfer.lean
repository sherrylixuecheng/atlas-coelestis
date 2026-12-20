import Mathlib
import Coelestis.AMOPhysics.StirapDetunedTransfer

/-!
# AM-20 · Resonant STIRAP for shaped pulses

On normalized time [0,1] let half the pump and Stokes Rabi frequencies
be A Ω sin θ and A Ω cos θ. At zero detuning the amplitudes (x, −i c, y)
satisfy the real equations below. The angle runs from zero to π/2.
Write θ' = r Ω with r differentiable and |r'| ≤ K. The derivative of
A (x cos θ − y sin θ) + r c is exactly r' c. Norm conservation and
the mean value estimate therefore control transfer uniformly as A grows.
This argument requires a regular ratio, not a uniform sweep or constant gap.
It assumes a solution and does not treat one-photon detuning or losses.
-/

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace Coelestis.AMOPhysics

/-- Bare-state population estimate, including the intermediate-state amplitude. -/
theorem stirap_shaped_transfer {A K : ℝ} (hA : 0 < A)
    (Ω θ r dr x c y : ℝ → ℝ)
    (hθ : ∀ t ∈ Icc 0 1, HasDerivAt θ (r t * Ω t) t)
    (hr : ∀ t ∈ Icc 0 1, HasDerivAt r (dr t) t)
    (hK : ∀ t ∈ Icc 0 1, |dr t| ≤ K)
    (hx : ∀ t ∈ Icc 0 1, HasDerivAt x (-A * Ω t * Real.sin (θ t) * c t) t)
    (hc : ∀ t ∈ Icc 0 1, HasDerivAt c
      (A * Ω t * (Real.sin (θ t) * x t + Real.cos (θ t) * y t)) t)
    (hy : ∀ t ∈ Icc 0 1, HasDerivAt y (-A * Ω t * Real.cos (θ t) * c t) t)
    (h0 : θ 0 = 0) (h1 : θ 1 = Real.pi / 2)
    (hx0 : x 0 = 1) (hc0 : c 0 = 0) (hy0 : y 0 = 0) :
    0 ≤ 1 - y 1 ^ 2 ∧ 1 - y 1 ^ 2 ≤ 2 * (K + |r 1|) / A := by
  let N := fun t => x t ^ 2 + c t ^ 2 + y t ^ 2
  have dN (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt N 0 t := by
    apply ((((hx t ht).pow 2).add ((hc t ht).pow 2)).add ((hy t ht).pow 2)).congr_deriv
    ring
  have norm (t : ℝ) (ht : t ∈ Icc 0 1) : x t ^ 2 + c t ^ 2 + y t ^ 2 = 1 := by
    have h := constant_of_has_deriv_right_zero (f := N) (a := 0) (b := 1)
      (fun s hs => (dN s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dN s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) t ht
    simpa [N, hx0, hc0, hy0] using h
  have cb (t : ℝ) (ht : t ∈ Icc 0 1) : |c t| ≤ 1 := by
    nlinarith [norm t ht, sq_abs (c t), sq_nonneg (x t), sq_nonneg (y t)]
  let F := fun t => A * (x t * Real.cos (θ t) - y t * Real.sin (θ t)) + r t * c t
  have dF (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt F (dr t * c t) t := by
    apply (((((hx t ht).mul (hθ t ht).cos).sub
      ((hy t ht).mul (hθ t ht).sin)).const_mul A).add ((hr t ht).mul (hc t ht))).congr_deriv
    ring
  have one : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have diff := norm_image_sub_le_of_norm_deriv_right_le_segment (f := F)
    (f' := fun t => dr t * c t) (C := K) (a := 0) (b := 1)
    (fun t ht => (dF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dF t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (cb t ⟨ht.1, ht.2.le⟩)).trans
        (hK t ⟨ht.1, ht.2.le⟩)) 1 one
  have e : A * (1 + y 1) ≤ K + |r 1| := by
    rw [Real.norm_eq_abs, sub_zero, mul_one] at diff
    have lo := (abs_le.mp diff).1
    simp only [F, h0, h1, hx0, hc0, hy0, Real.sin_zero, Real.cos_zero,
      Real.sin_pi_div_two, Real.cos_pi_div_two] at lo
    have hr1 : r 1 * c 1 ≤ |r 1| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (cb 1 one)
    linarith
  constructor
  · nlinarith [norm 1 one, sq_nonneg (x 1), sq_nonneg (c 1)]
  · rw [le_div_iff₀ hA]
    nlinarith [mul_nonneg hA.le (sq_nonneg (1 + y 1))]

/-- Increasing the common pulse scale gives unit transfer for fixed pulse shape. -/
theorem stirap_shaped_limit {K : ℝ} (A : ℕ → ℝ) (ha : ∀ n, 0 < A n)
    (hlim : Tendsto A atTop atTop) (Ω θ r dr : ℝ → ℝ) (x c y : ℕ → ℝ → ℝ)
    (hθ : ∀ t ∈ Icc 0 1, HasDerivAt θ (r t * Ω t) t)
    (hr : ∀ t ∈ Icc 0 1, HasDerivAt r (dr t) t)
    (hK : ∀ t ∈ Icc 0 1, |dr t| ≤ K)
    (hx : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (x n) (-A n * Ω t * Real.sin (θ t) * c n t) t)
    (hc : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (c n)
      (A n * Ω t * (Real.sin (θ t) * x n t + Real.cos (θ t) * y n t)) t)
    (hy : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (y n) (-A n * Ω t * Real.cos (θ t) * c n t) t)
    (h0 : θ 0 = 0) (h1 : θ 1 = Real.pi / 2)
    (hx0 : ∀ n, x n 0 = 1) (hc0 : ∀ n, c n 0 = 0) (hy0 : ∀ n, y n 0 = 0) :
    Tendsto (fun n => y n 1 ^ 2) atTop (𝓝 1) := by
  have bound (n : ℕ) := stirap_shaped_transfer (ha n) Ω θ r dr (x n) (c n) (y n)
    hθ hr hK (hx n) (hc n) (hy n) h0 h1 (hx0 n) (hc0 n) (hy0 n)
  have h : Tendsto (fun n => 1 - y n 1 ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hlim) (fun n => (bound n).1) (fun n => (bound n).2)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- Combining corollary (AM-20.3): with a regular one-photon detuning, the bare
target-state population at the end of the pulse pair, written as
|−sin θ(1) d(1) + cos θ(1) b(1)|² in the dark and bright amplitudes, tends to one
as the common pulse scale A grows at fixed pulse shape and detuning profile. -/
theorem stirap_detuned_target_limit {K L : ℝ} (A : ℕ → ℝ) (hA : ∀ n, 0 < A n)
    (hlim : Tendsto A atTop atTop)
    (Ω θ r s Δ dr ds : ℝ → ℝ) (dR dI bR bI cR cI : ℕ → ℝ → ℝ)
    (hθ : ∀ t ∈ Icc 0 1, HasDerivAt θ (r t * Ω t) t)
    (hr : ∀ t ∈ Icc 0 1, HasDerivAt r (dr t) t)
    (hs : ∀ t ∈ Icc 0 1, HasDerivAt s (ds t) t)
    (hratio : ∀ t ∈ Icc 0 1, s t * Ω t = r t * Δ t)
    (hK : ∀ t ∈ Icc 0 1, |dr t| ≤ K)
    (hL : ∀ t ∈ Icc 0 1, |ds t| + |s t * (r t * Ω t)| ≤ L)
    (hdR : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (dR n) (-(r t * Ω t) * bR n t) t)
    (hdI : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (dI n) (-(r t * Ω t) * bI n t) t)
    (hbR : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (bR n) (r t * Ω t * dR n t - A n * Ω t * cR n t) t)
    (hbI : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (bI n) (r t * Ω t * dI n t - A n * Ω t * cI n t) t)
    (hcR : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (cR n) (A n * Ω t * bR n t + Δ t * cI n t) t)
    (hcI : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (cI n) (A n * Ω t * bI n t - Δ t * cR n t) t)
    (hθ0 : θ 0 = 0) (hθ1 : θ 1 = Real.pi / 2)
    (hdR0 : ∀ n, dR n 0 = 1) (hdI0 : ∀ n, dI n 0 = 0)
    (hbR0 : ∀ n, bR n 0 = 0) (hbI0 : ∀ n, bI n 0 = 0) (hcR0 : ∀ n, cR n 0 = 0) (hcI0 : ∀ n, cI n 0 = 0) :
    Tendsto (fun n => (-Real.sin (θ 1) * dR n 1 + Real.cos (θ 1) * bR n 1) ^ 2 +
      (-Real.sin (θ 1) * dI n 1 + Real.cos (θ 1) * bI n 1) ^ 2) atTop (𝓝 1) := by
  have h := stirap_detuned_limit A hA hlim Ω θ r s Δ dr ds dR dI bR bI cR cI hθ hr hs hratio
    hK hL hdR hdI hbR hbI hcR hcI hθ0 hθ1 hdR0 hdI0 hbR0 hbI0 hcR0 hcI0
  simp only [hθ1, Real.sin_pi_div_two, Real.cos_pi_div_two, neg_mul, one_mul,
    zero_mul, add_zero, even_two.neg_pow]
  exact h

theorem stirap_shaped_transfer_error_nonneg {A K : ℝ} (hA : 0 < A) (hK : 0 ≤ K)
    (y : ℝ) : 0 ≤ K / A + y ^ 2 := by
  positivity

end Coelestis.AMOPhysics
