import Mathlib

/-!
# PP-23 · Lower bound for the elliptic partial-wave kernel

For nonnegative ellipse parameter α, restrict the Laplace angular
representation of the Legendre kernel at cosh α to the first third
of the angular interval. This gives a positive exponential-in-angular-
momentum lower bound. A bounded positive partial-wave sum at this
point forces a corresponding upper envelope on every coefficient.
Identifying a physical amplitude with that sum in a suitable ellipse
and bounding it uniformly in energy require further analyticity
arguments. The Pomeranchuk theorem is separate.
-/

open MeasureTheory Set
set_option autoImplicit false
namespace Coelestis.ParticlePhysics

/-- Laplace angular integral for the Legendre partial-wave kernel,
evaluated at a point of the real ellipse axis. -/
noncomputable def ellipticLegendreKernel (a : ℝ) (l : ℕ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.pi, (Real.cosh a + Real.sinh a * Real.cos θ) ^ l) / Real.pi

/-- A fixed subinterval gives a geometric lower bound for the positive kernel. -/
theorem elliptic_legendre_lower (a : ℝ) (ha : 0 ≤ a) (l : ℕ) :
    (Real.cosh a + Real.sinh a / 2) ^ l / 3 ≤ ellipticLegendreKernel a l := by
  let f : ℝ → ℝ := fun θ => (Real.cosh a + Real.sinh a * Real.cos θ) ^ l
  let c : ℝ := (Real.cosh a + Real.sinh a / 2) ^ l
  have hs := Real.sinh_nonneg_iff.2 ha
  have hbase (θ : ℝ) : 0 ≤ Real.cosh a + Real.sinh a * Real.cos θ := by
    have he : Real.cosh a - Real.sinh a = Real.exp (-a) := by
      rw [Real.cosh_eq, Real.sinh_eq]
      ring
    have hm := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hs
    linarith [Real.exp_pos (-a)]
  have hfcont : Continuous f := by dsimp [f]; fun_prop
  have hπ := Real.pi_pos
  have hshort : (∫ θ in (0 : ℝ)..Real.pi / 3, c) ≤ ∫ θ in (0 : ℝ)..Real.pi / 3, f θ := by
    apply intervalIntegral.integral_mono_on (by positivity)
      (continuous_const.intervalIntegrable _ _) (hfcont.intervalIntegrable _ _)
    intro θ hθ
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hθ.1
      (show Real.pi / 3 ≤ Real.pi by linarith) hθ.2
    rw [Real.cos_pi_div_three] at hcos
    dsimp [c, f]
    apply pow_le_pow_left₀ (by positivity [Real.cosh_pos a]) _ l
    linarith [mul_le_mul_of_nonneg_left hcos hs]
  have hfull : (∫ θ in (0 : ℝ)..Real.pi / 3, f θ) ≤ ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    apply intervalIntegral.integral_mono_interval le_rfl (by positivity) (by linarith)
    · exact Filter.Eventually.of_forall (fun θ => pow_nonneg (hbase θ) _)
    · exact hfcont.intervalIntegrable _ _
  have h := hshort.trans hfull
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  unfold ellipticLegendreKernel
  apply (le_div_iff₀ hπ).2
  change c / 3 * Real.pi ≤ ∫ θ in (0 : ℝ)..Real.pi, f θ
  calc
    c / 3 * Real.pi = Real.pi / 3 * c := by ring
    _ ≤ _ := h

/-- A cap on the positive elliptic sum bounds the individual coefficient. -/
theorem froissart_elliptic_coefficient (a M : ℝ) (ha : 0 ≤ a)
    (L : Finset ℕ) (A : ℕ → ℝ) (hA : ∀ l ∈ L, 0 ≤ A l)
    (hcap : (∑ l ∈ L, A l * ellipticLegendreKernel a l) ≤ M)
    (l : ℕ) (hl : l ∈ L) :
    A l ≤ 3 * M / (Real.cosh a + Real.sinh a / 2) ^ l := by
  have hs := Real.sinh_nonneg_iff.2 ha
  have hbase : 0 < Real.cosh a + Real.sinh a / 2 :=
    add_pos_of_pos_of_nonneg (Real.cosh_pos a) (by positivity)
  have hbound := mul_le_mul_of_nonneg_left (elliptic_legendre_lower a ha l) (hA l hl)
  have hterm : A l * ellipticLegendreKernel a l ≤
      ∑ n ∈ L, A n * ellipticLegendreKernel a n := by
    apply Finset.single_le_sum _ hl
    intro i hi
    exact mul_nonneg (hA i hi)
      ((div_nonneg (pow_nonneg hbase.le _) (by norm_num)).trans (elliptic_legendre_lower a ha i))
  apply (le_div_iff₀ (pow_pos hbase _)).2
  linarith [hbound.trans (hterm.trans hcap)]

end Coelestis.ParticlePhysics
