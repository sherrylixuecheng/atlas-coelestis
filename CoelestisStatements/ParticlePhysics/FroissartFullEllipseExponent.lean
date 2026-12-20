import CoelestisStatements.ParticlePhysics.FroissartEllipticKernel

/-!
# PP-23 · Full exponential rate of the positive ellipse kernel

Near the maximum at the angular origin, the angular base differs from
exp(a) by at most a quadratic error. Restrict the angular integral to
the interval of width 1/√(l+1), and use Bernoulli's inequality to retain
a fixed fraction of exp(a l). This gives a partial-wave envelope with
the full ellipse exponent and an explicit square-root prefactor.
Positivity and a cap on the ellipse-axis expansion are assumed. The
analytic continuation of a scattering amplitude, optimal cross-section
coefficient and the Pomeranchuk limit still require separate arguments.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.ParticlePhysics

/-- The positive ellipse kernel has the full exponential lower rate. -/
theorem elliptic_legendre_full_exponent (a : ℝ) (ha : 0 ≤ a) (l : ℕ) :
    Real.exp (a * l) / (2 * Real.pi * Real.sqrt ((l : ℝ) + 1)) ≤
      ellipticLegendreKernel a l := by
  let r := Real.sqrt ((l : ℝ) + 1)
  let f : ℝ → ℝ := fun θ => (Real.cosh a + Real.sinh a * Real.cos θ) ^ l
  have hl : 0 ≤ (l : ℝ) := by positivity
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrSq : r ^ 2 = (l : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hrOne : 1 ≤ r := by
    by_contra! h
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h.le)]
  have hd : r⁻¹ ≤ Real.pi :=
    ((inv_le_one₀ hr).2 hrOne).trans (by linarith [Real.pi_gt_three])
  have hs := Real.sinh_nonneg_iff.2 ha
  have he : Real.cosh a + Real.sinh a = Real.exp a := by
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  have hsExp : Real.sinh a ≤ Real.exp a := by
    linarith [Real.cosh_pos a]
  have hBase (θ : ℝ) : 0 ≤ Real.cosh a + Real.sinh a * Real.cos θ := by
    have hsub : Real.cosh a - Real.sinh a = Real.exp (-a) := by
      rw [Real.cosh_eq, Real.sinh_eq]
      ring
    linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hs, Real.exp_pos (-a)]
  have hLocal (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) r⁻¹) :
      Real.exp (a * l) / 2 ≤ f θ := by
    let x := θ ^ 2 / 2
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have htr : θ * r ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hθ.2 hr.le
      rwa [inv_mul_cancel₀ hr.ne'] at h
    have htr0 : 0 ≤ θ * r := mul_nonneg hθ.1 hr.le
    have hsquare := pow_le_pow_left₀ htr0 htr 2
    rw [mul_pow, hrSq, one_pow] at hsquare
    have hxmul : (l : ℝ) * x ≤ 1 / 2 := by
      dsimp [x]
      nlinarith [sq_nonneg θ]
    have hxhalf : x ≤ 1 / 2 := by
      dsimp [x]
      nlinarith [mul_nonneg hl (sq_nonneg θ)]
    have hBern : 1 / 2 ≤ (1 - x) ^ l := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by linarith) l
      have hbase : (1 + -x : ℝ) = 1 - x := by ring
      rw [hbase] at h
      nlinarith
    have hLower : Real.exp a * (1 - x) ≤ Real.cosh a + Real.sinh a * Real.cos θ := by
      have hcos := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := θ)) hs
      have hprod := mul_le_mul_of_nonneg_right hsExp hx
      change Real.sinh a * (1 - x) ≤ _ at hcos
      nlinarith
    have hp := pow_le_pow_left₀
      (mul_nonneg (Real.exp_pos a).le (show 0 ≤ 1 - x by linarith)) hLower l
    have hExpPow : (Real.exp a) ^ l = Real.exp (a * l) := by
      rw [← Real.exp_nat_mul, mul_comm]
    rw [mul_pow, hExpPow] at hp
    exact (by linarith [mul_le_mul_of_nonneg_left hBern (Real.exp_pos (a * l)).le] :
      Real.exp (a * l) / 2 ≤ Real.exp (a * l) * (1 - x) ^ l) |>.trans hp
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hShort : (∫ θ in (0 : ℝ)..r⁻¹, Real.exp (a * l) / 2) ≤
      ∫ θ in (0 : ℝ)..r⁻¹, f θ :=
    intervalIntegral.integral_mono_on (inv_nonneg.mpr hr.le)
      (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _) hLocal
  have hFull : (∫ θ in (0 : ℝ)..r⁻¹, f θ) ≤ ∫ θ in (0 : ℝ)..Real.pi, f θ :=
    intervalIntegral.integral_mono_interval le_rfl (inv_nonneg.mpr hr.le) hd
      (Filter.Eventually.of_forall fun θ => pow_nonneg (hBase θ) _) (hf.intervalIntegrable _ _)
  have h := hShort.trans hFull
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  unfold ellipticLegendreKernel
  apply (le_div_iff₀ Real.pi_pos).2
  change Real.exp (a * l) / (2 * Real.pi * r) * Real.pi ≤ ∫ θ in 0..Real.pi, f θ
  calc
    _ = r⁻¹ * (Real.exp (a * l) / 2) := by field_simp [Real.pi_pos.ne', hr.ne'] <;> ring
    _ ≤ _ := h

/-- A bounded positive ellipse sum gives an exponential coefficient estimate
with exponent a and prefactor proportional to √(l+1). -/
theorem froissart_ellipse_full_exponent (a M : ℝ) (ha : 0 ≤ a)
    (L : Finset ℕ) (A : ℕ → ℝ) (hA : ∀ l ∈ L, 0 ≤ A l)
    (hCap : (∑ l ∈ L, A l * ellipticLegendreKernel a l) ≤ M)
    (l : ℕ) (hl : l ∈ L) :
    A l ≤ (2 * Real.pi * Real.sqrt ((l : ℝ) + 1)) * M * Real.exp (-(a * l)) := by
  let D := 2 * Real.pi * Real.sqrt ((l : ℝ) + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hTerm : A l * ellipticLegendreKernel a l ≤
      ∑ n ∈ L, A n * ellipticLegendreKernel a n := by
    apply Finset.single_le_sum _ hl
    intro n hn
    exact mul_nonneg (hA n hn) ((by positivity :
      0 ≤ Real.exp (a * n) / (2 * Real.pi * Real.sqrt ((n : ℝ) + 1))).trans
        (elliptic_legendre_full_exponent a ha n))
  have h := (mul_le_mul_of_nonneg_left (elliptic_legendre_full_exponent a ha l)
    (hA l hl)).trans (hTerm.trans hCap)
  change A l * (Real.exp (a * l) / D) ≤ M at h
  rw [← mul_div_assoc] at h
  have h' := (div_le_iff₀ hD).1 h
  rw [Real.exp_neg]
  change A l ≤ D * M * (Real.exp (a * l))⁻¹
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).2
  simpa only [mul_comm M D] using h'

end Coelestis.ParticlePhysics
