import Coelestis.ParticlePhysics.FroissartEllipticKernel

/-!
# PP-21 · The elliptic Laplace kernel obeys the Legendre recurrence

The elliptic kernel used in the positive partial-wave tail bound satisfies
the Legendre initial conditions and three-term recurrence on the real
ellipse axis. The recurrence follows by integrating a total derivative
whose sine factor vanishes at the two endpoints. This identifies the kernel
with the normalized Legendre sequence wherever that sequence is defined by
the recurrence. The amplitude's partial-wave expansion on the ellipse and
the Pomeranchuk theorem remain separate.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.ParticlePhysics

/-- The first two Legendre values on the real ellipse axis. -/
theorem ellipticLegendreKernel_initial (a : ℝ) :
    ellipticLegendreKernel a 0 = 1 ∧ ellipticLegendreKernel a 1 = Real.cosh a := by
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  constructor
  · simp [ellipticLegendreKernel, hπ]
  · simp only [ellipticLegendreKernel, pow_one]
    have hCosh : IntervalIntegrable (fun _ : ℝ => Real.cosh a) volume 0 Real.pi :=
      continuous_const.intervalIntegrable _ _
    have hSinh : IntervalIntegrable (fun θ : ℝ => Real.sinh a * Real.cos θ) volume 0 Real.pi :=
      (continuous_const.fun_mul Real.continuous_cos).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hCosh hSinh]
    simp [intervalIntegral.integral_const_mul, integral_cos, hπ]

/-- The positive elliptic Laplace integral satisfies the Legendre recurrence. -/
theorem ellipticLegendreKernel_recurrence (a : ℝ) (n : ℕ) :
    ((n : ℝ) + 2) * ellipticLegendreKernel a (n + 2) =
      (2 * n + 3) * Real.cosh a * ellipticLegendreKernel a (n + 1) -
        ((n : ℝ) + 1) * ellipticLegendreKernel a n := by
  let c := Real.cosh a
  let s := Real.sinh a
  let f : ℝ → ℝ := fun θ => c + s * Real.cos θ
  let F : ℝ → ℝ := fun θ => s * (Real.sin θ * f θ ^ (n + 1))
  let p₂ : ℝ → ℝ := fun θ => ((n : ℝ) + 2) * f θ ^ (n + 2)
  let p₁ : ℝ → ℝ := fun θ => (2 * n + 3) * c * f θ ^ (n + 1)
  let p₀ : ℝ → ℝ := fun θ => ((n : ℝ) + 1) * f θ ^ n
  have hF (θ : ℝ) : HasDerivAt F (p₂ θ - p₁ θ + p₀ θ) θ := by
    have hf : HasDerivAt f (s * -Real.sin θ) θ := by
      simpa only [f, zero_add] using
        (hasDerivAt_const θ c).fun_add ((Real.hasDerivAt_cos θ).const_mul s)
    have h := ((Real.hasDerivAt_sin θ).mul (hf.pow (n + 1))).const_mul s
    convert h using 1
    simp only [p₂, p₁, p₀, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [show n + 2 = n + 1 + 1 by omega, pow_succ, pow_succ (f θ) n]
    dsimp [f]
    have hc : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq a
    have ht := Real.sin_sq_add_cos_sq θ
    linear_combination
      -((n : ℝ) + 1) * (c + s * Real.cos θ) ^ n * hc +
      ((n : ℝ) + 1) * (c + s * Real.cos θ) ^ n * s ^ 2 * ht
  have hC₂ : Continuous p₂ := by dsimp [p₂, f]; fun_prop
  have hC₁ : Continuous p₁ := by dsimp [p₁, f]; fun_prop
  have hC₀ : Continuous p₀ := by dsimp [p₀, f]; fun_prop
  have hInt : (∫ θ in 0..Real.pi, p₂ θ - p₁ θ + p₀ θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hF θ)
      (((hC₂.sub hC₁).add hC₀).intervalIntegrable _ _)]
    simp [F]
  have hSub : IntervalIntegrable (fun θ => p₂ θ - p₁ θ) volume 0 Real.pi :=
    (hC₂.fun_sub hC₁).intervalIntegrable _ _
  have h₀ : IntervalIntegrable p₀ volume 0 Real.pi := hC₀.intervalIntegrable _ _
  have h₁ : IntervalIntegrable p₁ volume 0 Real.pi := hC₁.intervalIntegrable _ _
  have h₂ : IntervalIntegrable p₂ volume 0 Real.pi := hC₂.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hSub h₀, intervalIntegral.integral_sub h₂ h₁] at hInt
  simp only [p₂, p₁, p₀, intervalIntegral.integral_const_mul] at hInt
  have hNorm := congrArg (fun r : ℝ => r / Real.pi) hInt
  dsimp [ellipticLegendreKernel, c, f, s] at hNorm ⊢
  linear_combination hNorm

end Coelestis.ParticlePhysics
