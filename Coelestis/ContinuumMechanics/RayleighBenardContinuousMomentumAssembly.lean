import Coelestis.ContinuumMechanics.RayleighBenardContinuousAssembly
import Coelestis.ContinuumMechanics.RayleighBenardSpatialMomentumAssembly

/-!
# FL-20 · Cartesian momentum of continuous horizontal modes

The continuous horizontal spectral multiplier solves the kinetic evolution
for the longitudinal velocity, transverse velocity and temperature.
Reconstruction in the two divergence-free velocity polarizations gives the
Cartesian momentum and temperature equations at each nonzero horizontal
wavevector. The pressure coefficient follows from the same projection,
with either sign of the vertical wave number. The physical-horizontal
coefficient trajectory has explicit Fourier representatives satisfying
these equations.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Matrix NNReal lp

namespace Coelestis.ContinuumMechanics

/-- Cartesian Fourier momentum, temperature, and pressure equations for a
kinetic modal trajectory at time `t`. The horizontal wave number is angular. -/
def RayleighContinuousCartesianModeAt (Pr Ra t : ℝ) (q : RayleighContinuousFrequency)
    (z : ℝ) (F : ℝ → RayleighContinuousFibre) : Prop :=
    let x := q.1 0
    let y := q.1 1
    let a := rayleighContinuousA q
    let l := rayleighLongitudinalPolarization x y z
    let r := rayleighTransversePolarization x y
    let A := fun τ => (F τ).1 0
    let B := fun τ => (F τ).2
    let T := fun τ => (F τ).1 1
    let U := fun τ => (l.1 : ℂ) * A τ + (r.1 : ℂ) * B τ
    let V := fun τ => (l.2.1 : ℂ) * A τ + (r.2.1 : ℂ) * B τ
    let W := fun τ => (l.2.2 : ℂ) * A τ
    let P := (((-(Pr * Ra * z / a) : ℝ) : ℂ) * Complex.I) * T t
    (x : ℂ) * U t + (y : ℂ) * V t + (z : ℂ) * W t = 0 ∧
    HasDerivAt U (-(Complex.I * (x : ℂ)) * P - ((Pr * a : ℝ) : ℂ) * U t) t ∧
    HasDerivAt V (-(Complex.I * (y : ℂ)) * P - ((Pr * a : ℝ) : ℂ) * V t) t ∧
    HasDerivAt W (-(Complex.I * (z : ℂ)) * P - ((Pr * a : ℝ) : ℂ) * W t +
      ((Pr * Ra : ℝ) : ℂ) * T t) t ∧
    HasDerivAt T (W t - (a : ℂ) * T t) t ∧
    (-(a : ℂ)) * P = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T t

/-- Convert the derived continuous-frequency multiplier into the Cartesian
Fourier momentum, temperature and pressure equations at each nonzero planar
wavevector, for either sign of the vertical wave number. -/
theorem rayleigh_continuous_momentum_mode (Pr Ra t : ℝ) (q : RayleighContinuousFrequency)
    (z : ℝ) (hz : z ^ 2 = (((q.2 : ℝ) + 1) * Real.pi) ^ 2)
    (hξ : q.1 ≠ 0) (f : RayleighContinuousFibre) :
    RayleighContinuousCartesianModeAt Pr Ra t q z
      (fun τ => rayleighContinuousMultiplier Pr Ra τ q f) := by
  let x := q.1 0
  let y := q.1 1
  let a := rayleighContinuousA q
  let F (τ : ℝ) := rayleighContinuousMultiplier Pr Ra τ q f
  let A (τ : ℝ) := (F τ).1 0
  let B (τ : ℝ) := (F τ).2
  let T (τ : ℝ) := (F τ).1 1
  have hk : ‖q.1‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [x, y, Real.norm_eq_abs, sq_abs]
  have hXY : 0 < x ^ 2 + y ^ 2 := Real.sqrt_pos.mp (hk ▸ norm_pos_iff.mpr hξ)
  have hDiff := rayleigh_continuous_longitudinal_deriv Pr Ra t q f
  have hCoord (i : Fin 2) : HasDerivAt (fun τ : ℝ => (F τ).1 i)
      ((rayleighContinuousGenerator Pr Ra q).mulVec (F t).1 i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i).hasFDerivAt.comp_hasDerivAt t hDiff
  have ha : a = ‖q.1‖ ^ 2 + z ^ 2 := by simp [a, rayleighContinuousA, hz]
  have ha' : a = x ^ 2 + y ^ 2 + z ^ 2 := by rw [ha, hk, Real.sq_sqrt hXY.le]
  have hA : HasDerivAt A (((-(Pr * a) : ℝ) : ℂ) * A t +
      ((Pr * Ra * rayleighContinuousS q : ℝ) : ℂ) * T t) t := by
    simpa [A, T, a, rayleighContinuousGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      using hCoord 0
  have hT : HasDerivAt T ((rayleighContinuousS q : ℂ) * A t - (a : ℂ) * T t) t := by
    simpa [A, T, a, rayleighContinuousGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg] using hCoord 1
  have hB : HasDerivAt B (((-(Pr * a) : ℝ) : ℂ) * B t) t := by
    have he : HasDerivAt (fun τ : ℝ => Real.exp (-(Pr * a) * τ))
        (Real.exp (-(Pr * a) * t) * -(Pr * a)) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-(Pr * a))).exp
    refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t he).mul_const f.2).congr_deriv ?_
    dsimp [B, F, rayleighContinuousMultiplier, a]
    push_cast
    ring
  have hAS : rayleighContinuousS q = Real.sqrt (x ^ 2 + y ^ 2) /
      Real.sqrt ((Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 + z ^ 2) := by
    change ‖q.1‖ / Real.sqrt a = _
    rw [ha, hk]
  rw [hAS, ha, hk] at hA hT
  rw [ha'] at hB
  change rayleighContinuousA q = q.1 0 ^ 2 + q.1 1 ^ 2 + z ^ 2 at ha'
  unfold RayleighContinuousCartesianModeAt
  dsimp only
  rw [ha']
  refine ⟨?_, rayleigh_benard_spatial_momentum_mode x y z Pr Ra hXY A B T t hA hB hT⟩
  let l := rayleighLongitudinalPolarization x y z
  let r := rayleighTransversePolarization x y
  obtain ⟨hL, hR, _⟩ := rayleigh_benard_solenoidal_polarizations x y z hXY
  have hLComplex : (x : ℂ) * (l.1 : ℂ) + (y : ℂ) * (l.2.1 : ℂ) + (z : ℂ) * (l.2.2 : ℂ) = 0 :=
    by exact_mod_cast hL
  have hRComplex : (x : ℂ) * (r.1 : ℂ) + (y : ℂ) * (r.2.1 : ℂ) = 0 := by
    change x * r.1 + y * r.2.1 + z * 0 = 0 at hR
    simp only [mul_zero, add_zero] at hR
    exact_mod_cast hR
  change (x : ℂ) * ((l.1 : ℂ) * A t + (r.1 : ℂ) * B t) +
    (y : ℂ) * ((l.2.1 : ℂ) * A t + (r.2.1 : ℂ) * B t) + (z : ℂ) * ((l.2.2 : ℂ) * A t) = 0
  linear_combination A t * hLComplex + B t * hRComplex

/-- For arbitrary horizontal physical data in the positive vertical coefficient
Hilbert spaces, the continuous trajectory has modal representatives satisfying
the Cartesian momentum and pressure equations. The representatives share one
initial Fourier coefficient field and give the trajectory at each time. -/
theorem rayleigh_continuous_positive_physical_momentum (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (u₀ : Fin 3 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2) :
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    ∃ (u : ℝ≥0 → Fin 3 → H) (F : RayleighContinuousFrequency → ℝ → RayleighContinuousFibre),
      Continuous u ∧ u 0 = u₀ ∧
      (∀ t : ℝ≥0, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency), ∀ (n : ℕ) (i : Fin 3),
        Fourier (u t i) ξ n = rayleighPositiveUnpack (F (ξ, n) t) i) ∧
      ∀ (q : RayleighContinuousFrequency) (t z : ℝ), q.1 ≠ 0 →
        z ^ 2 = (((q.2 : ℝ) + 1) * Real.pi) ^ 2 →
        RayleighContinuousCartesianModeAt Pr Ra t ((2 * Real.pi) • q.1, q.2) z (F q) := by
  let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  let init (q : RayleighContinuousFrequency) :=
    rayleighPositivePack (fun j => Fourier (u₀ j) q.1 q.2)
  let F (q : RayleighContinuousFrequency) (t : ℝ) :=
    rayleighContinuousMultiplier Pr Ra t ((2 * Real.pi) • q.1, q.2) (init q)
  obtain ⟨u, hU, hInit, hEvolve⟩ := rayleigh_continuous_positive_coefficients_unpacked Pr Ra hPr u₀
  refine ⟨u, F, hU, hInit, hEvolve, ?_⟩
  intro q t z hξ hz
  have hScale : (2 * Real.pi) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  exact rayleigh_continuous_momentum_mode Pr Ra t ((2 * Real.pi) • q.1, q.2)
    z hz (smul_ne_zero hScale hξ) (init q)

end Coelestis.ContinuumMechanics
