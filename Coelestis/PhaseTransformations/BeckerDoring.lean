import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# PT-06 · Becker–Döring nucleation: critical cluster, barrier and Zeldovich factor (proof)

Proofs of the statements in `CoelestisStatements/PhaseTransformations/BeckerDoring.lean`, under
the same names. Catalogue id PT-06.

**Proof sketch.** On `n > 0`, `ΔG(n) = −nΔμ + σn^{2/3}` has derivative `−Δμ + (2/3)σn^{−1/3}` and
second derivative `−(2/9)σn^{−4/3}` (`Real.hasDerivAt_rpow_const`). Writing `t = n^{1/3}`, so that
`n = t³`, the first derivative vanishes exactly when `t = 2σ/(3Δμ)`, i.e. `n = n* = (2σ/(3Δμ))³`
by injectivity of the cube on positives. With `c = 2σ/(3Δμ)`, `n*^{2/3} = c²` and
`n*^{−4/3} = c^{−4}`, which give `ΔG(n*) = 4σ³/(27Δμ²)` and `ΔG″(n*) = −9Δμ⁴/(8σ³) < 0`; the
first derivative agrees with its closed form on the neighbourhood `n > 0` of `n*`, so the second
derivative of `ΔG` at `n*` is that of the closed form. The Gaussian integral
`∫ exp(c(n − n₀)²/(2kT)) dn` is translated to `n₀ = 0` (`integral_sub_right_eq_self`) and equals
`√(π/b)` with `b = −c/(2kT)` (`integral_gaussian`), which is `(√(−c/(2πkT)))⁻¹`. The identity
`Z = √(ΔG*/(3πkT n*²))` is a rearrangement of `−ΔG″(n*) = 9Δμ⁴/(8σ³)`.
-/

namespace Coelestis.PhaseTransformations

open Real MeasureTheory

/-- Free energy of formation of a cluster of `n` molecules, with chemical-potential gain `Δμ`
per molecule and surface coefficient `σ` (surface energy `σn^{2/3}`): `−nΔμ + σn^{2/3}`. -/
noncomputable def clusterFreeEnergy (σ Δμ n : ℝ) : ℝ :=
  -(n * Δμ) + σ * n ^ ((2 : ℝ) / 3)

/-- Critical cluster size `n* = (2σ/(3Δμ))³`. -/
noncomputable def clusterCriticalSize (σ Δμ : ℝ) : ℝ := (2 * σ / (3 * Δμ)) ^ 3

/-- Cluster nucleation barrier `ΔG* = 4σ³/(27Δμ²)`. -/
noncomputable def clusterBarrier (σ Δμ : ℝ) : ℝ := 4 * σ ^ 3 / (27 * Δμ ^ 2)

/-- Zeldovich factor `Z = √(−c/(2πkT))` for curvature `c = ΔG″(n*)` of the free energy at the
critical size and thermal energy `kT`. -/
noncomputable def zeldovichFactor (c kT : ℝ) : ℝ := √(-c / (2 * π * kT))

/-- Becker–Döring steady-state nucleation rate `J = Zβ*N exp(−ΔG*/kT)`, with Zeldovich factor
`Z`, attachment rate `β*` at the critical size, number density `N` of nucleation sites, barrier
`ΔG*` and thermal energy `kT`. This is a definition, not derived here. -/
noncomputable def beckerDoringRate (Z β N ΔGstar kT : ℝ) : ℝ := Z * β * N * exp (-ΔGstar / kT)

/-- Closed form of the first derivative of `ΔG` on `n > 0`. -/
private noncomputable def clusterFreeEnergyDeriv (σ Δμ n : ℝ) : ℝ :=
  -Δμ + σ * ((2 : ℝ) / 3 * n ^ ((2 : ℝ) / 3 - 1))

private theorem hasDerivAt_clusterFreeEnergy (σ Δμ : ℝ) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (clusterFreeEnergy σ Δμ) (clusterFreeEnergyDeriv σ Δμ n) n := by
  have hlin : HasDerivAt (fun x : ℝ => -(x * Δμ)) (-(1 * Δμ)) n :=
    ((hasDerivAt_id n).mul_const Δμ).neg
  have hpow := (Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl hn.ne')).const_mul σ
  have := hlin.add hpow
  convert this using 1 <;> first | rfl | (rw [clusterFreeEnergyDeriv]; ring)

private theorem hasDerivAt_clusterFreeEnergyDeriv (σ Δμ : ℝ) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (clusterFreeEnergyDeriv σ Δμ)
      (σ * ((2 : ℝ) / 3 * (((2 : ℝ) / 3 - 1) * n ^ ((2 : ℝ) / 3 - 1 - 1)))) n := by
  have hpow := ((Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3 - 1)
    (Or.inl hn.ne')).const_mul ((2 : ℝ) / 3)).const_mul σ
  have := (hasDerivAt_const n (-Δμ)).add hpow
  convert this using 1 <;> first | rfl | simp

/-- `(c³)^z = c^(3z)` for `c ≥ 0`. -/
private theorem cube_rpow {c : ℝ} (hc : 0 ≤ c) (z : ℝ) : (c ^ 3) ^ z = c ^ (3 * z) := by
  rw [← Real.rpow_natCast_mul hc]
  norm_num

/-- `n^{2/3 − 1} = (n^{1/3})⁻¹` for `n ≥ 0`. -/
private theorem rpow_two_thirds_sub_one {n : ℝ} (hn : 0 ≤ n) :
    n ^ ((2 : ℝ) / 3 - 1) = (n ^ ((1 : ℝ) / 3))⁻¹ := by
  rw [← Real.rpow_neg hn]
  norm_num

/-- `(n^{1/3})³ = n` for `n ≥ 0`. -/
private theorem rpow_one_third_cube {n : ℝ} (hn : 0 ≤ n) : (n ^ ((1 : ℝ) / 3)) ^ 3 = n := by
  rw [← Real.rpow_mul_natCast hn]
  norm_num

/-- **Critical size.** On `n > 0`, the derivative of `ΔG` vanishes at `n` exactly when
`n = (2σ/(3Δμ))³`: the critical size is the unique positive critical point. -/
theorem hasDerivAt_clusterFreeEnergy_zero_iff {σ Δμ n : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ)
    (hn : 0 < n) :
    HasDerivAt (clusterFreeEnergy σ Δμ) 0 n ↔ n = clusterCriticalSize σ Δμ := by
  have hd := hasDerivAt_clusterFreeEnergy σ Δμ hn
  set t := n ^ ((1 : ℝ) / 3) with ht_def
  have ht : 0 < t := Real.rpow_pos_of_pos hn _
  have hnt : n = t ^ 3 := (rpow_one_third_cube hn.le).symm
  have hval : clusterFreeEnergyDeriv σ Δμ n = -Δμ + σ * (2 / 3) / t := by
    rw [clusterFreeEnergyDeriv, rpow_two_thirds_sub_one hn.le, ← ht_def]
    field_simp
  have hc : 0 < 2 * σ / (3 * Δμ) := by positivity
  constructor
  · intro h0
    have hz : clusterFreeEnergyDeriv σ Δμ n = 0 := hd.unique h0
    rw [hval] at hz
    have htc : t = 2 * σ / (3 * Δμ) := by
      field_simp at hz ⊢
      linarith
    rw [clusterCriticalSize, hnt, htc]
  · intro hn'
    have h3 : t ^ 3 = (2 * σ / (3 * Δμ)) ^ 3 := by rw [← hnt, hn', clusterCriticalSize]
    have htc : t = 2 * σ / (3 * Δμ) :=
      (pow_left_inj₀ ht.le hc.le (by norm_num)).mp h3
    have hz : clusterFreeEnergyDeriv σ Δμ n = 0 := by
      rw [hval, htc]
      field_simp
      ring
    rw [← hz]
    exact hd

/-- **Barrier.** The free energy at the critical size is `4σ³/(27Δμ²)`. -/
theorem clusterFreeEnergy_criticalSize {σ Δμ : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ) :
    clusterFreeEnergy σ Δμ (clusterCriticalSize σ Δμ) = clusterBarrier σ Δμ := by
  have hc : 0 ≤ 2 * σ / (3 * Δμ) := by positivity
  rw [clusterFreeEnergy, clusterCriticalSize, cube_rpow hc]
  have h2 : (2 * σ / (3 * Δμ)) ^ ((3 : ℝ) * (2 / 3)) = (2 * σ / (3 * Δμ)) ^ 2 := by
    rw [show (3 : ℝ) * (2 / 3) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [h2, clusterBarrier]
  field_simp
  ring

/-- **Curvature at the critical size.** The first derivative of `ΔG` has derivative
`ΔG″(n*) = −9Δμ⁴/(8σ³)` at the critical size. -/
theorem hasDerivAt_deriv_clusterFreeEnergy_criticalSize {σ Δμ : ℝ} (hσ : 0 < σ)
    (hΔμ : 0 < Δμ) :
    HasDerivAt (deriv (clusterFreeEnergy σ Δμ)) (-(9 * Δμ ^ 4) / (8 * σ ^ 3))
      (clusterCriticalSize σ Δμ) := by
  have hc : 0 < 2 * σ / (3 * Δμ) := by positivity
  have hstar : 0 < clusterCriticalSize σ Δμ := by rw [clusterCriticalSize]; positivity
  have heq : clusterFreeEnergyDeriv σ Δμ =ᶠ[nhds (clusterCriticalSize σ Δμ)]
      deriv (clusterFreeEnergy σ Δμ) := by
    filter_upwards [lt_mem_nhds hstar] with m hm
    exact ((hasDerivAt_clusterFreeEnergy σ Δμ hm).deriv).symm
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq.symm
  have hd := hasDerivAt_clusterFreeEnergyDeriv σ Δμ hstar
  convert hd using 1
  rw [clusterCriticalSize, cube_rpow hc.le]
  have h4 : (2 * σ / (3 * Δμ)) ^ ((3 : ℝ) * (2 / 3 - 1 - 1)) = ((2 * σ / (3 * Δμ)) ^ 4)⁻¹ := by
    rw [show (3 : ℝ) * (2 / 3 - 1 - 1) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc.le,
      Real.rpow_natCast]
  rw [h4]
  field_simp
  ring

/-- **Negative curvature at the critical size.** `ΔG″(n*) < 0`. -/
theorem deriv_deriv_clusterFreeEnergy_criticalSize_neg {σ Δμ : ℝ} (hσ : 0 < σ)
    (hΔμ : 0 < Δμ) :
    deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ) < 0 := by
  rw [(hasDerivAt_deriv_clusterFreeEnergy_criticalSize hσ hΔμ).deriv]
  have : 0 < 9 * Δμ ^ 4 / (8 * σ ^ 3) := by positivity
  rw [neg_div]
  linarith

/-- **Gaussian integral.** For curvature `c < 0` and `kT > 0`, the integral over the real line of
`exp(c(n − n₀)²/(2kT))` is the inverse of the Zeldovich factor `√(−c/(2πkT))`. -/
theorem integral_exp_quadratic_eq_inv_zeldovichFactor {c kT : ℝ} (hc : c < 0) (hkT : 0 < kT)
    (n₀ : ℝ) :
    ∫ n : ℝ, exp (c * (n - n₀) ^ 2 / (2 * kT)) = (zeldovichFactor c kT)⁻¹ := by
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun x : ℝ => exp (-(-c / (2 * kT)) * x ^ 2)) n₀
  have hfun : (fun n : ℝ => exp (c * (n - n₀) ^ 2 / (2 * kT))) =
      fun n : ℝ => exp (-(-c / (2 * kT)) * (n - n₀) ^ 2) := by
    funext n
    congr 1
    ring
  rw [hfun, hshift, integral_gaussian, zeldovichFactor, ← Real.sqrt_inv]
  congr 1
  have hc' : c ≠ 0 := hc.ne
  field_simp

/-- **Zeldovich factor of the cluster free energy.** With `c = ΔG″(n*)` the second derivative of
`ΔG` at the critical size, the Gaussian integral `∫ exp(ΔG″(n*)(n − n*)²/(2kT)) dn` over the
real line is the inverse of `Z = √(−ΔG″(n*)/(2πkT))`. -/
theorem integral_clusterFreeEnergy_gaussian_eq_inv_zeldovichFactor {σ Δμ kT : ℝ} (hσ : 0 < σ)
    (hΔμ : 0 < Δμ) (hkT : 0 < kT) :
    ∫ n : ℝ, exp (deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ) *
        (n - clusterCriticalSize σ Δμ) ^ 2 / (2 * kT)) =
      (zeldovichFactor (deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ))
        kT)⁻¹ :=
  integral_exp_quadratic_eq_inv_zeldovichFactor
    (deriv_deriv_clusterFreeEnergy_criticalSize_neg hσ hΔμ) hkT _

/-- **Textbook form of the Zeldovich factor.** `Z = √(ΔG*/(3πkT n*²))`. -/
theorem zeldovichFactor_eq_sqrt_barrier {σ Δμ kT : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ)
    (hkT : 0 < kT) :
    zeldovichFactor (deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ)) kT =
      √(clusterBarrier σ Δμ / (3 * π * kT * clusterCriticalSize σ Δμ ^ 2)) := by
  rw [(hasDerivAt_deriv_clusterFreeEnergy_criticalSize hσ hΔμ).deriv, zeldovichFactor,
    clusterBarrier, clusterCriticalSize]
  congr 1
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

end Coelestis.PhaseTransformations
