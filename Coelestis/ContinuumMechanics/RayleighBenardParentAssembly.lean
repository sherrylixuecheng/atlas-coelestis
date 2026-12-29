import Coelestis.ContinuumMechanics.RayleighBenardBoussinesqLinearization
import Coelestis.ContinuumMechanics.RayleighBenardOnset
import Coelestis.ContinuumMechanics.RayleighBenardCriticalEvolution
import Coelestis.ContinuumMechanics.RayleighBenardPlanarModes
import Coelestis.ContinuumMechanics.RayleighBenardContinuousOnsetAssembly
import Coelestis.ContinuumMechanics.RayleighBenardContinuousGeneralWeakAssembly
import Coelestis.ContinuumMechanics.RayleighBenardContinuousSmoothTestAssembly
import Coelestis.ContinuumMechanics.RayleighBenardContinuousWellPosedAssembly
import Coelestis.ContinuumMechanics.RayleighBenardSpatialClassicalAssembly

/-!
# FL-20 · Free–free Rayleigh–Bénard onset

The nonlinear conductive-state first variation, the normal-mode onset
and exchange of stabilities, the continuous-horizontal initial-value
theory and growth estimates, and the periodic classical flow are available
from the imports. The critical normal mode is also reconstructed here as
a nonzero stationary Cartesian disturbance with velocity, temperature and
pressure, independent of the second horizontal coordinate. The separate
continuous-horizontal L² result describes the trivial stationary active
kernel at the same threshold.

The physical weak identities hold for `RayleighSmoothPeriodicTest` on the
period-two reflected layer. Its Schwartz horizontal profiles have uniformly
compact support, vanish outside the open time interval, and include their
first two periodic vertical derivatives and their time derivative in
horizontal L¹.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open private scaled_sin_deriv scaled_cos_deriv planar_product_dx planar_product_dz
  planar_product_laplacian from Coelestis.ContinuumMechanics.RayleighBenardPlanarModes

set_option maxHeartbeats 600000 in
/-- At the free–free threshold, the fundamental stationary normal mode is
a nonzero real Cartesian plane wave on the unit-height layer. The second
horizontal velocity is zero, and the fields are independent of that
horizontal coordinate. The velocity and temperature satisfy both plate
conditions, and the disturbance pressure satisfies the
pressure Poisson equation. -/
theorem rayleigh_benard_critical_cartesian_plane_mode (Pr : ℝ) :
    let k := Real.pi / Real.sqrt 2
    let Ra := 27 * Real.pi ^ 4 / 4
    let q := k ^ 2 + Real.pi ^ 2
    let u := fun x z => -(Real.pi / k) * q * Real.sin (k * x) * Real.cos (Real.pi * z)
    let w := fun x z => q * Real.cos (k * x) * Real.sin (Real.pi * z)
    let θ := fun x z => Real.cos (k * x) * Real.sin (Real.pi * z)
    let p := fun x z => -(Real.pi * Pr * Ra / q) * Real.cos (k * x) * Real.cos (Real.pi * z)
    (∀ x z, deriv (fun y => u y z) x + deriv (w x) z = 0 ∧
      -deriv (fun y => p y z) x + Pr * rayleighPlanarLaplacian u x z = 0 ∧
      -deriv (p x) z + Pr * rayleighPlanarLaplacian w x z + Pr * Ra * θ x z = 0 ∧
      rayleighPlanarLaplacian θ x z + w x z = 0 ∧
      rayleighPlanarLaplacian p x z = Pr * Ra * deriv (θ x) z) ∧
    (∀ x, w x 0 = 0 ∧ w x 1 = 0 ∧ θ x 0 = 0 ∧ θ x 1 = 0 ∧
      deriv (u x) 0 = 0 ∧ deriv (u x) 1 = 0) ∧ θ 0 (1/2) = 1 := by
  let a := Real.pi
  let k := Real.pi / Real.sqrt 2
  let Ra := 27 * Real.pi ^ 4 / 4
  let q := k ^ 2 + a ^ 2
  let S (b : ℝ) := fun x => Real.sin (b * x)
  let C (b : ℝ) := fun x => Real.cos (b * x)
  let U := -(a / k) * q
  let P := -(a * Pr * Ra / q)
  let u := fun x z => U * S k x * C a z
  let w := fun x z => q * C k x * S a z
  let θ := fun x z => 1 * C k x * S a z
  let p := fun x z => P * C k x * C a z
  obtain ⟨hk, hCrit⟩ := rayleigh_benard_free_free_neutral_minimum
  have hk' : 0 < k := hk
  have hq : 0 < q := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos Real.pi_pos)
  have hCrit' : q ^ 3 / k ^ 2 = Ra := by simpa only [one_mul, a, k, q, Ra] using hCrit
  have hDisp : Ra * k ^ 2 = q ^ 3 :=
    ((div_eq_iff (pow_ne_zero 2 hk'.ne')).mp hCrit').symm
  have hInv : U * k + q * a = 0 := by
    dsimp only [U]
    field_simp [hk'.ne']
    ring
  have hHor : P * k - Pr * q * U = 0 := by
    dsimp only [U, P]
    field_simp [hk'.ne', hq.ne']
    linear_combination -(a * Pr) * hDisp
  have hVert : P * a - Pr * q * q + Pr * Ra = 0 := by
    dsimp only [P]
    field_simp [hq.ne']
    dsimp only [q] at hDisp ⊢
    linear_combination Pr * hDisp
  have hPressure : -q * P = Pr * Ra * a := by
    dsimp only [P]
    field_simp [hq.ne']
  have hS (b y : ℝ) : HasDerivAt (S b) (b * C b y) y := scaled_sin_deriv b y
  have hC (b y : ℝ) : HasDerivAt (C b) (-(b * S b y)) y := scaled_cos_deriv b y
  have hSS (b y : ℝ) : HasDerivAt (fun s => b * C b s) (-(b ^ 2) * S b y) y :=
    ((hC b y).const_mul b).congr_deriv (by ring)
  have hCC (b y : ℝ) : HasDerivAt (fun s => -(b * S b s)) (-(b ^ 2) * C b y) y :=
    ((hS b y).const_mul b).neg.congr_deriv (by ring)
  have huL (x z : ℝ) : rayleighPlanarLaplacian u x z = -q * u x z :=
    planar_product_laplacian _ k a _ _ _ _ (hS k) (hC a) (hSS k) (hCC a) x z
  have hwL (x z : ℝ) : rayleighPlanarLaplacian w x z = -q * w x z :=
    planar_product_laplacian _ k a _ _ _ _ (hC k) (hS a) (hCC k) (hSS a) x z
  have hθL (x z : ℝ) : rayleighPlanarLaplacian θ x z = -q * θ x z :=
    planar_product_laplacian _ k a _ _ _ _ (hC k) (hS a) (hCC k) (hSS a) x z
  have hpL (x z : ℝ) : rayleighPlanarLaplacian p x z = -q * p x z :=
    planar_product_laplacian _ k a _ _ _ _ (hC k) (hC a) (hCC k) (hCC a) x z
  have huX (x z : ℝ) : deriv (fun y => u y z) x = U * (k * C k x) * C a z :=
    planar_product_dx _ _ _ _ (hS k) x z
  have hwZ (x z : ℝ) : deriv (w x) z = q * C k x * (a * C a z) :=
    planar_product_dz _ _ _ _ (hS a) x z
  have hpX (x z : ℝ) : deriv (fun y => p y z) x = P * (-(k * S k x)) * C a z :=
    planar_product_dx _ _ _ _ (hC k) x z
  have hpZ (x z : ℝ) : deriv (p x) z = P * C k x * (-(a * S a z)) :=
    planar_product_dz _ _ _ _ (hC a) x z
  have hθZ (x z : ℝ) : deriv (θ x) z = 1 * C k x * (a * C a z) :=
    planar_product_dz _ _ _ _ (hS a) x z
  have huZ (x z : ℝ) : deriv (u x) z = U * S k x * (-(a * S a z)) :=
    planar_product_dz _ _ _ _ (hC a) x z
  change (∀ x z, deriv (fun y => u y z) x + deriv (w x) z = 0 ∧
      -deriv (fun y => p y z) x + Pr * rayleighPlanarLaplacian u x z = 0 ∧
      -deriv (p x) z + Pr * rayleighPlanarLaplacian w x z +
        Pr * Ra * (Real.cos (k * x) * Real.sin (a * z)) = 0 ∧
      rayleighPlanarLaplacian (fun x z => Real.cos (k * x) * Real.sin (a * z)) x z + w x z = 0 ∧
      rayleighPlanarLaplacian p x z = Pr * Ra * deriv (fun y => Real.cos (k * x) * Real.sin (a * y)) z) ∧
    (∀ x, w x 0 = 0 ∧ w x 1 = 0 ∧
      (fun x z => Real.cos (k * x) * Real.sin (a * z)) x 0 = 0 ∧
      (fun x z => Real.cos (k * x) * Real.sin (a * z)) x 1 = 0 ∧
      deriv (u x) 0 = 0 ∧ deriv (u x) 1 = 0) ∧
    (fun x z => Real.cos (k * x) * Real.sin (a * z)) 0 (1/2) = 1
  have hThermal (x z : ℝ) : Real.cos (k * x) * Real.sin (a * z) = θ x z := by simp [θ, C, S]
  simp only [hThermal]
  refine ⟨fun x z => ?_, fun x => ?_, ?_⟩
  · rw [huX, hwZ, hpX, hpZ, huL, hwL, hθL, hpL, hθZ]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (C k x * C a z) * hInv
    · dsimp only [u]
      linear_combination (S k x * C a z) * hHor
    · dsimp only [w, θ]
      linear_combination (C k x * S a z) * hVert
    · dsimp only [w, θ]
      ring
    · dsimp only [p]
      linear_combination (C k x * C a z) * hPressure
  · simp [w, θ, huZ, S, a]
  · simpa [θ, S, C, a, div_eq_mul_inv] using Real.sin_pi_div_two

end Coelestis.ContinuumMechanics
