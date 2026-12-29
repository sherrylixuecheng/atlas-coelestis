import Coelestis.SoftMatter.HelfrichSphereRadialVariation

/-!
# Radial stability and the spherical fold (PS-20 supplement)

On the positive-radius round-sphere branch, the fixed-coefficient
Helfrich energy has a cubic radial polynomial. At a stationary radius
its exact increment factors into the squared radial displacement and
an affine term. For negative exterior-minus-interior pressure, positive
bending modulus and spontaneous curvature, and nonnegative tension,
a positive discriminant gives a local radial minimum at the smaller
stationary radius and a local radial maximum at the larger one.
At the fold the energy increment instead has an exact cubic sign change.

All comparisons are radial at fixed coefficients. The result uses the
energy conventions of the spherical radial variation and does not
establish stability against general shape perturbations.
-/

open Filter
open scoped Topology

namespace Coelestis.SoftMatter

set_option autoImplicit false

/-- The exact finite radial energy increment at a stationary sphere. -/
theorem helfrich_sphere_stationary_radial_increment (κ κG c σ p r s : ℝ)
    (hr : 0 < r) (hs : 0 < s)
    (hStat : deriv (helfrichSphereRadialEnergy κ κG c σ p) r = 0) :
    helfrichSphereRadialEnergy κ κG c σ p s - helfrichSphereRadialEnergy κ κG c σ p r =
      4 * Real.pi * (s - r) ^ 2 * (p * r + (κ * c ^ 2 + 2 * σ) / 2 + p * (s - r) / 3) := by
  have hBalance := (helfrich_sphere_radial_stationary_iff κ κG c σ p hr).mp hStat
  rw [helfrich_sphere_radial_energy_eq κ κG c σ p hs,
    helfrich_sphere_radial_energy_eq κ κG c σ p hr]
  linear_combination (4 * Real.pi * (s - r)) * hBalance

/-- Under negative pressure difference, positive discriminant gives two
positive stationary radii. The smaller is a strict radial minimum and the
larger a strict radial maximum. -/
theorem helfrich_sphere_negative_pressure_radial_branches
    (κ κG c σ P : ℝ) (hκ : 0 < κ) (hc : 0 < c) (hσ : 0 ≤ σ) (hP : 0 < P)
    (hD : 0 < (κ * c ^ 2 + 2 * σ) ^ 2 - 8 * P * κ * c) :
    let B := κ * c ^ 2 + 2 * σ
    let d := Real.sqrt (B ^ 2 - 8 * P * κ * c)
    let lo := (B - d) / (2 * P)
    let hi := (B + d) / (2 * P)
    let E := helfrichSphereRadialEnergy κ κG c σ (-P)
    0 < lo ∧ lo < hi ∧
      (∀ r : ℝ, 0 < r → (deriv E r = 0 ↔ r = lo ∨ r = hi)) ∧
      (∀ᶠ s in 𝓝 lo, s ≠ lo → E lo < E s) ∧
      (∀ᶠ s in 𝓝 hi, s ≠ hi → E s < E hi) := by
  let B := κ * c ^ 2 + 2 * σ
  let d := Real.sqrt (B ^ 2 - 8 * P * κ * c)
  let lo := (B - d) / (2 * P)
  let hi := (B + d) / (2 * P)
  let E := helfrichSphereRadialEnergy κ κG c σ (-P)
  have hB : 0 < B := by dsimp [B]; positivity
  have hd : 0 < d := Real.sqrt_pos.2 hD
  have hdSq : d ^ 2 = B ^ 2 - 8 * P * κ * c := Real.sq_sqrt hD.le
  have hdB : d < B := by
    change Real.sqrt (B ^ 2 - 8 * P * κ * c) < B
    calc
      _ < Real.sqrt (B ^ 2) := Real.sqrt_lt_sqrt hD.le
        (sub_lt_self _ (by positivity))
      _ = B := Real.sqrt_sq hB.le
  have hDen : 0 < 2 * P := by positivity
  have hFactor : (-4 : ℝ) * P ≠ 0 := mul_ne_zero (by norm_num) hP.ne'
  have hlo : 0 < lo := div_pos (sub_pos.mpr hdB) hDen
  have hOrder : lo < hi :=
    div_lt_div_of_pos_right (by linarith only [hd]) hDen
  have hhi : 0 < hi := hlo.trans hOrder
  have hloMul : 2 * P * lo = B - d := by
    dsimp only [lo]
    rw [mul_comm, div_mul_cancel₀ _ hDen.ne']
  have hhiMul : 2 * P * hi = B + d := by
    dsimp only [hi]
    rw [mul_comm, div_mul_cancel₀ _ hDen.ne']
  have hStat (r : ℝ) (hr : 0 < r) : deriv E r = 0 ↔ r = lo ∨ r = hi := by
    have hBalance : deriv E r = 0 ↔ -P * r ^ 2 + B * r - 2 * κ * c = 0 := by
      rw [show deriv E r = 0 ↔
        -P * r ^ 2 + 2 * σ * r - κ * c * (2 - c * r) = 0 from
        helfrich_sphere_radial_stationary_iff κ κG c σ (-P) hr]
      dsimp only [B]
      constructor <;> intro h <;> linear_combination h
    rw [hBalance]
    constructor
    · intro h
      have hSq : (2 * P * r - B) ^ 2 = d ^ 2 := by
        rw [hdSq]
        linear_combination (-4 * P) * h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSq with hPlus | hMinus
      · right
        apply (mul_left_cancel₀ hDen.ne')
        linarith only [hPlus, hhiMul]
      · left
        apply (mul_left_cancel₀ hDen.ne')
        linarith only [hMinus, hloMul]
    · rintro (rfl | rfl)
      · have hSq : (2 * P * lo - B) ^ 2 = d ^ 2 := by rw [hloMul]; ring
        rw [hdSq] at hSq
        have hMul : (-4 * P) * (-P * lo ^ 2 + B * lo - 2 * κ * c) = 0 := by
          linear_combination hSq
        exact (mul_eq_zero.mp hMul).resolve_left hFactor
      · have hSq : (2 * P * hi - B) ^ 2 = d ^ 2 := by rw [hhiMul]; ring
        rw [hdSq] at hSq
        have hMul : (-4 * P) * (-P * hi ^ 2 + B * hi - 2 * κ * c) = 0 := by
          linear_combination hSq
        exact (mul_eq_zero.mp hMul).resolve_left hFactor
  refine ⟨hlo, hOrder, hStat, ?_, ?_⟩
  · let a (s : ℝ) := -P * lo + B / 2 + (-P) * (s - lo) / 3
    have ha : Continuous a := by unfold a; fun_prop
    have hPos : 0 < a lo := by
      change 0 < -P * lo + B / 2 + (-P) * (lo - lo) / 3
      rw [sub_self, mul_zero, zero_div, add_zero]
      linarith only [hloMul, hd]
    have hNear : ∀ᶠ s in 𝓝 lo, 0 < a s := ha.continuousAt.eventually (lt_mem_nhds hPos)
    filter_upwards [lt_mem_nhds hlo, hNear] with s hs hsa hne
    have hEq := helfrich_sphere_stationary_radial_increment κ κG c σ (-P) lo s hlo hs
      ((hStat lo hlo).2 (Or.inl rfl))
    change E s - E lo = 4 * Real.pi * (s - lo) ^ 2 * a s at hEq
    have hp : 0 < 4 * Real.pi * (s - lo) ^ 2 * a s :=
      mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hsa
    linarith only [hEq, hp]
  · let a (s : ℝ) := -P * hi + B / 2 + (-P) * (s - hi) / 3
    have ha : Continuous a := by unfold a; fun_prop
    have hNeg : a hi < 0 := by
      change -P * hi + B / 2 + (-P) * (hi - hi) / 3 < 0
      rw [sub_self, mul_zero, zero_div, add_zero]
      linarith only [hhiMul, hd]
    have hNear : ∀ᶠ s in 𝓝 hi, a s < 0 := ha.continuousAt.eventually (gt_mem_nhds hNeg)
    filter_upwards [lt_mem_nhds hhi, hNear] with s hs hsa hne
    have hEq := helfrich_sphere_stationary_radial_increment κ κG c σ (-P) hi s hhi hs
      ((hStat hi hhi).2 (Or.inr rfl))
    change E s - E hi = 4 * Real.pi * (s - hi) ^ 2 * a s at hEq
    have hp : 4 * Real.pi * (s - hi) ^ 2 * a s < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hsa
    linarith only [hEq, hp]

/-- When the quadratic coefficient of the local increment vanishes, the
exact energy increment is cubic, with nonzero coefficient for nonzero
pressure difference. -/
theorem helfrich_sphere_radial_fold_increment
    (κ κG c σ p r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hStat : deriv (helfrichSphereRadialEnergy κ κG c σ p) r = 0)
    (hFold : p * r + (κ * c ^ 2 + 2 * σ) / 2 = 0) :
    helfrichSphereRadialEnergy κ κG c σ p s - helfrichSphereRadialEnergy κ κG c σ p r =
      4 * Real.pi * p / 3 * (s - r) ^ 3 := by
  rw [helfrich_sphere_stationary_radial_increment κ κG c σ p r s hr hs hStat,
    hFold, zero_add]
  ring

end Coelestis.SoftMatter
