import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

/-!
# AC-15 · Roche limit, rigid-sphere version

**Physical model.** A primary of radius `R_M` and uniform density `ρ_M` has mass
`M = (4/3) π R_M³ ρ_M`; outside itself it acts as a Newtonian point mass. A rigid,
non-rotating spherical satellite of radius `r` and uniform density `ρ_m` has mass
`m = (4/3) π r³ ρ_m`; its centre is at distance `d` from the primary's centre. A test mass
rests on the satellite's surface at the point on the line of centres facing the primary, at
distance `d − r` from the primary.

* In the satellite's (freely falling, non-rotating) frame the primary pulls the test mass
  towards itself with the **tidal acceleration** `G M/(d − r)² − G M/d²`
  (`exactTidalAccel`), the difference between the primary's attraction at the test mass and
  at the satellite's centre.
* Its **first-order (linear tidal field)** approximation is `2 G M r/d³`
  (`firstOrderTidalAccel`).
* The satellite's own gravity holds the test mass with `G m/r²` (`surfaceGravity`), pointing
  away from the primary.
* The test mass is **tidally lifted** when the outward tidal acceleration exceeds the surface
  gravity. In the first-order model this happens exactly inside the rigid-sphere Roche limit
  `d_R = R_M (2 ρ_M/ρ_m)^{1/3}` (`rocheLimitRigid`, with the real cube root
  `x ^ (1/3 : ℝ)` of a positive number).

**Assumptions** (explicit hypotheses): `G > 0`, radii, densities and distance positive;
`r < d` where the exact tidal term is compared with the linear one. No centrifugal term
(non-rotating satellite), no tidal deformation (rigid satellite), test mass exactly on the
line of centres.

**Results.**
* AC-15.1 `exactTidalAccel_hasDerivAt_zero`: for `d ≠ 0`, `r ↦ G M/(d − r)² − G M/d²` has
  derivative `2 G M/d³` at `r = 0`, so `2 G M r/d³` is its linearisation in `r`.
* AC-15.2 `firstOrderTidalAccel_le_exactTidalAccel`: for `G, M ≥ 0` and `0 < r < d`, the
  exact tidal acceleration is at least the first-order one; the difference is
  `G M r² (3d − 2r)/(d³ (d − r)²)`.
* AC-15.3 `rocheLimitRigid_cube`: `d_R³ = R_M³ (2 ρ_M/ρ_m)`.
* AC-15.4 `roche_lifting_iff`: `G m/r² < 2 G M r/d³ ↔ d < R_M (2 ρ_M/ρ_m)^{1/3}`; the
  criterion is independent of `r` and `G`.
* AC-15.5 `roche_balance_at_limit`: at `d = d_R` the surface gravity and the first-order
  tidal acceleration are equal.

**Proof sketch.** (1) Product and quotient rules for derivatives. (2) Clearing
denominators, the difference equals `G M r² (3d − 2r)/(d³ (d − r)²) ≥ 0`. (3) `rpow_mul`
with `(1/3)·3 = 1`. (4) Both accelerations are `(4/3) π G r/d³` times `ρ_m d³` and
`2 ρ_M R_M³` respectively; cancel the positive factor, divide by `ρ_m`, and use that
`x ↦ x³` is strictly increasing on `[0, ∞)`. (5) Substitute (3).

**Not covered.** The fluid (Roche ellipsoid) coefficient about 2.44, which needs the
self-consistent equilibrium figure of a deformable satellite; satellite rotation (the
centrifugal term of a synchronously rotating satellite, which changes the coefficient);
higher-order tidal terms in the lifting criterion; test masses off the line of centres;
and any orbital dynamics.

Units: any consistent system (e.g. SI): `G` in m³ kg⁻¹ s⁻², lengths in m, densities in
kg/m³, accelerations in m/s².
-/

namespace Coelestis.Astrophysics

/-- Mass `(4/3) π R³ ρ` of a homogeneous sphere of density `ρ` and radius `R`. -/
noncomputable def sphereMass (ρ R : ℝ) : ℝ := 4 / 3 * Real.pi * R ^ 3 * ρ

/-- Exact tidal acceleration of the primary (mass `M`, at distance `d` from the satellite's
centre) on a test mass displaced by `r` towards it along the line of centres:
`G M/(d − r)² − G M/d²`. -/
noncomputable def exactTidalAccel (G M d r : ℝ) : ℝ := G * M / (d - r) ^ 2 - G * M / d ^ 2

/-- First-order (linear tidal field) tidal acceleration `2 G M r/d³`. -/
noncomputable def firstOrderTidalAccel (G M d r : ℝ) : ℝ := 2 * G * M * r / d ^ 3

/-- Surface gravity `G m/r²` of a spherical satellite of mass `m` and radius `r`. -/
noncomputable def surfaceGravity (G m r : ℝ) : ℝ := G * m / r ^ 2

/-- Rigid-sphere Roche limit `R_M (2 ρ_M/ρ_m)^{1/3}` for a primary of radius `RM`,
density `ρM` and a satellite of density `ρm`. -/
noncomputable def rocheLimitRigid (RM ρM ρm : ℝ) : ℝ := RM * (2 * ρM / ρm) ^ (1 / 3 : ℝ)

/-- AC-15.1. The first-order tidal acceleration is the linearisation of the exact one:
`r ↦ G M/(d − r)² − G M/d²` has derivative `2 G M/d³` at `r = 0`. -/
theorem exactTidalAccel_hasDerivAt_zero {G M d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (exactTidalAccel G M d) (2 * G * M / d ^ 3) 0 := by
  have hlin : HasDerivAt (fun r : ℝ => d - r) (-1) 0 :=
    HasDerivAt.const_sub d (hasDerivAt_id' (x := (0 : ℝ)))
  have hsq : HasDerivAt (fun r : ℝ => (d - r) ^ 2)
      ((-1) * (d - 0) + (d - 0) * (-1)) 0 := by
    simp only [sq]
    exact HasDerivAt.fun_mul hlin hlin
  have hquot := HasDerivAt.fun_div (hasDerivAt_const (x := (0 : ℝ)) (c := G * M))
    hsq (by simp [hd])
  have hcoeff : (0 * (d - 0) ^ 2 - G * M * ((-1) * (d - 0) + (d - 0) * (-1))) /
      ((d - 0) ^ 2) ^ 2 - 0 = 2 * G * M / d ^ 3 := by
    simp only [sub_zero, zero_mul, zero_sub]
    field_simp [hd] <;> ring
  rw [← hcoeff]
  exact HasDerivAt.fun_sub hquot (hasDerivAt_const (x := (0 : ℝ)) (c := G * M / d ^ 2))

/-- AC-15.2. For `0 < r < d` (and `G, M ≥ 0`) the exact tidal acceleration is at least its
first-order approximation. -/
theorem firstOrderTidalAccel_le_exactTidalAccel {G M d r : ℝ} (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hr : 0 < r) (hrd : r < d) :
    firstOrderTidalAccel G M d r ≤ exactTidalAccel G M d r := by
  have hd : 0 < d := hr.trans hrd
  have hdr : 0 < d - r := sub_pos.mpr hrd
  have hd0 : d ≠ 0 := hd.ne'
  have hdr0 : d - r ≠ 0 := hdr.ne'
  have hdiff : exactTidalAccel G M d r - firstOrderTidalAccel G M d r =
      G * M * (r ^ 2 * (3 * d - 2 * r)) / (d ^ 3 * (d - r) ^ 2) := by
    simp only [exactTidalAccel, firstOrderTidalAccel]
    field_simp
    ring
  have hnn : 0 ≤ G * M * (r ^ 2 * (3 * d - 2 * r)) / (d ^ 3 * (d - r) ^ 2) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg hG hM) (mul_nonneg (sq_nonneg r) (by linarith))
    · positivity
  linarith

/-- AC-15.3. The cube of the rigid-sphere Roche limit is `R_M³ (2 ρ_M/ρ_m)`. -/
theorem rocheLimitRigid_cube {RM ρM ρm : ℝ} (hρM : 0 < ρM) (hρm : 0 < ρm) :
    rocheLimitRigid RM ρM ρm ^ 3 = RM ^ 3 * (2 * ρM / ρm) := by
  have hbase : 0 ≤ 2 * ρM / ρm := by positivity
  rw [rocheLimitRigid, mul_pow, ← Real.rpow_natCast ((2 * ρM / ρm) ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_mul hbase]
  norm_num

/-- AC-15.4. Rigid-sphere Roche criterion in the first-order tidal model: a test mass on the
surface of the satellite, on the line of centres facing the primary, is lifted (first-order
tidal acceleration exceeds surface gravity) iff `d < R_M (2 ρ_M/ρ_m)^{1/3}`. The criterion
does not depend on the satellite radius `r` or on `G`. -/
theorem roche_lifting_iff {G RM ρM ρm r d : ℝ} (hG : 0 < G) (hRM : 0 < RM) (hρM : 0 < ρM)
    (hρm : 0 < ρm) (hr : 0 < r) (hd : 0 < d) :
    surfaceGravity G (sphereMass ρm r) r < firstOrderTidalAccel G (sphereMass ρM RM) d r ↔
      d < rocheLimitRigid RM ρM ρm := by
  have hr0 : r ≠ 0 := hr.ne'
  have hd0 : d ≠ 0 := hd.ne'
  have hk : 0 < 4 / 3 * Real.pi * G * r / d ^ 3 := by positivity
  have hsurf : surfaceGravity G (sphereMass ρm r) r =
      4 / 3 * Real.pi * G * r / d ^ 3 * (ρm * d ^ 3) := by
    simp only [surfaceGravity, sphereMass]
    field_simp
  have htide : firstOrderTidalAccel G (sphereMass ρM RM) d r =
      4 / 3 * Real.pi * G * r / d ^ 3 * (2 * ρM * RM ^ 3) := by
    simp only [firstOrderTidalAccel, sphereMass]
    field_simp
  have hL : 0 ≤ rocheLimitRigid RM ρM ρm := by
    unfold rocheLimitRigid
    positivity
  rw [hsurf, htide, mul_lt_mul_iff_of_pos_left hk,
    ← pow_lt_pow_iff_left₀ hd.le hL (by norm_num : (3 : ℕ) ≠ 0), rocheLimitRigid_cube hρM hρm,
    show RM ^ 3 * (2 * ρM / ρm) = 2 * ρM * RM ^ 3 / ρm by ring, lt_div_iff₀ hρm,
    mul_comm (d ^ 3) ρm]

/-- AC-15.5. At the rigid-sphere Roche limit `d = R_M (2 ρ_M/ρ_m)^{1/3}` the surface gravity
of the satellite and the first-order tidal acceleration balance exactly. -/
theorem roche_balance_at_limit {G RM ρM ρm r : ℝ} (hRM : 0 < RM) (hρM : 0 < ρM)
    (hρm : 0 < ρm) (hr : 0 < r) :
    surfaceGravity G (sphereMass ρm r) r =
      firstOrderTidalAccel G (sphereMass ρM RM) (rocheLimitRigid RM ρM ρm) r := by
  have hL : 0 < rocheLimitRigid RM ρM ρm := by
    unfold rocheLimitRigid
    positivity
  have hcube := rocheLimitRigid_cube (RM := RM) hρM hρm
  have hr0 : r ≠ 0 := hr.ne'
  have hρm0 : ρm ≠ 0 := hρm.ne'
  simp only [surfaceGravity, firstOrderTidalAccel, sphereMass]
  rw [div_eq_div_iff (pow_ne_zero 2 hr0) (pow_ne_zero 3 hL.ne'), hcube]
  field_simp

end Coelestis.Astrophysics
