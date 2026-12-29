import Coelestis.Electromagnetism.GroundedImageDirichletAssembly
import Coelestis.Electromagnetism.CoulombSphereFluxOffCentre
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-!
# EL-18 · Induced surface charge of grounded plane and sphere images

In the Gaussian convention the Coulomb potential of charge q is
`q / r`. The surface charge is minus the normal derivative of the
potential divided by `4π`, with the unit normal pointing from the
conductor into the physical region. The coordinate plane has normal
`e_i`, and the sphere has radial unit normal `n`.

Differentiating each actual image potential gives the classical local
density, using reflection for the plane and Kelvin inversion for the
sphere. The integral on the actual sphere uses the physical factor
`R²` in the unit-solid-angle measure. The real source is outside and
has zero net spherical flux. The Kelvin image is inside, so the
verified off-centre flux gives the total induced charge.
Catalogue id: EL-18.
-/

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped InnerProductSpace

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Gaussian surface density from the potential and the outward
conductor normal. -/
noncomputable def groundedImageSurfaceCharge (V : 𝔼 → ℝ) (x n : 𝔼) : ℝ :=
  -(deriv (fun t : ℝ => V (x + t • n)) 0) / (4 * Real.pi)

/-- Total induced charge on the actual sphere, integrating the normal
density against the radius-scaled solid-angle element. -/
noncomputable def groundedSphereInducedCharge (c : 𝔼) (R q : ℝ) (y : 𝔼) : ℝ :=
  ∫ n : Metric.sphere (0 : 𝔼) 1, R ^ 2 *
    groundedImageSurfaceCharge (groundedSpherePotential c R q y) (c + R • n.val) n.val
    ∂(volume : Measure 𝔼).toSphere

private lemma coulomb_image_normal_derivative (q : ℝ) (x y n : 𝔼) (hxy : x ≠ y) :
    HasDerivAt (fun t : ℝ => q / dist (x + t • n) y)
      (-(q * ⟪x - y, n⟫_ℝ) / dist x y ^ 3) 0 := by
  have hLine : HasDerivAt (fun t : ℝ => x + t • n - y) n 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const n).const_add x).sub_const y
  have hSq : HasDerivAt (fun t : ℝ => ‖x + t • n - y‖ ^ 2) (2 * ⟪x - y, n⟫_ℝ) 0 := by
    simpa only [zero_smul, add_zero] using hLine.norm_sq
  have hPos : 0 < dist x y := dist_pos.mpr hxy
  have hSqNZ : ‖x + (0 : ℝ) • n - y‖ ^ 2 ≠ 0 := by
    simpa only [zero_smul, add_zero, dist_eq_norm] using (pow_pos hPos 2).ne'
  have hDist : HasDerivAt (fun t : ℝ => dist (x + t • n) y) (⟪x - y, n⟫_ℝ / dist x y) 0 := by
    convert hSq.sqrt hSqNZ using 1
    · funext t
      exact (Real.sqrt_sq (norm_nonneg (x + t • n - y))).symm
    · simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg (x - y)), dist_eq_norm]
      have hNZ : ‖x - y‖ ≠ 0 := sub_ne_zero.mpr hxy |> norm_ne_zero_iff.mpr
      field_simp [hNZ]
  have hDiv := (hasDerivAt_const (0 : ℝ) q).div hDist (by simpa only [zero_smul, add_zero] using hPos.ne')
  refine hDiv.congr_deriv ?_
  simp only [zero_smul, add_zero, zero_mul, zero_sub]
  field_simp [hPos.ne']

private lemma centered_sphere_point_dist (c : 𝔼) {n : 𝔼} {R : ℝ}
    (hR : 0 < R) (hn : ‖n‖ = 1) : dist (c + R • n) c = R := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le, hn, mul_one]

private lemma sphere_image_poles_off (c : 𝔼) {R : ℝ} {x y : 𝔼}
    (hR : 0 < R) (hy : R < dist y c) (hx : dist x c = R) :
    x ≠ y ∧ x ≠ EuclideanGeometry.inversion c R y := by
  have hImg := (grounded_sphere_image c 1 hR hy).1
  constructor
  · intro h
    exact (ne_of_gt hy) (by rw [← h, hx])
  · intro h
    exact (ne_of_lt hImg) (by rw [← h, hx])

private lemma grounded_sphere_image_normal_raw (c : 𝔼) (R q : ℝ) (x y n : 𝔼)
    (hxy : x ≠ y) (hxI : x ≠ EuclideanGeometry.inversion c R y) :
    deriv (fun t : ℝ => groundedSpherePotential c R q y (x + t • n)) 0 =
      -(q * ⟪x - y, n⟫_ℝ) / dist x y ^ 3 -
        -((q * R / dist y c) * ⟪x - EuclideanGeometry.inversion c R y, n⟫_ℝ) /
          dist x (EuclideanGeometry.inversion c R y) ^ 3 := by
  exact ((coulomb_image_normal_derivative q x y n hxy).sub
    (coulomb_image_normal_derivative (q * R / dist y c) x (EuclideanGeometry.inversion c R y) n hxI)).deriv

/-- The actual grounded-plane potential gives the local surface
charge with unit normal into the positive half-space. -/
theorem grounded_plane_image_surface_charge (i : Fin 3) (q : ℝ) {x y : 𝔼}
    (hx : x i = 0) (hy : 0 < y i) :
    groundedImageSurfaceCharge (groundedPlanePotential i q y) x (EuclideanSpace.single i 1) =
      -(q * y i) / (2 * Real.pi * dist x y ^ 3) := by
  let yI := PDE.Common.coordinateReflection i y
  let n := EuclideanSpace.single i (1 : ℝ)
  have hyI : yI i = -y i := PDE.Common.coordinateReflection_apply_same i y
  have hxy : x ≠ y := by
    intro h
    rw [h] at hx
    exact hy.ne' hx
  have hxI : x ≠ yI := by
    intro h
    rw [h, hyI, neg_eq_zero] at hx
    exact hy.ne' hx
  have hFixed : PDE.Common.coordinateReflection i x = x :=
    (PDE.Common.coordinateReflection_eq_self_iff i x).2 hx
  have hDist : dist x yI = dist x y := by
    change dist x (PDE.Common.coordinateReflection i y) = dist x y
    nth_rw 1 [← hFixed]
    exact (PDE.Common.coordinateReflectionLinearIsometryEquiv i).dist_map x y
  have hNormal (z : 𝔼) : ⟪x - z, n⟫_ℝ = -z i := by
    unfold n
    rw [EuclideanSpace.inner_single_right]
    simp [hx]
  have hDeriv : deriv (fun t : ℝ => groundedPlanePotential i q y (x + t • n)) 0 =
      -(q * ⟪x - y, n⟫_ℝ) / dist x y ^ 3 - -(q * ⟪x - yI, n⟫_ℝ) / dist x yI ^ 3 :=
    ((coulomb_image_normal_derivative q x y n hxy).sub
      (coulomb_image_normal_derivative q x yI n hxI)).deriv
  change -(deriv (fun t : ℝ => groundedPlanePotential i q y (x + t • n)) 0) / (4 * Real.pi) = _
  rw [hDeriv, hNormal y, hNormal yI, hyI, hDist]
  field_simp [Real.pi_ne_zero, dist_ne_zero.mpr hxy]
  ring

/-- The actual exterior grounded-sphere potential gives the local
surface charge with radial outward unit normal. -/
theorem grounded_sphere_image_surface_charge (c : 𝔼) (R q : ℝ) (y n : 𝔼)
    (hR : 0 < R) (hy : R < dist y c) (hn : ‖n‖ = 1) :
    groundedImageSurfaceCharge (groundedSpherePotential c R q y) (c + R • n) n =
      -(q * (dist y c ^ 2 - R ^ 2)) / (4 * Real.pi * R * dist (c + R • n) y ^ 3) := by
  let x := c + R • n
  let a := dist y c
  let yI := EuclideanGeometry.inversion c R y
  have ha : 0 < a := hR.trans hy
  have hx : dist x c = R := centered_sphere_point_dist c hR hn
  obtain ⟨hxy, hxI⟩ := sphere_image_poles_off c hR hy hx
  have hDist : dist x yI = dist x y * R / a := by
    have hFix : EuclideanGeometry.inversion c R x = x := by
      rw [← hx, EuclideanGeometry.inversion_dist_center]
    have hRatio := EuclideanGeometry.dist_inversion_mul_dist_center_eq (R := R)
      (dist_pos.mp (hx.symm ▸ hR)) (dist_pos.mp ha)
    rw [hFix, hx] at hRatio
    exact (eq_div_iff ha.ne').2 hRatio.symm
  have hImage : yI - c = (R / a) ^ 2 • (y - c) :=
    EuclideanGeometry.inversion_vsub_center c R y
  have hN : ⟪n, n⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hSourceNormal : ⟪x - y, n⟫_ℝ = R - ⟪y - c, n⟫_ℝ := by
    have hVector : x - y = R • n - (y - c) := by dsimp [x]; abel
    rw [hVector, inner_sub_left, real_inner_smul_left, hN, mul_one]
  have hImageNormal : ⟪x - yI, n⟫_ℝ = R - (R / a) ^ 2 * ⟪y - c, n⟫_ℝ := by
    have hVector : x - yI = R • n - (yI - c) := by dsimp [x]; abel
    rw [hVector, hImage, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hN, mul_one]
  change -(deriv (fun t : ℝ => groundedSpherePotential c R q y (x + t • n)) 0) / (4 * Real.pi) =
    -(q * (a ^ 2 - R ^ 2)) / (4 * Real.pi * R * dist x y ^ 3)
  rw [grounded_sphere_image_normal_raw c R q x y n hxy hxI]
  change -(-(q * ⟪x - y, n⟫_ℝ) / dist x y ^ 3 -
      -((q * R / a) * ⟪x - yI, n⟫_ℝ) / dist x yI ^ 3) / (4 * Real.pi) = _
  rw [hSourceNormal, hImageNormal, hDist]
  field_simp [ha.ne', hR.ne', Real.pi_ne_zero, dist_ne_zero.mpr hxy]
  ring

/-- The actual spherical surface density is integrable, and its
integral is the signed Kelvin image charge. -/
theorem grounded_sphere_image_total_surface_charge (c : 𝔼) (R q : ℝ) (y : 𝔼)
    (hR : 0 < R) (hy : R < dist y c) :
    Integrable (fun n : Metric.sphere (0 : 𝔼) 1 => R ^ 2 *
      groundedImageSurfaceCharge (groundedSpherePotential c R q y) (c + R • n.val) n.val)
      (volume : Measure 𝔼).toSphere ∧
    groundedSphereInducedCharge c R q y = -(q * R / dist y c) := by
  let Ω := Metric.sphere (0 : 𝔼) 1
  let ν := (volume : Measure 𝔼).toSphere
  let yI := EuclideanGeometry.inversion c R y
  let qI := q * R / dist y c
  let F (z : 𝔼) (Q : ℝ) (n : Ω) :=
    R ^ 2 * ⟪(Q / (4 * Real.pi * ‖R • n.val - z‖ ^ 3)) • (R • n.val - z), n.val⟫_ℝ
  have hn (n : Ω) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have : CompactSpace Ω := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : 𝔼) 1)
  have hI (z : 𝔼) (Q : ℝ) (hz : ‖z‖ ≠ R) : Integrable (F z Q) ν := by
    have hd : Continuous (fun n : Ω => R • n.val - z) := by fun_prop
    have hdNZ (n : Ω) : R • n.val - z ≠ 0 := by
      intro h
      have he := sub_eq_zero.mp h
      exact hz (by rw [← he, norm_smul, Real.norm_of_nonneg hR.le, hn n, mul_one])
    have hDen : Continuous (fun n : Ω => 4 * Real.pi * ‖R • n.val - z‖ ^ 3) :=
      continuous_const.mul (hd.norm.pow 3)
    have hDenNZ (n : Ω) : 4 * Real.pi * ‖R • n.val - z‖ ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (pow_ne_zero _ (norm_ne_zero_iff.mpr (hdNZ n)))
    have hField : Continuous (fun n : Ω =>
        (Q / (4 * Real.pi * ‖R • n.val - z‖ ^ 3)) • (R • n.val - z)) :=
      (continuous_const.div hDen hDenNZ).smul hd
    have hFlux : Continuous (F z Q) := continuous_const.mul (hField.inner continuous_subtypeVal)
    exact hFlux.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hOutside : R < ‖y - c‖ := by simpa only [dist_eq_norm] using hy
  have hInside : ‖yI - c‖ < R := by
    simpa only [dist_eq_norm] using (grounded_sphere_image c q hR hy).1
  have hF₁ := hI (y - c) q hOutside.ne'
  have hF₂ := hI (yI - c) qI hInside.ne
  have hSplit (n : Ω) :
      R ^ 2 * groundedImageSurfaceCharge (groundedSpherePotential c R q y)
        (c + R • n.val) n.val = F (y - c) q n - F (yI - c) qI n := by
    let x := c + R • n.val
    have hx : dist x c = R := centered_sphere_point_dist c hR (hn n)
    obtain ⟨hxy, hxI⟩ := sphere_image_poles_off c hR hy hx
    have hVec₁ : x - y = R • n.val - (y - c) := by dsimp [x]; abel
    have hVec₂ : x - yI = R • n.val - (yI - c) := by dsimp [x]; abel
    change R ^ 2 * (-(deriv (fun t : ℝ => groundedSpherePotential c R q y (x + t • n.val)) 0) /
      (4 * Real.pi)) = _
    rw [grounded_sphere_image_normal_raw c R q x y n.val hxy hxI]
    change R ^ 2 * (-(-(q * ⟪x - y, n.val⟫_ℝ) / dist x y ^ 3 -
      -(qI * ⟪x - yI, n.val⟫_ℝ) / dist x yI ^ 3) / (4 * Real.pi)) = _
    unfold F
    simp only [dist_eq_norm, real_inner_smul_left]
    rw [← hVec₁, ← hVec₂]
    have h₁ : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
    have h₂ : ‖x - yI‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxI)
    field_simp [h₁, h₂, Real.pi_ne_zero]
    ring
  refine ⟨(hF₁.sub hF₂).congr (.of_forall fun n => (hSplit n).symm), ?_⟩
  unfold groundedSphereInducedCharge
  rw [integral_congr_ae (.of_forall hSplit), integral_sub hF₁ hF₂]
  have hFlux (z : 𝔼) (Q : ℝ) : (∫ n, F z Q n ∂ν) = sphereCoulombFlux Q 1 R z := by
    simp only [F, ν, sphereCoulombFlux, mul_one]
  rw [hFlux, hFlux, sphereCoulombFlux_outside one_pos hR hOutside,
    sphereCoulombFlux_inside one_pos hR hInside, div_one, zero_sub]

end Coelestis.Electromagnetism
