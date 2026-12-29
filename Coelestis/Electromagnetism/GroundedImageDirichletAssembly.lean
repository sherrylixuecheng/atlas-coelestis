import Coelestis.Electromagnetism.Earnshaw
import Coelestis.Electromagnetism.ElectrostaticUniqueness

/-!
# Grounded electrostatic images with decay at infinity (EL-18)

A regular correction to the Coulomb pole is harmonic on the domain, continuous on its
closure, prescribed on the boundary, and vanishes along the closure at infinity.
Truncate the closure by a large ball. A quadratic perturbation moves each extremum of
a harmonic difference to the physical boundary or to the truncating sphere. The
decay assumption controls the latter, proving uniqueness without an energy integral.
For a grounded coordinate plane and the exterior of a grounded sphere, the registered
image formulas realize the unique correction. The point-source strength is fixed
through the prescribed Coulomb pole; the weak Poisson equation is outside this scope.
-/

noncomputable section

open Filter InnerProductSpace Metric Set
open scoped Laplacian Topology

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Classical Dirichlet data for the regular correction, with decay relative to the closed domain. -/
structure GroundedCoulombCorrection (Ω : Set 𝔼) (pole w : 𝔼 → ℝ) : Prop where
  harmonic : HarmonicOnNhd w Ω
  continuous : ContinuousOn w (closure Ω)
  boundary : EqOn w (fun x ↦ -pole x) (frontier Ω)
  decay : Tendsto w (cocompact 𝔼 ⊓ 𝓟 (closure Ω)) (𝓝 0)

-- Apply the local-minimum obstruction to the downward quadratic perturbation on the truncation.
private theorem nonneg_on_closure_of_harmonic_decay {Ω : Set 𝔼} {w : 𝔼 → ℝ}
    (hOpen : IsOpen Ω) (hHarmonic : HarmonicOnNhd w Ω)
    (hContinuous : ContinuousOn w (closure Ω)) (hBoundary : ∀ x ∈ frontier Ω, 0 ≤ w x)
    (hDecay : Tendsto w (cocompact 𝔼 ⊓ 𝓟 (closure Ω)) (𝓝 0))
    {x : 𝔼} (hx : x ∈ closure Ω) : 0 ≤ w x := by
  by_contra! hNeg
  let ε := -w x / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hEventually : ∀ᶠ z in cocompact 𝔼 ⊓ 𝓟 (closure Ω), w z > -ε :=
    hDecay.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hε))
  obtain ⟨s, hs, t, ht, hst⟩ := mem_inf_iff_superset.mp hEventually
  obtain ⟨K, hCompact, hKs⟩ := mem_cocompact.mp hs
  obtain ⟨A, hKA⟩ := hCompact.isBounded.subset_closedBall (0 : 𝔼)
  let R := max A ‖x‖ + 1
  have hxR : ‖x‖ < R := lt_of_le_of_lt (le_max_right A ‖x‖) (lt_add_one _)
  have hAR : A < R := lt_of_le_of_lt (le_max_left A ‖x‖) (lt_add_one _)
  let D := closure Ω ∩ closedBall (0 : 𝔼) R
  have hD : IsCompact D := (isCompact_closedBall 0 R).inter_left isClosed_closure
  have hxD : x ∈ D := ⟨hx, mem_closedBall_zero_iff.mpr hxR.le⟩
  let δ := ε / (R ^ 2 + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδR : δ * R ^ 2 < ε := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < R ^ 2 + 1)]
    nlinarith
  let b : 𝔼 → ℝ := fun z ↦ δ * ‖z‖ ^ 2
  have hb : ContDiff ℝ 2 b := contDiff_const.mul (contDiff_norm_sq ℝ)
  let g := w - b
  obtain ⟨z, hz, hMin⟩ := hD.exists_isMinOn ⟨x, hxD⟩
    ((hContinuous.mono inter_subset_left).sub hb.continuous.continuousOn)
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz.2
  have hbz : b z < ε := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg z) hzR 2) hδ.le).trans_lt hδR
  have hbx : 0 ≤ b x := mul_nonneg hδ.le (sq_nonneg _)
  have hcomp : w z - b z ≤ w x - b x := hMin hxD
  have hzValue : w z < -ε := by dsimp [ε] at hbz ⊢; linarith
  have hzΩ : z ∈ Ω := by
    by_contra hzNot
    have hzBoundary : z ∈ frontier Ω := by
      change z ∈ closure Ω \ interior Ω
      exact ⟨hz.1, fun hi ↦ hzNot (interior_subset hi)⟩
    linarith [hBoundary z hzBoundary]
  have hzInside : ‖z‖ < R := by
    apply lt_of_le_of_ne hzR
    intro hEq
    have hzK : z ∉ K := by
      intro hzK
      have hzA := mem_closedBall_zero_iff.mp (hKA hzK)
      rw [hEq] at hzA
      exact hAR.not_ge hzA
    have hzt : z ∈ t := (mem_principal.mp ht) hz.1
    exact (not_lt_of_ge hzValue.le) (hst ⟨hKs hzK, hzt⟩)
  have hZInterior : Ω ∩ ball (0 : 𝔼) R ∈ 𝓝 z :=
    (hOpen.inter isOpen_ball).mem_nhds ⟨hzΩ, mem_ball_zero_iff.mpr hzInside⟩
  have hLocalMin : IsLocalMin g z := hMin.isLocalMin (mem_of_superset hZInterior
    (fun a ha ↦ ⟨subset_closure ha.1, ball_subset_closedBall ha.2⟩))
  have hwz := hHarmonic z hzΩ
  have hLap := laplacian_nonneg_of_isLocalMin (hwz.1.sub hb.contDiffAt) hLocalMin
  have hwLap : Δ w z = 0 := hwz.2.eq_of_nhds
  have hbLap : Δ b z = 2 * δ * Module.finrank ℝ 𝔼 := by
    simpa only [b, sub_zero] using laplacian_normSq_sub δ (0 : 𝔼) z
  change 0 ≤ Δ (w - b) z at hLap
  rw [hwz.1.laplacian_sub hb.contDiffAt, hwLap, hbLap] at hLap
  have hDim : (0 : ℝ) < Module.finrank ℝ 𝔼 := Nat.cast_pos.mpr Module.finrank_pos
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hδ) hDim]

/-- Two decaying regular corrections with the same boundary data coincide on the closed domain. -/
theorem grounded_coulomb_correction_unique {Ω : Set 𝔼} {pole u v : 𝔼 → ℝ}
    (hOpen : IsOpen Ω) (hu : GroundedCoulombCorrection Ω pole u)
    (hv : GroundedCoulombCorrection Ω pole v) : EqOn u v (closure Ω) := by
  intro x hx
  have hNonneg (a b : 𝔼 → ℝ) (ha : GroundedCoulombCorrection Ω pole a)
      (hb : GroundedCoulombCorrection Ω pole b) : 0 ≤ (a - b) x := by
    apply nonneg_on_closure_of_harmonic_decay hOpen (ha.harmonic.sub hb.harmonic)
      (ha.continuous.sub hb.continuous) _ _ hx
    · intro z hz
      simp only [Pi.sub_apply, ha.boundary hz, hb.boundary hz, sub_self, le_refl]
    · simpa only [Pi.sub_def, sub_self] using ha.decay.sub hb.decay
  exact le_antisymm (sub_nonneg.mp (hNonneg v u hv hu)) (sub_nonneg.mp (hNonneg u v hu hv))

-- The image pole is outside the closed physical domain. Its Coulomb field is therefore
-- a harmonic correction on the whole domain, including at the physical source.
private theorem correction_of_image_pole {Ω : Set 𝔼} {pole : 𝔼 → ℝ} {a : 𝔼} (q : ℝ)
    (ha : a ∉ closure Ω) (hBoundary : EqOn (fun x ↦ q / dist x a)
      (fun x ↦ -pole x) (frontier Ω)) :
    GroundedCoulombCorrection Ω pole (fun x ↦ q / dist x a) := by
  have hHarmonic : HarmonicOnNhd (fun x ↦ q / dist x a) (closure Ω) := by
    intro z hz
    have hne : z ≠ a := fun h ↦ ha (h ▸ hz)
    simpa only [div_eq_mul_inv, dist_eq_norm] using harmonicAt_inv_norm_sub q hne
  refine ⟨hHarmonic.mono subset_closure, hHarmonic.continuousOn, hBoundary, ?_⟩
  have hInv := tendsto_inv_atTop_zero.comp (tendsto_dist_right_cocompact_atTop a)
  have hZero : Tendsto (fun x ↦ q / dist x a) (cocompact 𝔼) (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using hInv.const_mul q
  exact hZero.mono_left inf_le_left

/-- The plane image gives the unique regular correction to a Coulomb pole above a grounded plane. -/
theorem grounded_plane_image_dirichlet (i : Fin 3) (q : ℝ) {y : 𝔼} (hy : 0 < y i) :
    let Ω : Set 𝔼 := {x | 0 < x i}
    let pole : 𝔼 → ℝ := fun x ↦ q / dist x y
    let image := groundedPlanePotential i q y - pole
    GroundedCoulombCorrection Ω pole image ∧
      ∀ w, GroundedCoulombCorrection Ω pole w → EqOn w image (closure Ω) := by
  dsimp only
  have hCoord : Continuous (fun x : 𝔼 ↦ x i) := (EuclideanSpace.proj i).continuous
  have hOpen : IsOpen {x : 𝔼 | 0 < x i} := isOpen_lt continuous_const hCoord
  obtain ⟨hImage, hGround⟩ := grounded_plane_image i q hy
  have hAway : PDE.Common.coordinateReflection i y ∉ closure {x : 𝔼 | 0 < x i} :=
    fun h ↦ hImage.not_ge (closure_lt_subset_le continuous_const hCoord h)
  have hCorrection : (groundedPlanePotential i q y - (fun x ↦ q / dist x y)) =
      fun x ↦ (-q) / dist x (PDE.Common.coordinateReflection i y) := by
    funext x
    dsimp [groundedPlanePotential]
    rw [neg_div]
    ring
  have hClass : GroundedCoulombCorrection {x : 𝔼 | 0 < x i} (fun x ↦ q / dist x y)
      (groundedPlanePotential i q y - (fun x ↦ q / dist x y)) := by
    rw [hCorrection]
    apply correction_of_image_pole _ hAway
    intro x hx
    have hPlane : x i = 0 := (frontier_lt_subset_eq continuous_const hCoord hx).symm
    have hZero := hGround x hPlane
    unfold groundedPlanePotential at hZero
    simpa only [neg_div] using congrArg Neg.neg (sub_eq_zero.mp hZero).symm
  exact ⟨hClass, fun _ hw ↦ grounded_coulomb_correction_unique hOpen hw hClass⟩

/-- The Kelvin image gives the unique regular correction to a Coulomb pole outside a grounded sphere. -/
theorem grounded_sphere_image_dirichlet (c : 𝔼) {R : ℝ} (q : ℝ) {y : 𝔼}
    (hR : 0 < R) (hy : R < dist y c) :
    let Ω : Set 𝔼 := {x | R < dist x c}
    let pole : 𝔼 → ℝ := fun x ↦ q / dist x y
    let image := groundedSpherePotential c R q y - pole
    GroundedCoulombCorrection Ω pole image ∧
      ∀ w, GroundedCoulombCorrection Ω pole w → EqOn w image (closure Ω) := by
  dsimp only
  have hDist : Continuous (fun x : 𝔼 ↦ dist x c) := continuous_id.dist continuous_const
  have hOpen : IsOpen {x : 𝔼 | R < dist x c} := isOpen_lt continuous_const hDist
  obtain ⟨hImage, hGround⟩ := grounded_sphere_image c q hR hy
  have hAway : EuclideanGeometry.inversion c R y ∉ closure {x : 𝔼 | R < dist x c} :=
    fun h ↦ hImage.not_ge (closure_lt_subset_le continuous_const hDist h)
  have hCorrection : (groundedSpherePotential c R q y - (fun x ↦ q / dist x y)) =
      fun x ↦ (-(q * R / dist y c)) / dist x (EuclideanGeometry.inversion c R y) := by
    funext x
    dsimp [groundedSpherePotential]
    rw [neg_div]
    ring
  have hClass : GroundedCoulombCorrection {x : 𝔼 | R < dist x c} (fun x ↦ q / dist x y)
      (groundedSpherePotential c R q y - (fun x ↦ q / dist x y)) := by
    rw [hCorrection]
    apply correction_of_image_pole _ hAway
    intro x hx
    have hSphere : dist x c = R := (frontier_lt_subset_eq continuous_const hDist hx).symm
    have hZero := hGround x hSphere
    unfold groundedSpherePotential at hZero
    simpa only [neg_div] using congrArg Neg.neg (sub_eq_zero.mp hZero).symm
  exact ⟨hClass, fun _ hw ↦ grounded_coulomb_correction_unique hOpen hw hClass⟩

end Coelestis.Electromagnetism
