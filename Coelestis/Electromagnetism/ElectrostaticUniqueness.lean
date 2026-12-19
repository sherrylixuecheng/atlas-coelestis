import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import PDE.Common.Euclidean.CoordinateReflection

/-!
# Electrostatic uniqueness and grounded image charges (EL-18)

On a connected open three-dimensional domain, two classical potentials with the
same Laplacian have a harmonic difference. Green's first identity for this
difference is an explicit hypothesis, with a surface measure and outward normal
provided by the domain. Either matching potentials or matching normal derivatives
makes the boundary term vanish. Zero Dirichlet difference then fixes the constant,
whereas Neumann data determine the potential up to an additive constant.

For a grounded plane and for the exterior of a grounded sphere we verify the
boundary values and the locations of the fictitious poles of the Coulomb image
formulas. The results do not derive Green's identity, distributional
point-source normalization, or an unbounded-domain uniqueness principle.
-/

noncomputable section

open Set MeasureTheory
open scoped Laplacian

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Boundary pairing in Green's first identity for the potential tested against itself. -/
def electrostaticBoundaryPairing (Ω : Set 𝔼) (σ : Measure 𝔼) (normal : 𝔼 → 𝔼)
    (w : 𝔼 → ℝ) : ℝ :=
  ∫ x in frontier Ω, w x * fderiv ℝ w x (normal x) ∂σ

/-- Green's first identity, with the classical outward normal and surface measure supplied. -/
def electrostaticGreenIdentity (Ω : Set 𝔼) (σ : Measure 𝔼) (normal : 𝔼 → 𝔼)
    (w : 𝔼 → ℝ) : Prop :=
  (∫ x in Ω, ‖fderiv ℝ w x‖ ^ 2) + (∫ x in Ω, w x * (Δ w) x) =
    electrostaticBoundaryPairing Ω σ normal w

private theorem electrostatic_constant_of_zero_boundary_pairing
    {Ω : Set 𝔼} {σ : Measure 𝔼} {normal : 𝔼 → 𝔼} {u v : 𝔼 → ℝ}
    (hOpen : IsOpen Ω) (hConnected : IsPreconnected Ω)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hSource : EqOn (Δ u) (Δ v) Ω)
    (hEnergy : IntegrableOn (fun x ↦ ‖fderiv ℝ (u - v) x‖ ^ 2) Ω)
    (hGreen : electrostaticGreenIdentity Ω σ normal (u - v))
    (hPairing : electrostaticBoundaryPairing Ω σ normal (u - v) = 0) :
    ∃ c : ℝ, EqOn (u - v) (fun _ ↦ c) (closure Ω) := by
  have hDiff := hu.sub hv
  have hSourceZero : (∫ x in Ω, (u - v) x * (Δ (u - v)) x) = 0 := by
    rw [setIntegral_congr_fun hOpen.measurableSet
      (g := fun _ ↦ 0) (fun x hx ↦ ?_), integral_zero]
    rw [hu.contDiffAt.laplacian_sub hv.contDiffAt, Pi.sub_apply, hSource hx, sub_self, mul_zero]
  rw [electrostaticGreenIdentity, hSourceZero, add_zero, hPairing] at hGreen
  have hEnergyAE := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hEnergy).1 hGreen
  have hFDerivCont : Continuous (fderiv ℝ (u - v)) :=
    hDiff.continuous_fderiv (by norm_num)
  have hVanishing := Measure.eqOn_open_of_ae_eq hEnergyAE hOpen
    (hFDerivCont.norm.pow 2).continuousOn continuousOn_const
  obtain ⟨c, hc⟩ := hOpen.exists_is_const_of_fderiv_eq_zero hConnected
    (hDiff.differentiable (by norm_num)).differentiableOn (fun x hx ↦ by
      have hz : ‖fderiv ℝ (u - v) x‖ ^ 2 = 0 := hVanishing hx
      have hn : ‖fderiv ℝ (u - v) x‖ = 0 := by nlinarith
      exact norm_eq_zero.mp hn)
  exact ⟨c, (show EqOn (u - v) (fun _ ↦ c) Ω from fun x hx ↦ hc x hx).closure
    hDiff.continuous continuous_const⟩

/-- Coincident Poisson sources and Dirichlet data imply equality on the closed domain. -/
theorem electrostatic_dirichlet_unique {Ω : Set 𝔼} {σ : Measure 𝔼} {normal : 𝔼 → 𝔼}
    {u v : 𝔼 → ℝ} (hOpen : IsOpen Ω) (hConnected : IsPreconnected Ω)
    (hBoundary : (frontier Ω).Nonempty) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hSource : EqOn (Δ u) (Δ v) Ω) (hData : EqOn u v (frontier Ω))
    (hEnergy : IntegrableOn (fun x ↦ ‖fderiv ℝ (u - v) x‖ ^ 2) Ω)
    (hGreen : electrostaticGreenIdentity Ω σ normal (u - v)) :
    EqOn u v (closure Ω) := by
  have hPairing : electrostaticBoundaryPairing Ω σ normal (u - v) = 0 := by
    unfold electrostaticBoundaryPairing
    rw [setIntegral_congr_fun isClosed_frontier.measurableSet
      (g := fun _ ↦ 0) (fun x hx ↦ ?_), integral_zero]
    rw [Pi.sub_apply, hData hx, sub_self, zero_mul]
  obtain ⟨c, hc⟩ := electrostatic_constant_of_zero_boundary_pairing hOpen hConnected
    hu hv hSource hEnergy hGreen hPairing
  obtain ⟨b, hb⟩ := hBoundary
  have hcZero : c = 0 := by
    have hbDiff : u b - v b = c := hc (frontier_subset_closure hb)
    rwa [hData hb, sub_self, eq_comm] at hbDiff
  intro x hx
  exact sub_eq_zero.mp ((hc hx).trans hcZero)

/-- Coincident Poisson sources and outward derivatives fix the potential up to a constant. -/
theorem electrostatic_neumann_unique {Ω : Set 𝔼} {σ : Measure 𝔼} {normal : 𝔼 → 𝔼}
    {u v : 𝔼 → ℝ} (hOpen : IsOpen Ω) (hConnected : IsPreconnected Ω)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hSource : EqOn (Δ u) (Δ v) Ω)
    (hData : ∀ x ∈ frontier Ω, fderiv ℝ u x (normal x) = fderiv ℝ v x (normal x))
    (hEnergy : IntegrableOn (fun x ↦ ‖fderiv ℝ (u - v) x‖ ^ 2) Ω)
    (hGreen : electrostaticGreenIdentity Ω σ normal (u - v)) :
    ∃ c : ℝ, EqOn (u - v) (fun _ ↦ c) (closure Ω) := by
  refine electrostatic_constant_of_zero_boundary_pairing hOpen hConnected
    hu hv hSource hEnergy hGreen ?_
  unfold electrostaticBoundaryPairing
  rw [setIntegral_congr_fun isClosed_frontier.measurableSet
    (g := fun _ ↦ 0) (fun x hx ↦ ?_), integral_zero]
  rw [fderiv_sub (hu.differentiable (by norm_num) x) (hv.differentiable (by norm_num) x),
    sub_apply, hData x hx, sub_self, mul_zero]

/-- Image potential for a point charge on the positive side of a grounded coordinate plane. -/
def groundedPlanePotential (i : Fin 3) (q : ℝ) (y x : 𝔼) : ℝ :=
  q / dist x y - q / dist x (PDE.Common.coordinateReflection i y)

/-- The plane image lies in the negative half-space, and the plane potential is zero. -/
theorem grounded_plane_image (i : Fin 3) (q : ℝ) {y : 𝔼} (hy : 0 < y i) :
    PDE.Common.coordinateReflection i y i < 0 ∧
      ∀ x : 𝔼, x i = 0 → groundedPlanePotential i q y x = 0 := by
  refine ⟨by simpa using hy, fun x hx ↦ ?_⟩
  have hFixed : PDE.Common.coordinateReflection i x = x :=
    (PDE.Common.coordinateReflection_eq_self_iff i x).2 hx
  have hDist : dist x (PDE.Common.coordinateReflection i y) = dist x y := by
    nth_rw 1 [← hFixed]
    exact (PDE.Common.coordinateReflectionLinearIsometryEquiv i).dist_map x y
  simp [groundedPlanePotential, hDist]

/-- Exterior sphere image potential, using the Kelvin pole and charge -q R / dist y c. -/
def groundedSpherePotential (c : 𝔼) (R q : ℝ) (y x : 𝔼) : ℝ :=
  q / dist x y - (q * R / dist y c) / dist x (EuclideanGeometry.inversion c R y)

/-- The Kelvin image of an exterior source lies inside the sphere, with zero boundary potential. -/
theorem grounded_sphere_image (c : 𝔼) {R : ℝ} (q : ℝ) {y : 𝔼}
    (hR : 0 < R) (hy : R < dist y c) :
    dist (EuclideanGeometry.inversion c R y) c < R ∧
      ∀ x : 𝔼, dist x c = R → groundedSpherePotential c R q y x = 0 := by
  have hyPos : 0 < dist y c := hR.trans hy
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [EuclideanGeometry.dist_inversion_center,
      div_lt_iff₀ hyPos, pow_two]
    exact mul_lt_mul_of_pos_left hy hR
  have hxPos : 0 < dist x c := hx.symm ▸ hR
  have hFixed : EuclideanGeometry.inversion c R x = x := by
    rw [← hx, EuclideanGeometry.inversion_dist_center]
  have hRatio := EuclideanGeometry.dist_inversion_mul_dist_center_eq
    (R := R) (dist_pos.mp hxPos) (dist_pos.mp hyPos)
  rw [hFixed, hx] at hRatio
  have hScaled : dist x (EuclideanGeometry.inversion c R y) = dist x y * R / dist y c :=
    (eq_div_iff hyPos.ne').2 hRatio.symm
  rw [groundedSpherePotential, hScaled]
  have hxy : x ≠ y := fun h ↦ by rw [h] at hx; exact (ne_of_gt hy) hx
  field_simp [hyPos.ne', hR.ne', dist_ne_zero.mpr hxy]
  ring

end Coelestis.Electromagnetism
