import Coelestis.Elasticity.PrandtlTorqueSmoothSectionAssembly
import Coelestis.Elasticity.PrandtlWarpingReconstruction
import PDE.Spaces.Sobolev.Boundary.Trace.C1.Normal.Vanishing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# EA-19 · Prandtl data for torsion of a smooth convex bar

A supplied C³ Prandtl stress function that solves the Poisson equation on a
bounded open convex section and vanishes on its C¹ graph boundary yields the
native Saint–Venant torsion displacement on the open cylinder. Its smooth
Prandtl shear representative has zero lateral traction against the native
outward unit normal. The torque of the actual displacement is twice the
integral of the Prandtl function. The reconstruction concerns the interior;
the lateral trace is taken using its smooth stress representative.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open MeasureTheory Set SobolevSpace.Boundary SobolevSpace.Trace.C1
open scoped Topology
open ContinuumMechanics.Korn ContinuumMechanics.Torsion ContinuumMechanics.NavierLame

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V₃" => Fin 3 → ℝ
local notation "sectionCoords" => (MeasurableEquiv.trans
    (MeasurableEquiv.symm (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
    (MeasurableEquiv.finTwoArrow (α := ℝ)))
local notation "e" => fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)

/-- Cross-section projection of the native Cartesian displacement coordinates. -/
noncomputable def prandtlSectionProjection : V₃ →L[ℝ] E₂ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 => ContinuousLinearMap.proj i.castSucc)

private lemma prandtl_section_projection_apply (x : V₃) (i : Fin 2) :
    prandtlSectionProjection x i = x i.castSucc := rfl

private lemma prandtl_section_projection_single₀ :
    prandtlSectionProjection (Pi.single (0 : Fin 3) (1 : ℝ)) = e 0 := by
  ext i
  fin_cases i <;> norm_num [prandtl_section_projection_apply, Pi.single_apply, PiLp.single_apply]

private lemma prandtl_section_projection_single₁ :
    prandtlSectionProjection (Pi.single (1 : Fin 3) (1 : ℝ)) = e 1 := by
  ext i
  fin_cases i <;> norm_num [prandtl_section_projection_apply, Pi.single_apply, PiLp.single_apply]

private lemma prandtl_section_projection_single₂ :
    prandtlSectionProjection (Pi.single (2 : Fin 3) (1 : ℝ)) = 0 := by
  ext i
  fin_cases i <;> norm_num [prandtl_section_projection_apply, Pi.single_apply]

private lemma prandtl_pd_lift {f : E₂ → ℝ} (hf : Differentiable ℝ f) (x : V₃) (i : Fin 3) :
    pd (f ∘ prandtlSectionProjection) i x =
      fderiv ℝ f (prandtlSectionProjection x) (prandtlSectionProjection (Pi.single i 1)) := by
  unfold pd
  rw [((hf (prandtlSectionProjection x)).hasFDerivAt.comp x
    prandtlSectionProjection.hasFDerivAt).fderiv]
  rfl

private lemma prandtl_section_projection_pt (p : E₂) :
    prandtlSectionProjection (pt (sectionCoords p)) = p := by
  ext i
  fin_cases i <;> rfl

private lemma prandtl_shear_normal_zero_on_frontier {Ω : Set E₂}
    (hOpen : IsOpen Ω) (hBounded : Bornology.IsBounded Ω) (hGraph : HasC1GraphBoundary Ω)
    (Φ : E₂ → ℝ) (hΦ : Differentiable ℝ Φ) (hZero : EqOn Φ 0 (frontier Ω)) :
    letI := hGraph.c1ExtensionAtlas hOpen hBounded
    ∀ p : frontier Ω,
      fderiv ℝ Φ p (e 1) * (outwardUnitNormal (Ω := Ω) p) 0 -
        fderiv ℝ Φ p (e 0) * (outwardUnitNormal (Ω := Ω) p) 1 = 0 := by
  let := hGraph.c1ExtensionAtlas hOpen hBounded
  intro p
  let L := fderiv ℝ Φ p
  let g := (InnerProductSpace.toDual ℝ E₂).symm L
  let n := outwardUnitNormal (Ω := Ω) p
  let s := inner ℝ g n
  have hGrad : g = s • n := gradient_eq_normal_smul_of_vanishing_on_frontier p.property
    (hΦ p).hasFDerivAt (Filter.Eventually.of_forall fun y hy => hZero hy)
  have hComponent (i : Fin 2) : L (e i) = s * n i := by
    calc
      L (e i) = inner ℝ g (e i) := by
        rw [← InnerProductSpace.toDual_apply_apply]
        change L (e i) = ((InnerProductSpace.toDual ℝ E₂) ((InnerProductSpace.toDual ℝ E₂).symm L)) (e i)
        exact (congrArg (fun K : E₂ →L[ℝ] ℝ => K (e i))
          ((InnerProductSpace.toDual ℝ E₂).apply_symm_apply L)).symm
      _ = g i := by simp [EuclideanSpace.inner_single_right]
      _ = s * n i := congrArg (fun y : E₂ => y i) hGrad
  change L (e 1) * n 0 - L (e 0) * n 1 = 0
  rw [hComponent 1, hComponent 0]
  ring

/-- For supplied Prandtl Poisson data, the reconstructed native bar displacement
is in interior equilibrium, its stress trace is traction-free laterally, and its
actual torque is twice the Prandtl integral. -/
theorem prandtl_smooth_convex_bar {Ω : Set E₂} (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω)
    (hBounded : Bornology.IsBounded Ω) (hGraph : HasC1GraphBoundary Ω)
    (μ α : ℝ) (hμ : μ ≠ 0) (hα : α ≠ 0) (Φ : E₂ → ℝ) (hΦ : ContDiff ℝ 3 Φ)
    (hZero : EqOn Φ 0 (frontier Ω))
    (hPoisson : ∀ p ∈ Ω,
      fderiv ℝ (fun y => fderiv ℝ Φ y (e 0)) p (e 0) +
        fderiv ℝ (fun y => fderiv ℝ Φ y (e 1)) p (e 1) = -2 * μ * α) :
    ∃ ψ : V₃ → ℝ, ContDiffOn ℝ 3 ψ (prandtlSectionProjection ⁻¹' Ω) ∧
      (∀ x ∈ prandtlSectionProjection ⁻¹' Ω, pd ψ 2 x = 0 ∧ planeLap ψ x = 0 ∧
        2 * μ * strain (disp α ψ) 0 2 x = fderiv ℝ Φ (prandtlSectionProjection x) (e 1) ∧
        2 * μ * strain (disp α ψ) 1 2 x = -fderiv ℝ Φ (prandtlSectionProjection x) (e 0) ∧
        ∀ (lam : ℝ) (i : Fin 3), res lam μ (disp α ψ) i x = 0) ∧
      (letI := hGraph.c1ExtensionAtlas hOpen hBounded
       ∀ p : frontier Ω,
         fderiv ℝ Φ p (e 1) * (outwardUnitNormal (Ω := Ω) p) 0 -
           fderiv ℝ Φ p (e 0) * (outwardUnitNormal (Ω := Ω) p) 1 = 0) ∧
      torque (fun x => 2 * μ * strain (disp α ψ) 0 2 x)
        (fun x => 2 * μ * strain (disp α ψ) 1 2 x) (sectionCoords '' Ω) = 2 * ∫ p in Ω, Φ p := by
  let liftΦ : V₃ → ℝ := Φ ∘ prandtlSectionProjection
  let U := prandtlSectionProjection ⁻¹' Ω
  have hUOpen : IsOpen U := hOpen.preimage prandtlSectionProjection.continuous
  have hUConvex : Convex ℝ U := hConvex.linear_preimage prandtlSectionProjection.toLinearMap
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have hΦDiff : Differentiable ℝ Φ := hΦ1.differentiable one_ne_zero
  have hLift : ContDiffOn ℝ 3 liftΦ U := (hΦ.comp prandtlSectionProjection.contDiff).contDiffOn
  have hDx : pd liftΦ 0 = (fun x => fderiv ℝ Φ (prandtlSectionProjection x) (e 0)) := by
    funext x
    rw [prandtl_pd_lift hΦDiff, prandtl_section_projection_single₀]
  have hDy : pd liftΦ 1 = (fun x => fderiv ℝ Φ (prandtlSectionProjection x) (e 1)) := by
    funext x
    rw [prandtl_pd_lift hΦDiff, prandtl_section_projection_single₁]
  have hAxial (x : V₃) (_ : x ∈ U) : pd liftΦ 2 x = 0 := by
    rw [prandtl_pd_lift hΦDiff, prandtl_section_projection_single₂, map_zero]
  have hDerivDiff (j : Fin 2) : Differentiable ℝ (fun p => fderiv ℝ Φ p (e j)) :=
    ((hΦ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply contDiff_const).differentiable
      one_ne_zero
  have hPoissonLift (x : V₃) (hx : x ∈ U) : planeLap liftΦ x = -2 * μ * α := by
    rw [planeLap, hDx, hDy]
    change pd ((fun p => fderiv ℝ Φ p (e 0)) ∘ prandtlSectionProjection) 0 x +
      pd ((fun p => fderiv ℝ Φ p (e 1)) ∘ prandtlSectionProjection) 1 x = _
    rw [prandtl_pd_lift (hDerivDiff 0), prandtl_pd_lift (hDerivDiff 1),
      prandtl_section_projection_single₀, prandtl_section_projection_single₁]
    exact hPoisson (prandtlSectionProjection x) hx
  obtain ⟨ψ, hψ, hWarp⟩ := prandtl_reconstructs_torsion_warping hUConvex hUOpen μ α hμ hα
    liftΦ hLift hAxial hPoissonLift
  have hStress (x : V₃) (hx : x ∈ U) : pd ψ 2 x = 0 ∧ planeLap ψ x = 0 ∧
      2 * μ * strain (disp α ψ) 0 2 x = fderiv ℝ Φ (prandtlSectionProjection x) (e 1) ∧
      2 * μ * strain (disp α ψ) 1 2 x = -fderiv ℝ Φ (prandtlSectionProjection x) (e 0) ∧
      ∀ (lam : ℝ) (i : Fin 3), res lam μ (disp α ψ) i x = 0 := by
    simpa only [hDx, hDy] using hWarp x hx
  refine ⟨ψ, hψ, hStress, prandtl_shear_normal_zero_on_frontier hOpen hBounded hGraph Φ hΦDiff hZero, ?_⟩
  rw [← prandtl_torque_smooth_section hOpen hBounded hGraph Φ hΦ1 hZero]
  unfold torque
  refine setIntegral_congr_fun ((sectionCoords).measurableSet_image.mpr hOpen.measurableSet) ?_
  rintro _ ⟨p, hp, rfl⟩
  let q := sectionCoords p
  let x := pt q
  have hPt : pt (sectionCoords p) ∈ U := by
    change prandtlSectionProjection (pt (sectionCoords p)) ∈ Ω
    rwa [prandtl_section_projection_pt]
  have hInterior := hStress _ hPt
  change q.1 * (2 * μ * strain (disp α ψ) 1 2 x) -
      q.2 * (2 * μ * strain (disp α ψ) 0 2 x) =
    q.1 * (-fderiv ℝ Φ ((sectionCoords).symm (x 0, x 1)) (e 0)) -
      q.2 * fderiv ℝ Φ ((sectionCoords).symm (x 0, x 1)) (e 1)
  have hInverse : (sectionCoords).symm (x 0, x 1) = p :=
    MeasurableEquiv.symm_apply_apply sectionCoords p
  rw [hInverse]
  dsimp only [x, q]
  rw [hInterior.2.2.1, hInterior.2.2.2.1, prandtl_section_projection_pt]

end Coelestis.Elasticity
