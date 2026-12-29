import Coelestis.ContinuumMechanics.HelmholtzKelvinStokes

/-!
# FL-07 · Equal vortex strength for disk caps connected by a periodic wall

Two separately parametrized unit disk patches are connected by a C² side
wall whose angular parameter ranges from zero to 2π. The two wall edges
at those angles have the same positions. The curl of the C¹ velocity is
tangent to the wall, expressed by a zero signed wall flux density. Both
cap boundaries match the end circles in the same increasing angular
orientation.

Rectangle Stokes gives equality of the end circulations. The seam
integrands agree by differentiating the matching edge curves on the
interior of the axial interval. Disk Stokes gives the flux of each cap
as circulation. The cap and wall tangents agree along the respective
matched boundary curves by differentiating their positional equality.
Endpoint changes do not affect the line integrals.

This result uses only the separate surface parametrizations and the
periodic seam. No solid tube extension, injectivity or seam tangency is
needed. Time evolution of these surfaces is a separate question.

Catalogue parent: FL-07. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Coelestis.Plasma MeasureTheory Set Filter
open scoped Matrix Topology

local notation "R3" => (Fin 3 → ℝ)

/-- Pullback of the signed curl flux density to a surface parameter plane. -/
noncomputable def vortexWallFluxDensity (u : R3 → R3) (S : ℝ × ℝ → R3)
    (p : ℝ × ℝ) : ℝ :=
  (materialFluxFrame (cartesianCurl (patchDeformationMatrix (fderiv ℝ u (S p))))
    (fderiv ℝ S p (1, 0)) (fderiv ℝ S p (0, 1))).det

/-- Circulation in the direction of increasing angle at an axial label. -/
noncomputable def vortexWallCirculation (u : R3 → R3) (S : ℝ × ℝ → R3) (s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), u (S (s, θ)) ⬝ᵥ fderiv ℝ S (s, θ) (0, 1)

/-- Curl flux through an independently parametrized unit disk with its
increasing-angle boundary orientation. -/
noncomputable def vortexDiskFlux (u : R3 → R3) (P : ℝ × ℝ → R3) : ℝ :=
  ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
    vortexWallFluxDensity u (polarPatch P) (r, θ)

private theorem vortexWall_axial_hasDerivAt (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S)
    (s θ : ℝ) :
    HasDerivAt (fun x : ℝ => S (x, θ)) (fderiv ℝ S (s, θ) (1, 0)) s :=
  (hS (s, θ)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s θ))

private theorem vortexWall_angular_hasDerivAt (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S)
    (s θ : ℝ) :
    HasDerivAt (fun y : ℝ => S (s, y)) (fderiv ℝ S (s, θ) (0, 1)) θ :=
  (hS (s, θ)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ s).prodMk (hasDerivAt_id' θ))

/-- The periodic seam contributes no net circulation to the rectangle
boundary. If the wall has zero curl flux, the two end circulations agree. -/
theorem periodic_vortex_wall_circulation_eq (u : R3 → R3) (hu : ContDiff ℝ 1 u)
    (S : ℝ × ℝ → R3) (hS : ContDiff ℝ 2 S) (s₀ s₁ : ℝ) (hOrder : s₀ ≤ s₁)
    (hSeam : ∀ s ∈ Icc s₀ s₁, S (s, 0) = S (s, 2 * Real.pi))
    (hWall : ∀ s ∈ Icc s₀ s₁, ∀ θ ∈ Icc 0 (2 * Real.pi),
      vortexWallFluxDensity u S (s, θ) = 0) :
    vortexWallCirculation u S s₀ = vortexWallCirculation u S s₁ := by
  have hSd := hS.differentiable (by norm_num)
  have hSeamIntegral :
      (∫ s in s₀..s₁, u (S (s, 0)) ⬝ᵥ fderiv ℝ S (s, 0) (1, 0)) =
        ∫ s in s₀..s₁, u (S (s, 2 * Real.pi)) ⬝ᵥ fderiv ℝ S (s, 2 * Real.pi) (1, 0) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hOrder
    intro s hs
    have hNear : (fun x => S (x, 0)) =ᶠ[𝓝 s] (fun x => S (x, 2 * Real.pi)) := by
      have hInterior : ∀ᶠ x in 𝓝 s, x ∈ Ioo s₀ s₁ := isOpen_Ioo.mem_nhds hs
      exact hInterior.mono fun x hx => hSeam x (Ioo_subset_Icc_self hx)
    have hSame := ((vortexWall_axial_hasDerivAt S hSd s 0).congr_of_eventuallyEq hNear.symm).unique
      (vortexWall_axial_hasDerivAt S hSd s (2 * Real.pi))
    dsimp only
    rw [hSeam s (Ioo_subset_Icc_self hs), hSame]
  have hZero : (∫ s in s₀..s₁, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      vortexWallFluxDensity u S (s, θ)) = 0 := by
    calc
      _ = ∫ _ : ℝ in s₀..s₁, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hOrder] at hs
        calc
          _ = ∫ _ : ℝ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro θ hθ
            rw [uIcc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)] at hθ
            exact hWall s hs θ hθ
          _ = 0 := by simp
      _ = 0 := by simp
  have h := stokes_rectangle u hu S hS s₀ s₁ 0 (2 * Real.pi)
  change (∫ s in s₀..s₁, ∫ θ in (0 : ℝ)..(2 * Real.pi),
    vortexWallFluxDensity u S (s, θ)) = _ at h
  rw [hZero, hSeamIntegral, sub_self, zero_add] at h
  exact (sub_eq_zero.mp h.symm).symm

private theorem vortexDiskFlux_eq_wallCirculation
    (u : R3 → R3) (hu : ContDiff ℝ 1 u) (P S : ℝ × ℝ → R3)
    (hP : ContDiff ℝ 2 P) (hS : ContDiff ℝ 2 S) (s : ℝ)
    (hCap : ∀ θ ∈ Icc 0 (2 * Real.pi), polarPatch P (1, θ) = S (s, θ)) :
    vortexDiskFlux u P = vortexWallCirculation u S s := by
  have hPolar : ContDiff ℝ 2 (polarPatch P) :=
    hP.comp ((contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
      (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)))
  have hDisk := stokes_disk u hu (polarPatch P) hPolar
    (fun r => by simp [polarPatch, Real.cos_two_pi, Real.sin_two_pi])
    (fun θ => by simp [polarPatch])
  calc
    vortexDiskFlux u P = ∫ θ in (0 : ℝ)..(2 * Real.pi),
        u (polarPatch P (1, θ)) ⬝ᵥ fderiv ℝ (polarPatch P) (1, θ) (0, 1) := hDisk
    _ = vortexWallCirculation u S s := by
      unfold vortexWallCirculation
      apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
      intro θ hθ
      have hNear : (fun y => polarPatch P (1, y)) =ᶠ[𝓝 θ] (fun y => S (s, y)) := by
        have hInterior : ∀ᶠ y in 𝓝 θ, y ∈ Ioo 0 (2 * Real.pi) := isOpen_Ioo.mem_nhds hθ
        exact hInterior.mono fun y hy => hCap y (Ioo_subset_Icc_self hy)
      have hPDer := vortexWall_angular_hasDerivAt (polarPatch P)
        (hPolar.differentiable (by norm_num)) 1 θ
      have hSDer := vortexWall_angular_hasDerivAt S (hS.differentiable (by norm_num)) s θ
      have hSame := (hPDer.congr_of_eventuallyEq hNear.symm).unique hSDer
      dsimp only
      rw [hCap θ (Ioo_subset_Icc_self hθ), hSame]

/-- The fluxes through two independent disk caps agree when they match
the oriented end circles of a periodic wall tangent to the curl. -/
theorem helmholtz_periodic_wall_disk_flux_eq (u : R3 → R3) (hu : ContDiff ℝ 1 u)
    (S P₀ P₁ : ℝ × ℝ → R3) (hS : ContDiff ℝ 2 S)
    (hP₀ : ContDiff ℝ 2 P₀) (hP₁ : ContDiff ℝ 2 P₁)
    (s₀ s₁ : ℝ) (hOrder : s₀ ≤ s₁)
    (hSeam : ∀ s ∈ Icc s₀ s₁, S (s, 0) = S (s, 2 * Real.pi))
    (hWall : ∀ s ∈ Icc s₀ s₁, ∀ θ ∈ Icc 0 (2 * Real.pi),
      vortexWallFluxDensity u S (s, θ) = 0)
    (hCap₀ : ∀ θ ∈ Icc 0 (2 * Real.pi), polarPatch P₀ (1, θ) = S (s₀, θ))
    (hCap₁ : ∀ θ ∈ Icc 0 (2 * Real.pi), polarPatch P₁ (1, θ) = S (s₁, θ)) :
    vortexDiskFlux u P₀ = vortexDiskFlux u P₁ := by
  exact (vortexDiskFlux_eq_wallCirculation u hu P₀ S hP₀ hS s₀ hCap₀).trans
    ((periodic_vortex_wall_circulation_eq u hu S hS s₀ s₁ hOrder hSeam hWall).trans
      (vortexDiskFlux_eq_wallCirculation u hu P₁ S hP₁ hS s₁ hCap₁).symm)

end Coelestis.ContinuumMechanics
