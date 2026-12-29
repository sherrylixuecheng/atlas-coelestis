import Coelestis.Elasticity.PrandtlSmoothConvexBarAssembly
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# EA-19 · Circular Prandtl paraboloid with nonzero interior shear

With μ=α=1 on the unit disk, the Prandtl function `(1−‖p‖²)/2` gives
native shear (0,1/2) at (1/2,0,0). Its smooth stress trace has zero
normal traction at the rim point (1,0).
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology
open SobolevSpace.Boundary SobolevSpace.Trace.C1 SobolevSpace.Trace.HalfSpace
open ContinuumMechanics.Korn ContinuumMechanics.Torsion

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "T" => EuclideanSpace ℝ (Fin 1)
local notation "V₃" => Fin 3 → ℝ

-- The disk chart uses the spherical graph construction in FrankSaddleSplayRegion.
private theorem prandtl_disk_graph : HasC1GraphBoundary (ball (0 : E₂) 1) := by
  intro x hx
  have hNorm : ‖x‖ = 1 := by
    rwa [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] at hx
  let v : Fin 2 → E₂ := fun _ => x
  have hOrth : Orthonormal ℝ (({1} : Set (Fin 2)).domRestrict v) :=
    ⟨fun _ => hNorm, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := hOrth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hBasis : b 1 = x := hb 1 rfl
  have hRepr : b.repr x = EuclideanSpace.single 1 1 := by
    rw [← hBasis, b.repr_self]
  let R : E₂ ≃ₗᵢ[ℝ] E₂ := b.repr.trans (LinearIsometryEquiv.neg ℝ)
  let e : E₂ ≃L[ℝ] T × ℝ :=
    R.toContinuousLinearEquiv.trans tangentialNormalContinuousLinearEquiv
  have hFst (y : E₂) (i : Fin 1) : (e y).1 i = R y i.castSucc :=
    splitTangentialNormal_fst_apply (R y) i
  have hSnd (y : E₂) : (e y).2 = R y 1 := splitTangentialNormal_snd (R y)
  have hR : R x = -(EuclideanSpace.single 1 1 : E₂) := by
    simp [R, hRepr]
  have hFst0 : (e x).1 = 0 := by
    ext i
    rw [hFst, hR]
    have hi : i.castSucc ≠ (1 : Fin 2) := Fin.castSucc_ne_last i
    simp [hi]
  have hSnd0 : (e x).2 = -1 := by
    simp [hSnd, hR]
  have hSplit (y : E₂) : ‖y‖ ^ 2 = ‖(e y).1‖ ^ 2 + (e y).2 ^ 2 := by
    rw [← R.norm_map, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_one, hFst, hSnd]; rfl
  let g : T → ℝ := fun z => -Real.sqrt (1 - ‖z‖ ^ 2)
  refine ⟨e, g, ?_, by simp [g, hFst0, hSnd0], ?_⟩
  · apply ContDiffAt.neg
    apply ContDiffAt.sqrt ((contDiffAt_const (c := (1 : ℝ))).sub
      (contDiff_norm_sq ℝ).contDiffAt)
    simp [hFst0]
  have hTangential : ∀ᶠ y in 𝓝 x, ‖(e y).1‖ < 1 :=
    ((e.continuous.fst.norm).continuousAt.eventually_lt continuousAt_const) (by simp [hFst0])
  have hNormal : ∀ᶠ y in 𝓝 x, (e y).2 < 0 :=
    ((e.continuous.snd).continuousAt.eventually_lt continuousAt_const) (by simp [hSnd0])
  filter_upwards [hTangential, hNormal] with y hyTan hyNorm
  have ht : 0 ≤ 1 - ‖(e y).1‖ ^ 2 :=
    sub_nonneg.mpr (by simpa using ((sq_lt_sq₀ (norm_nonneg (e y).1) zero_le_one).mpr hyTan).le)
  have hs := Real.sq_sqrt ht
  have hsq : ‖y‖ < 1 ↔ ‖y‖ ^ 2 < 1 := by
    simp
  rw [mem_ball_zero_iff, hsq, hSplit]
  change _ ↔ -Real.sqrt (1 - ‖(e y).1‖ ^ 2) < (e y).2
  constructor
  · intro h
    by_contra! hle
    have hh : Real.sqrt (1 - ‖(e y).1‖ ^ 2) ≤ -(e y).2 := by linarith
    nlinarith [sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith : 0 ≤ -(e y).2) |>.mpr hh]
  · intro h
    have hh : -(e y).2 < Real.sqrt (1 - ‖(e y).1‖ ^ 2) := by linarith
    nlinarith [sq_lt_sq₀ (by linarith : 0 ≤ -(e y).2) (Real.sqrt_nonneg _) |>.mpr hh]

private noncomputable def diskPrandtl (p : E₂) : ℝ := (1 - ‖p‖ ^ 2) / 2

private lemma diskPrandtl_derivative (i : Fin 2) :
    (fun p => fderiv ℝ diskPrandtl p (EuclideanSpace.single i 1)) = fun p => -p i := by
  funext p
  have h := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_sub (1 : ℝ)).const_mul (1 / 2 : ℝ)
  change fderiv ℝ (fun y : E₂ => (1 - ‖y‖ ^ 2) / 2) p (EuclideanSpace.single i 1) = _
  have hFun : (fun y : E₂ => (1 - ‖y‖ ^ 2) / 2) = fun y => (1 / 2 : ℝ) * (1 - ‖y‖ ^ 2) := by
    funext y
    ring
  rw [hFun]
  rw [h.fderiv]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]

private def samplePoint : V₃ := ![1 / 2, 0, 0]

private lemma sampleProjection : prandtlSectionProjection samplePoint = EuclideanSpace.single 0 (1 / 2 : ℝ) := by
  ext i
  fin_cases i
  · change (1 / 2 : ℝ) = EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ) 0
    simp
  · change (0 : ℝ) = EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ) 1
    simp

private lemma sample_mem : prandtlSectionProjection samplePoint ∈ ball (0 : E₂) 1 := by
  rw [sampleProjection, mem_ball_zero_iff]
  norm_num [EuclideanSpace.single, PiLp.norm_single]

private def diskRim : frontier (ball (0 : E₂) 1) :=
  ⟨EuclideanSpace.single 0 1, by
    rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right]
    norm_num [EuclideanSpace.single, PiLp.norm_single]⟩

example : ∃ ψ : V₃ → ℝ,
    (2 * strain (disp 1 ψ) 0 2 samplePoint = 0 ∧
      2 * strain (disp 1 ψ) 1 2 samplePoint = 1 / 2) ∧
    (letI := prandtl_disk_graph.c1ExtensionAtlas isOpen_ball isBounded_ball
     fderiv ℝ diskPrandtl diskRim (EuclideanSpace.single 1 1) * (outwardUnitNormal diskRim) 0 -
       fderiv ℝ diskPrandtl diskRim (EuclideanSpace.single 0 1) * (outwardUnitNormal diskRim) 1 = 0) := by
  have hΦ : ContDiff ℝ 3 diskPrandtl := (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 2
  have hZero : EqOn diskPrandtl 0 (frontier (ball (0 : E₂) 1)) := by
    intro p hp
    have hpNorm : ‖p‖ = 1 := by rwa [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] at hp
    norm_num [diskPrandtl, hpNorm]
  have hPoisson (p : E₂) (_ : p ∈ ball 0 1) :
      fderiv ℝ (fun y => fderiv ℝ diskPrandtl y (EuclideanSpace.single 0 1)) p
          (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y => fderiv ℝ diskPrandtl y (EuclideanSpace.single 1 1)) p
          (EuclideanSpace.single 1 1) = -2 * 1 * 1 := by
    rw [diskPrandtl_derivative 0, diskPrandtl_derivative 1]
    have hDeriv (i : Fin 2) : HasFDerivAt (fun x : E₂ => -x i)
        (-(EuclideanSpace.proj i : E₂ →L[ℝ] ℝ)) p := by
      let D : E₂ →L[ℝ] ℝ := EuclideanSpace.proj i
      change HasFDerivAt (-⇑D) (-D) p
      exact D.hasFDerivAt.neg
    rw [(hDeriv 0).fderiv, (hDeriv 1).fderiv]
    norm_num [PiLp.single_apply]
  obtain ⟨ψ, _, hInterior, hLateral, _⟩ := prandtl_smooth_convex_bar
    (convex_ball (0 : E₂) 1) isOpen_ball isBounded_ball prandtl_disk_graph 1 1
      one_ne_zero one_ne_zero diskPrandtl hΦ hZero hPoisson
  have hShear := hInterior samplePoint sample_mem
  refine ⟨ψ, ⟨?_, ?_⟩, hLateral diskRim⟩
  · have h := hShear.2.2.1
    have hΦy : fderiv ℝ diskPrandtl (prandtlSectionProjection samplePoint) (EuclideanSpace.single 1 1) =
        -(prandtlSectionProjection samplePoint) 1 := congrFun (diskPrandtl_derivative 1) _
    rw [hΦy, sampleProjection] at h
    simpa [PiLp.single_apply] using h
  · have h := hShear.2.2.2.1
    have hΦx : fderiv ℝ diskPrandtl (prandtlSectionProjection samplePoint) (EuclideanSpace.single 0 1) =
        -(prandtlSectionProjection samplePoint) 0 := congrFun (diskPrandtl_derivative 0) _
    rw [hΦx, neg_neg, sampleProjection] at h
    simpa using h

end
end Coelestis.Elasticity
