import Coelestis.SoftMatter.FrankSaddleSplayRegion

/-! # PS-15 · Positive saddle-splay flux of the identity field through a unit sphere -/

set_option autoImplicit false

open Filter Matrix MeasureTheory Metric Set
open scoped Topology
open SobolevSpace.Boundary SobolevSpace.Trace.HalfSpace

namespace Coelestis.SoftMatter

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "T" => EuclideanSpace ℝ (Fin 2)

private theorem frank_test_unitBall_graph : HasC1GraphBoundary (ball (0 : E) 1) := by
  intro x hx
  have hNorm : ‖x‖ = 1 := by
    rwa [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] at hx
  let v : Fin 3 → E := fun _ => x
  have hOrth : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict v) :=
    ⟨fun _ => hNorm, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := hOrth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hBasis : b 2 = x := hb 2 rfl
  have hRepr : b.repr x = EuclideanSpace.single 2 1 := by
    rw [← hBasis, b.repr_self]
  let R : E ≃ₗᵢ[ℝ] E := b.repr.trans (LinearIsometryEquiv.neg ℝ)
  let e : E ≃L[ℝ] T × ℝ :=
    R.toContinuousLinearEquiv.trans tangentialNormalContinuousLinearEquiv
  have hFst (y : E) (i : Fin 2) : (e y).1 i = R y i.castSucc :=
    splitTangentialNormal_fst_apply (R y) i
  have hSnd (y : E) : (e y).2 = R y 2 := splitTangentialNormal_snd (R y)
  have hR : R x = -(EuclideanSpace.single 2 1 : E) := by
    simp [R, hRepr]
  have hFst0 : (e x).1 = 0 := by
    ext i
    rw [hFst, hR]
    have hi : i.castSucc ≠ (2 : Fin 3) := Fin.castSucc_ne_last i
    simp [hi]
  have hSnd0 : (e x).2 = -1 := by
    simp [hSnd, hR]
  have hSplit (y : E) : ‖y‖ ^ 2 = ‖(e y).1‖ ^ 2 + (e y).2 ^ 2 := by
    rw [← R.norm_map, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_two, hFst, hFst, hSnd]; rfl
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

private theorem frank_test_identity_gradient (x : E) :
    frankRegionGradient (fun y : E => WithLp.ofLp y) x = 1 := by
  let L := (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
  ext i j
  have h : HasFDerivAt (fun y : E => y i)
      ((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).comp L) x :=
    ((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).comp L).hasFDerivAt
  simp [frankRegionGradient, h.fderiv, L, Matrix.one_apply, PiLp.single_apply]

/-- The test uses a nonempty smooth region and an actual nonconstant field with positive flux. -/
example : ∃ (Ω : Set E) (hOpen : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (hGraph : HasC1GraphBoundary Ω), Ω.Nonempty ∧
    frankRegionFlux hOpen hBounded hGraph (fun y : E => WithLp.ofLp y) =
      6 * volume.real Ω ∧
    0 < frankRegionFlux hOpen hBounded hGraph (fun y : E => WithLp.ofLp y) := by
  have hFlux : frankRegionFlux isOpen_ball isBounded_ball frank_test_unitBall_graph
      (fun y : E => WithLp.ofLp y) = 6 * volume.real (ball (0 : E) 1) := by
    have hSmooth : ContDiff ℝ 2 (fun y : E => WithLp.ofLp y) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).contDiff
    rw [← frank_saddleSplay_region_flux isOpen_ball isBounded_ball frank_test_unitBall_graph
      isOpen_univ (subset_univ _) (fun y : E => WithLp.ofLp y) hSmooth.contDiffOn]
    simp only [frank_test_identity_gradient]
    have hDensity : frankSaddleDensity (1 : Matrix (Fin 3) (Fin 3) ℝ) = 6 := by
      norm_num [frankSaddleDensity, Matrix.trace_one]
    rw [hDensity, setIntegral_const, smul_eq_mul, mul_comm]
  refine ⟨ball 0 1, isOpen_ball, isBounded_ball, frank_test_unitBall_graph,
    ⟨0, mem_ball_self zero_lt_one⟩, hFlux, ?_⟩
  rw [hFlux]
  exact mul_pos (by norm_num) (ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne'
    measure_ball_lt_top.ne)

end Coelestis.SoftMatter
