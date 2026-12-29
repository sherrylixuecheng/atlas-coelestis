import Coelestis.Electromagnetism.GroundedImageDistributionAssembly
import Coelestis.Electromagnetism.GroundedImagePlaneTotalChargeAssembly
import LiebThirring.Electrostatics.SlicingGreen
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# EL-18 · Distributional surface charge of the grounded half-space

Zero-extend the grounded-plane image potential from the positive half-space
to all of Euclidean three-space. Its distributional Laplacian consists of
the physical Coulomb pole and the induced plane charge in the Gaussian
normalization. The surface charge uses the conductor normal pointing into
the half-space and the native Euclidean plane area. The grounded trace
eliminates the term involving the normal derivative of the test function.

The proof splits each test into an interior portion and a portion close to
the plane. The former sees the physical pole; the latter uses coordinate
slicing and the fundamental theorem of calculus in the normal coordinate.
-/

set_option autoImplicit false

open MeasureTheory Set Metric TopologicalSpace LineDeriv InnerProductSpace
open scoped Distributions Laplacian Topology

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Image potential extended by zero into the conductor. -/
noncomputable def groundedPlaneZeroExtension (i : Fin 3) (q : ℝ) (y : 𝔼) : 𝔼 → ℝ :=
  {x : 𝔼 | 0 < x i}.indicator (groundedPlanePotential i q y)

private def positiveHalfSpace (i : Fin 3) : Opens 𝔼 :=
  ⟨{x : 𝔼 | 0 < x i}, isOpen_lt continuous_const (EuclideanSpace.proj i).continuous⟩

private theorem zeroExtension_locallyIntegrable (i : Fin 3) (q : ℝ) (y : 𝔼) :
    LocallyIntegrable (groundedPlaneZeroExtension i q y) := by
  have hPole (z : 𝔼) : LocallyIntegrable (fun x : 𝔼 => q / dist x z) := by
    rw [show (fun x : 𝔼 => q / dist x z) = q • (fun x : 𝔼 => ‖x - z‖⁻¹) by
      funext x
      simp [div_eq_mul_inv, dist_eq_norm]]
    exact (LiebThirring.locallyIntegrable_inv_norm_sub z).smul q
  exact ((hPole y).sub (hPole (PDE.Common.coordinateReflection i y))).indicator
    (positiveHalfSpace i).isOpen.measurableSet

private theorem integral_halfSpace_directional (i a : Fin 3) (J : 𝔼 → ℝ)
    (hJ : ContDiff ℝ 1 J) (hc : HasCompactSupport J) :
    (∫ x in (positiveHalfSpace i : Set 𝔼),
      fderiv ℝ J x (EuclideanSpace.basisFun (Fin 3) ℝ a)) =
      if a = i then -(∫ z : EuclideanSpace ℝ (Fin 2), J (groundedPlaneChart i z)) else 0 := by
  classical
  let H : Set 𝔼 := positiveHalfSpace i
  let D : 𝔼 → ℝ := fun x => fderiv ℝ J x (EuclideanSpace.basisFun (Fin 3) ℝ a)
  have hH : MeasurableSet H := (positiveHalfSpace i).isOpen.measurableSet
  have hInt : Integrable D := LiebThirring.integrable_compact_directional_derivative J hJ hc _
  change (∫ x in H, D x) = _
  rw [← integral_indicator hH, LiebThirring.integral_coordinateLines a _ (hInt.indicator hH)]
  have hline (z : LiebThirring.Planar) :
      HasCompactSupport (J ∘ LiebThirring.coordinateLine a z) :=
    hc.comp_isClosedEmbedding (LiebThirring.isClosedEmbedding_coordinateLine a z)
  have hlineDiff (z : LiebThirring.Planar) :
      ContDiff ℝ 1 (J ∘ LiebThirring.coordinateLine a z) :=
    hJ.comp (LiebThirring.contDiff_coordinateLine a z 1)
  have hder (z : LiebThirring.Planar) (t : ℝ) :
      deriv (J ∘ LiebThirring.coordinateLine a z) t = D (LiebThirring.coordinateLine a z t) := by
    have hJ' := (hJ.differentiable one_ne_zero (LiebThirring.coordinateLine a z t)).hasFDerivAt
    exact (hJ'.comp_hasDerivAt t (LiebThirring.hasDerivAt_coordinateLine a z t)).deriv
  by_cases hai : a = i
  · subst a
    rw [if_pos rfl, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with z
    have he : (fun t : ℝ => H.indicator D (LiebThirring.coordinateLine i z t)) =
        (Ioi 0).indicator (deriv (J ∘ LiebThirring.coordinateLine i z)) := by
      funext t
      simp only [indicator, H, positiveHalfSpace, Opens.coe_mk, mem_setOf_eq,
        LiebThirring.coordinateLine_apply_same, mem_Ioi, hder]
    rw [he, integral_indicator measurableSet_Ioi, (hline z).integral_Ioi_deriv_eq (hlineDiff z) 0]
    <;> rfl
  · rw [if_neg hai]
    have hzero (z : LiebThirring.Planar) :
        (∫ t : ℝ, H.indicator D (LiebThirring.coordinateLine a z t)) = 0 := by
      have hz (t : ℝ) : LiebThirring.coordinateLine a z t i =
          LiebThirring.coordinateLine a z 0 i := by
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hai)
        simp
      by_cases hz0 : 0 < LiebThirring.coordinateLine a z 0 i
      · have he : (fun t : ℝ => H.indicator D (LiebThirring.coordinateLine a z t)) =
            deriv (J ∘ LiebThirring.coordinateLine a z) := by
          funext t
          rw [hder, indicator_of_mem]
          change 0 < LiebThirring.coordinateLine a z t i
          rwa [hz]
        rw [he]
        have hh := LiebThirring.integral_derivative_finite_halfspaces
          (fun j : Fin 0 => Fin.elim0 j) (fun j : Fin 0 => Fin.elim0 j)
          (fun _ j => Fin.elim0 j) (J ∘ LiebThirring.coordinateLine a z)
          (deriv (J ∘ LiebThirring.coordinateLine a z))
          (fun t => ((hlineDiff z).differentiable one_ne_zero t).hasDerivAt)
          (hlineDiff z).continuous_deriv_one (hline z) (hline z).deriv
        simpa only [Fin.forall_fin_zero, ofPred_true, Measure.restrict_univ,
          Finset.univ_eq_empty, Finset.sum_empty, sub_zero] using hh
      · have he : (fun t : ℝ => H.indicator D (LiebThirring.coordinateLine a z t)) = 0 := by
          funext t
          apply indicator_of_notMem
          change ¬0 < LiebThirring.coordinateLine a z t i
          rwa [hz]
        rw [he, integral_zero']
    simp only [hzero, integral_zero]

private theorem halfSpace_green (i : Fin 3) (W ψ : 𝔼 → ℝ)
    (hW : ContDiff ℝ 2 W) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    (∫ x in (positiveHalfSpace i : Set 𝔼), W x * Δ ψ x - ψ x * Δ W x) =
      -(∫ z : EuclideanSpace ℝ (Fin 2),
        LiebThirring.slicingGreenComponent W ψ i (groundedPlaneChart i z)) := by
  classical
  simp_rw [LiebThirring.laplacian_green_eq_sum hW hψ]
  rw [integral_finsetSum _ (fun a _ =>
    (LiebThirring.integrable_compact_directional_derivative _
      (LiebThirring.contDiff_slicingGreenComponent hW hψ a)
      (LiebThirring.hasCompactSupport_slicingGreenComponent (g := W) hψc a) _).integrableOn)]
  simp_rw [integral_halfSpace_directional i _
    (LiebThirring.slicingGreenComponent W ψ _)
    (LiebThirring.contDiff_slicingGreenComponent hW hψ _)
    (LiebThirring.hasCompactSupport_slicingGreenComponent (g := W) hψc _)]
  simp

private theorem lineDeriv_laplacian_apply {Ω : Opens 𝔼} (φ : 𝓓(Ω, ℝ)) (x : 𝔼) :
    LineDeriv.laplacianCLM ℝ 𝔼 𝓓(Ω, ℝ) φ x = Δ (φ : 𝔼 → ℝ) x := by
  let b := stdOrthonormalBasis ℝ 𝔼
  rw [LineDeriv.laplacianCLM_eq_sum b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (φ : 𝔼 → ℝ) b]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hDeriv (g : 𝓓(Ω, ℝ)) (v : 𝔼) : ((∂_{v} g : 𝓓(Ω, ℝ)) : 𝔼 → ℝ) =
      fun z => fderiv ℝ (g : 𝔼 → ℝ) z v := by
    funext z
    rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le (by simp)]
    exact (g.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv
  change (((∂_{b i} (∂_{b i} φ) : 𝓓(Ω, ℝ)) : 𝔼 → ℝ) x) =
    iteratedFDeriv ℝ 2 (φ : 𝔼 → ℝ) x ![b i, b i]
  rw [hDeriv, hDeriv, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd : ContDiff ℝ 1 (fderiv ℝ (φ : 𝔼 → ℝ)) :=
    φ.contDiff.fderiv_right (m := 1) (by simp)
  change fderiv ℝ (fun z => fderiv ℝ (φ : 𝔼 → ℝ) z (b i)) x (b i) =
    fderiv ℝ (fderiv ℝ (φ : 𝔼 → ℝ)) x (b i) (b i)
  rw [fderiv_clm_apply (hd.differentiable one_ne_zero x) (differentiableAt_const _)]
  simp

private theorem planeHarmonicAt (i : Fin 3) (q : ℝ) (y x : 𝔼)
    (hreal : x ≠ y) (himage : x ≠ PDE.Common.coordinateReflection i y) :
    HarmonicAt (groundedPlanePotential i q y) x := by
  have he : groundedPlanePotential i q y = fun z =>
      q * ‖z - y‖⁻¹ - q * ‖z - PDE.Common.coordinateReflection i y‖⁻¹ := by
    funext z
    simp only [groundedPlanePotential, div_eq_mul_inv, dist_eq_norm]
  rw [he]
  exact (harmonicAt_inv_norm_sub q hreal).sub (harmonicAt_inv_norm_sub q himage)

private theorem halfSpace_sigma_deriv (i : Fin 3) (V : 𝔼 → ℝ) (x : 𝔼)
    (hV : DifferentiableAt ℝ V x) :
    fderiv ℝ V x (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      -(4 * Real.pi) * groundedImageSurfaceCharge V x (EuclideanSpace.single i 1) := by
  have he : EuclideanSpace.basisFun (Fin 3) ℝ i = EuclideanSpace.single i 1 :=
    EuclideanSpace.basisFun_apply (Fin 3) ℝ i
  have hline : HasDerivAt
      (fun t : ℝ => x + t • (EuclideanSpace.single i 1 : 𝔼))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hd : HasDerivAt (fun t : ℝ => V (x + t • EuclideanSpace.single i 1))
      (fderiv ℝ V x (EuclideanSpace.single i 1)) 0 := by
    exact hV.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  rw [he, groundedImageSurfaceCharge, hd.deriv]
  field_simp [Real.pi_ne_zero]
  <;> ring

/-- The ambient weak pairing contains both the point charge and the plane charge. -/
theorem grounded_plane_zero_extension_pairing (i : Fin 3) (q : ℝ) (y : 𝔼)
    (hy : 0 < y i) (φ : 𝓓((⊤ : Opens 𝔼), ℝ)) :
    let U := groundedPlaneZeroExtension i q y
    let σ : 𝔼 → ℝ := fun x =>
      groundedImageSurfaceCharge (groundedPlanePotential i q y) x (EuclideanSpace.single i 1)
    Integrable (fun x => U x * Δ (φ : 𝔼 → ℝ) x) ∧
    Integrable (fun x => σ x * φ x) (groundedPlaneArea i) ∧
    (∫ x, U x * Δ (φ : 𝔼 → ℝ) x) =
      -4 * Real.pi * q * φ y - 4 * Real.pi * (∫ x, σ x * φ x ∂groundedPlaneArea i) := by
  classical
  dsimp only
  let H : Opens 𝔼 := positiveHalfSpace i
  let V := groundedPlanePotential i q y
  let U := groundedPlaneZeroExtension i q y
  let σ : 𝔼 → ℝ := fun x => groundedImageSurfaceCharge V x (EuclideanSpace.single i 1)
  let h : ℝ := y i
  let χ : ContDiffBump (0 : ℝ) := ⟨h / 8, h / 4, by dsimp [h]; positivity,
    by dsimp [h]; linarith⟩
  let η : ContDiffBump (0 : ℝ) := ⟨h / 3, h / 2, by dsimp [h]; positivity,
    by dsimp [h]; linarith⟩
  let ψ : 𝔼 → ℝ := fun x => χ (x i) * φ x
  let W : 𝔼 → ℝ := fun x => η (x i) * V x
  let F : 𝔼 → ℝ := (H : Set 𝔼).indicator (fun x => (1 - χ (x i)) * φ x)
  have hproj : Continuous (fun x : 𝔼 => x i) := (EuclideanSpace.proj i).continuous
  have hprojD : ContDiff ℝ (⊤ : ℕ∞) (fun x : 𝔼 => x i) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ) : 𝔼 → ℝ)
    exact (EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ).contDiff
  have hh : 0 < h := hy
  have hA : LocallyIntegrable U := zeroExtension_locallyIntegrable i q y
  have hσ : Integrable σ (groundedPlaneArea i) :=
    (grounded_plane_image_total_surface_charge i q y hy).1
  have hLapInt (g : 𝓓((⊤ : Opens 𝔼), ℝ)) :
      Integrable (fun x => U x * Δ (g : 𝔼 → ℝ) x) := by
    have hi := (LineDeriv.laplacianCLM ℝ 𝔼 𝓓((⊤ : Opens 𝔼), ℝ) g).integrable_smul
      (hA.locallyIntegrableOn (⊤ : Opens 𝔼))
    simpa only [smul_eq_mul, lineDeriv_laplacian_apply, mul_comm] using hi
  have hσInt : Integrable (fun x => σ x * φ x) (groundedPlaneArea i) := by
    simpa only [smul_eq_mul, mul_comm] using
      φ.integrable_smul (hσ.locallyIntegrable.locallyIntegrableOn (⊤ : Opens 𝔼))
  refine ⟨hLapInt φ, hσInt, ?_⟩
  have hH : MeasurableSet (H : Set 𝔼) := H.isOpen.measurableSet
  have hχ (x : 𝔼) (hx : |x i| ≤ h / 8) : χ (x i) = 1 :=
    χ.one_of_mem_closedBall (by simpa [Real.dist_eq, χ] using hx)
  have hψD : ContDiff ℝ (⊤ : ℕ∞) ψ := (χ.contDiff.comp hprojD).mul φ.contDiff
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.mul_left
  have hFzero (x : 𝔼) (hx : x i < h / 8) : F x = 0 := by
    by_cases hx0 : 0 < x i
    · rw [show F x = (1 - χ (x i)) * φ x from indicator_of_mem hx0 _,
        hχ x (by rw [abs_of_pos hx0]; exact hx.le), sub_self, zero_mul]
    · exact indicator_of_notMem hx0 _
  have hFaway (x : 𝔼) (hx : 0 < x i) :
      F =ᶠ[𝓝 x] (fun z => (1 - χ (z i)) * φ z) := by
    filter_upwards [H.isOpen.mem_nhds (show x ∈ H from hx)] with z hz
    exact indicator_of_mem hz _
  have hFD : ContDiff ℝ (⊤ : ℕ∞) F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 0 < x i
    · have htest : ContDiff ℝ (⊤ : ℕ∞) (fun z : 𝔼 => (1 - χ (z i)) * φ z) :=
        (contDiff_const.sub (χ.contDiff.comp hprojD)).mul φ.contDiff
      exact htest.contDiffAt.congr_of_eventuallyEq (hFaway x hx)
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt hproj continuous_const).mem_nhds
        (show x i < h / 8 by linarith [not_lt.mp hx])] with z hz
      exact hFzero z hz
  have hFc : HasCompactSupport F := by
    refine φ.hasCompactSupport.mono ?_
    intro x hx
    intro hφx
    apply hx
    change φ x = 0 at hφx
    by_cases hmem : x ∈ H
    · rw [show F x = (1 - χ (x i)) * φ x from indicator_of_mem hmem _, hφx, mul_zero]
    · exact indicator_of_notMem hmem _
  have hFs : tsupport F ⊆ H := by
    have hhcl : tsupport F ⊆ {x : 𝔼 | h / 8 ≤ x i} := by
      apply closure_minimal _ (isClosed_le continuous_const hproj)
      intro x hx
      exact le_of_not_gt (fun hlt => hx (hFzero x hlt))
    intro x hx
    change 0 < x i
    exact lt_of_lt_of_le (by positivity : 0 < h / 8) (hhcl hx)
  let φfar : 𝓓(H, ℝ) := ⟨F, hFD, hFc, hFs⟩
  let φnear : 𝓓((⊤ : Opens 𝔼), ℝ) := ⟨ψ, hψD, hψc, by simp⟩
  have hNearEq (x : 𝔼) (hx : |x i| < h / 3) : W =ᶠ[𝓝 x] V := by
    filter_upwards [(isOpen_lt hproj.abs continuous_const).mem_nhds hx] with z hz
    have hη : η (z i) = 1 := η.one_of_mem_closedBall (by
      change dist (z i) (0 : ℝ) ≤ h / 3
      rw [Real.dist_eq, sub_zero]
      exact (show |z i| < h / 3 from hz).le)
    simp [W, hη]
  have hVharm (x : 𝔼) (hx : |x i| < h) : HarmonicAt V x := by
    apply planeHarmonicAt
    · rintro rfl
      simpa [h, abs_of_pos hy] using hx
    · intro he
      have hz : x i = -h := by
        rw [he, PDE.Common.coordinateReflection_apply_same]
      rw [hz, abs_neg, abs_of_pos hh] at hx
      exact (lt_irrefl h) hx
  have hWD : ContDiff ℝ 2 W := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : |x i| < h
    · have hcut : ContDiff ℝ 2 (fun z : 𝔼 => η (z i)) := (η.contDiff.comp hprojD).of_le (by simp)
      exact hcut.contDiffAt.mul (hVharm x hx).1
    · have hWzero : W =ᶠ[𝓝 x] (fun _ : 𝔼 => (0 : ℝ)) := by
        have hx' : h / 2 < |x i| := by linarith [le_of_not_gt hx]
        filter_upwards [(isOpen_lt continuous_const hproj.abs).mem_nhds hx'] with z hz
        have hη : η (z i) = 0 := η.zero_of_le_dist (by
          change h / 2 ≤ dist (z i) (0 : ℝ)
          rw [Real.dist_eq, sub_zero]
          exact (show h / 2 < |z i| from hz).le)
        simp [W, hη]
      exact contDiffAt_const.congr_of_eventuallyEq hWzero
  have hNearZero (x : 𝔼) (hx : h / 4 < |x i|) : ψ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt continuous_const hproj.abs).mem_nhds hx] with z hz
    have hz' : χ (z i) = 0 := χ.zero_of_le_dist (by
      change h / 4 ≤ dist (z i) (0 : ℝ)
      rw [Real.dist_eq, sub_zero]
      exact (show h / 4 < |z i| from hz).le)
    simp [ψ, hz']
  have hLapZero {f : 𝔼 → ℝ} {x : 𝔼} (he : f =ᶠ[𝓝 x] 0) : Δ f x = 0 := by
    have hl := (laplacian_congr_nhds he).eq_of_nhds
    change Δ f x = Δ (fun _ : 𝔼 => (0 : ℝ)) x at hl
    simpa only [laplacian_const, Pi.zero_apply] using hl
  have hGreenBulk (x : 𝔼) : W x * Δ ψ x - ψ x * Δ W x = V x * Δ ψ x := by
    by_cases hx : |x i| ≤ h / 4
    · have he := hNearEq x (by linarith)
      have hl := (laplacian_congr_nhds he).trans (hVharm x (by linarith)).2
      simp [he.eq_of_nhds, hl.eq_of_nhds]
    · have he := hNearZero x (lt_of_not_ge hx)
      rw [hLapZero he, show ψ x = 0 from he.eq_of_nhds]
      simp
  have hChart (z : EuclideanSpace ℝ (Fin 2)) : groundedPlaneChart i z i = 0 := by
    have hm : groundedPlaneChart i z ∈ Set.range (groundedPlaneChart i) := ⟨z, rfl⟩
    rw [(grounded_plane_chart_geometry i).2] at hm
    exact hm
  have hGreenFace (z : EuclideanSpace ℝ (Fin 2)) :
      LiebThirring.slicingGreenComponent W ψ i (groundedPlaneChart i z) =
        (4 * Real.pi) * (σ (groundedPlaneChart i z) * φ (groundedPlaneChart i z)) := by
    let x := groundedPlaneChart i z
    have hx : x i = 0 := hChart z
    have hxsmall : |x i| < h / 3 := by rw [hx, abs_zero]; positivity
    have hEq := hNearEq x hxsmall
    have hzero : V x = 0 := (grounded_plane_image i q hy).2 x hx
    have hψval : ψ x = φ x := by
      simp [ψ, hχ x (by rw [hx, abs_zero]; positivity)]
    have hn := halfSpace_sigma_deriv i V x
      ((hVharm x (by linarith)).1.differentiableAt (by norm_num))
    change fderiv ℝ V x (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      -(4 * Real.pi) * σ x at hn
    change LiebThirring.slicingGreenComponent W ψ i x = (4 * Real.pi) * (σ x * φ x)
    rw [LiebThirring.slicingGreenComponent, hEq.eq_of_nhds, hzero, hEq.fderiv_eq, hψval, hn]
    ring
  have hNear := halfSpace_green i W ψ hWD (hψD.of_le (by simp)) hψc
  simp_rw [hGreenBulk, hGreenFace] at hNear
  have hE : MeasurableEmbedding (groundedPlaneChart i) :=
    (grounded_plane_chart_geometry i).1.isClosedEmbedding.measurableEmbedding
  have hNearPair : (∫ x, U x * Δ ψ x) =
      -(4 * Real.pi) * (∫ x, σ x * φ x ∂groundedPlaneArea i) := by
    rw [groundedPlaneArea, hE.integral_map]
    -- Transport volume integration on the zero extension to the half-space.
    have he : (fun x => U x * Δ ψ x) =
        (H : Set 𝔼).indicator (fun x => V x * Δ ψ x) := by
      funext x
      by_cases hx : x ∈ H
      · rw [show U x = V x from indicator_of_mem hx _, indicator_of_mem hx]
      · rw [show U x = 0 from indicator_of_notMem hx _, indicator_of_notMem hx, zero_mul]
    rw [he, integral_indicator hH]
    simpa [neg_mul, integral_neg, integral_const_mul] using hNear
  have hFarPair := (grounded_plane_image_point_source i q hy φfar).2
  have hFarFull : (∫ x, U x * Δ F x) = -4 * Real.pi * q * φ y := by
    have he : (fun x => U x * Δ F x) = fun x => V x * Δ F x := by
      funext x
      by_cases hx : x ∈ H
      · rw [show U x = V x from indicator_of_mem hx _]
      · have hzero : F =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isOpen_lt hproj continuous_const).mem_nhds
            (show x i < h / 8 by
              change ¬0 < x i at hx
              linarith [not_lt.mp hx])] with z hz
          exact hFzero z hz
        simp only [hLapZero hzero, mul_zero]
    have hχy : χ (y i) = 0 := χ.zero_of_le_dist (by
      simpa [χ, h, Real.dist_eq, abs_of_pos hy] using (show h / 4 ≤ h by linarith))
    have hFy : F y = φ y := by
      rw [show F y = (1 - χ (y i)) * φ y from indicator_of_mem hy _,
        hχy, sub_zero, one_mul]
    change (∫ x, V x * Δ F x) = -4 * Real.pi * q * F y at hFarPair
    rw [he]
    rw [hFy] at hFarPair
    exact hFarPair
  have hSplit (x : 𝔼) : U x * Δ (φ : 𝔼 → ℝ) x = U x * Δ ψ x + U x * Δ F x := by
    by_cases hx : x ∈ H
    · have he : (φ : 𝔼 → ℝ) =ᶠ[𝓝 x] ψ + F := by
        filter_upwards [hFaway x hx] with z hz
        change φ z = ψ z + F z
        rw [hz]
        dsimp [ψ]
        ring
      rw [(laplacian_congr_nhds he).eq_of_nhds,
        (hψD.contDiffAt.of_le (by simp)).laplacian_add (hFD.contDiffAt.of_le (by simp)), mul_add]
    · rw [show U x = 0 from indicator_of_notMem hx _, zero_mul, zero_mul, zero_mul, add_zero]
  have hFarInt : Integrable (fun x => U x * Δ F x) := by
    let g : 𝓓((⊤ : Opens 𝔼), ℝ) := ⟨F, hFD, hFc, by simp⟩
    exact hLapInt g
  calc
    (∫ x, U x * Δ (φ : 𝔼 → ℝ) x) =
        (∫ x, U x * Δ ψ x) + ∫ x, U x * Δ F x := by
      simp_rw [hSplit]
      exact integral_add (hLapInt φnear) hFarInt
    _ = _ := by rw [hNearPair, hFarFull]; ring

/-- The ambient distributional Laplacian is the bulk source plus the induced plane charge. -/
theorem grounded_plane_zero_extension_poisson_distribution (i : Fin 3) (q : ℝ) (y : 𝔼)
    (hy : 0 < y i) :
    let Ω : Opens 𝔼 := ⊤
    let σ : 𝔼 → ℝ := fun x =>
      groundedImageSurfaceCharge (groundedPlanePotential i q y) x (EuclideanSpace.single i 1)
    LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ)
      (Distribution.ofFun Ω (groundedPlaneZeroExtension i q y) volume ⊤) =
      (-4 * Real.pi * q) • (Distribution.delta y : 𝓓'(Ω, ℝ)) -
      (4 * Real.pi) • Distribution.ofFun Ω σ (groundedPlaneArea i) ⊤ := by
  dsimp only
  ext φ
  let b := stdOrthonormalBasis ℝ 𝔼
  have hdual (T : 𝓓'((⊤ : Opens 𝔼), ℝ)) :
      LineDeriv.laplacianCLM ℝ 𝔼 𝓓'((⊤ : Opens 𝔼), ℝ) T φ =
        T (LineDeriv.laplacianCLM ℝ 𝔼 𝓓((⊤ : Opens 𝔼), ℝ) φ) := by
    rw [LineDeriv.laplacianCLM_eq_sum b, LineDeriv.laplacianCLM_eq_sum b]
    simp [sum_apply, Distribution.lineDerivOp_apply_apply, map_sum]
  have hU := (zeroExtension_locallyIntegrable i q y).locallyIntegrableOn (⊤ : Opens 𝔼)
  have hσ := LocallyIntegrable.locallyIntegrableOn
    ((grounded_plane_image_total_surface_charge i q y hy).1.locallyIntegrable) (⊤ : Opens 𝔼)
  rw [hdual, Distribution.ofFun_apply hU]
  change (∫ x, (LineDeriv.laplacianCLM ℝ 𝔼 𝓓((⊤ : Opens 𝔼), ℝ) φ) x *
      groundedPlaneZeroExtension i q y x) =
    (-4 * Real.pi * q) * Distribution.delta y φ -
      (4 * Real.pi) * Distribution.ofFun (⊤ : Opens 𝔼)
        (fun x => groundedImageSurfaceCharge (groundedPlanePotential i q y) x
          (EuclideanSpace.single i 1)) (groundedPlaneArea i) ⊤ φ
  rw [Distribution.delta_apply, Distribution.ofFun_apply hσ]
  simpa only [smul_eq_mul, lineDeriv_laplacian_apply, mul_comm] using
    (grounded_plane_zero_extension_pairing i q y hy φ).2.2

end Coelestis.Electromagnetism
