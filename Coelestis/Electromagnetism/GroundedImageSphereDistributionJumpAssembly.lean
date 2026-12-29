import Coelestis.Electromagnetism.GroundedImageDistributionAssembly
import Coelestis.Electromagnetism.GroundedImageSurfaceChargeAssembly
import Coelestis.Electromagnetism.CompactExteriorDivergence
import LiebThirring.Electrostatics.SlicingScreenedCells
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# EL-18 · Distributional induced charge of a grounded sphere

Extend the exterior Kelvin image potential by zero inside the conductor.
The full ambient Laplacian is the physical charge plus the induced spherical
surface distribution in the Gaussian convention. The physical area is the
unit solid-angle measure transported to the sphere with its radius-squared
factor. The conductor normal points radially into the exterior. The
grounded value eliminates the differentiated-test contribution.
-/

set_option autoImplicit false

open MeasureTheory Set Metric TopologicalSpace LineDeriv InnerProductSpace
open scoped Distributions Laplacian Topology InnerProductSpace

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1

/-- Radius and center chart for the actual sphere. -/
noncomputable def groundedSphereChart (c : 𝔼) (R : ℝ) (n : 𝕊) : 𝔼 :=
  c + R • n.val

/-- Euclidean spherical area as an ambient measure. -/
noncomputable def groundedSphereArea (c : 𝔼) (R : ℝ) : Measure 𝔼 :=
  ENNReal.ofReal (R ^ 2) • Measure.map (groundedSphereChart c R) (volume : Measure 𝔼).toSphere

/-- Kelvin image potential extended by zero into the grounded conductor. -/
noncomputable def groundedSphereZeroExtension (c : 𝔼) (R q : ℝ) (y : 𝔼) : 𝔼 → ℝ :=
  {x : 𝔼 | R < dist x c}.indicator (groundedSpherePotential c R q y)

/-- Spherical charge density using the radial unit normal on the sphere. -/
noncomputable def groundedSphereSurfaceDensity (c : 𝔼) (R q : ℝ) (y x : 𝔼) : ℝ :=
  groundedImageSurfaceCharge (groundedSpherePotential c R q y) x (‖x - c‖⁻¹ • (x - c))

private def sphereExterior (c : 𝔼) (R : ℝ) : Opens 𝔼 :=
  ⟨{x : 𝔼 | R < dist x c}, isOpen_lt continuous_const (continuous_id.dist continuous_const)⟩

private theorem sphereChart_norm_sub (c : 𝔼) {R : ℝ} (hR : 0 < R) (n : 𝕊) :
    ‖groundedSphereChart c R n - c‖ = R := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hv : groundedSphereChart c R n - c = R • n.val := by
    unfold groundedSphereChart
    abel
  rw [hv, norm_smul, Real.norm_of_nonneg hR.le, hn, mul_one]

private theorem sphereChart_normal (c : 𝔼) {R : ℝ} (hR : 0 < R) (n : 𝕊) :
    ‖groundedSphereChart c R n - c‖⁻¹ • (groundedSphereChart c R n - c) = n.val := by
  rw [sphereChart_norm_sub c hR]
  have hv : groundedSphereChart c R n - c = R • n.val := by
    unfold groundedSphereChart
    abel
  rw [hv, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

private theorem sphereChart_embedding (c : 𝔼) {R : ℝ} (hR : 0 < R) :
    MeasurableEmbedding (groundedSphereChart c R) := by
  haveI : CompactSpace 𝕊 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : 𝔼) 1)
  have hval : Continuous (fun n : 𝕊 => (n.val : 𝔼)) := continuous_subtypeVal
  have hscale : Continuous (fun n : 𝕊 => R • n.val) := hval.const_smul R
  have hp : Continuous (groundedSphereChart c R) :=
    continuous_const.add hscale
  apply (hp.isClosedEmbedding ?_).measurableEmbedding
  intro n m hnm
  have he := congrArg (fun x : 𝔼 => ‖x - c‖⁻¹ • (x - c)) hnm
  rw [sphereChart_normal c hR, sphereChart_normal c hR] at he
  exact Subtype.ext he

private theorem sphereSurfaceDensity_integrable (c : 𝔼) {R : ℝ} (q : ℝ) (y : 𝔼)
    (hR : 0 < R) (hy : R < dist y c) :
    Integrable (groundedSphereSurfaceDensity c R q y) (groundedSphereArea c R) := by
  let σ := groundedSphereSurfaceDensity c R q y
  let a : ℝ := R ^ 2
  let μ := Measure.map (groundedSphereChart c R) (volume : Measure 𝔼).toSphere
  have ha : 0 < a := pow_pos hR _
  obtain ⟨hS, _⟩ := grounded_sphere_image_total_surface_charge c R q y hR hy
  have hdensity (n : 𝕊) : σ (groundedSphereChart c R n) =
      groundedImageSurfaceCharge (groundedSpherePotential c R q y)
        (groundedSphereChart c R n) n.val := by
    change groundedImageSurfaceCharge (groundedSpherePotential c R q y)
      (groundedSphereChart c R n)
      (‖groundedSphereChart c R n - c‖⁻¹ • (groundedSphereChart c R n - c)) = _
    rw [sphereChart_normal c hR]
  have hfunctions : (fun n : 𝕊 => a * σ (groundedSphereChart c R n)) =
      (fun n : 𝕊 => R ^ 2 * groundedImageSurfaceCharge (groundedSpherePotential c R q y)
        (c + R • n.val) n.val) := by
    funext n
    exact congrArg (fun s : ℝ => a * s) (hdensity n)
  have hscaled : Integrable (fun n : 𝕊 => a * σ (groundedSphereChart c R n))
      (volume : Measure 𝔼).toSphere := by
    rw [hfunctions]
    exact hS
  have hchart : Integrable (fun n : 𝕊 => a⁻¹ * (a * σ (groundedSphereChart c R n)))
      (volume : Measure 𝔼).toSphere := hscaled.const_mul a⁻¹
  have hchart' : Integrable (σ ∘ groundedSphereChart c R) (volume : Measure 𝔼).toSphere := by
    apply hchart.congr
    filter_upwards with n
    change a⁻¹ * (a * σ (groundedSphereChart c R n)) = σ (groundedSphereChart c R n)
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hbase : Integrable σ μ := (sphereChart_embedding c hR).integrable_map_iff.2 hchart'
  exact hbase.smul_measure ENNReal.ofReal_ne_top

private theorem sphereArea_integral (c : 𝔼) {R : ℝ} (hR : 0 < R) (f : 𝔼 → ℝ) :
    (∫ x, f x ∂groundedSphereArea c R) =
      ∫ n : 𝕊, R ^ 2 * f (groundedSphereChart c R n) ∂(volume : Measure 𝔼).toSphere := by
  rw [groundedSphereArea, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg R),
    smul_eq_mul, (sphereChart_embedding c hR).integral_map f, integral_const_mul]

private theorem sphereZeroExtension_locallyIntegrable (c : 𝔼) (R q : ℝ) (y : 𝔼) :
    LocallyIntegrable (groundedSphereZeroExtension c R q y) := by
  have hPole (p : ℝ) (z : 𝔼) : LocallyIntegrable (fun x : 𝔼 => p / dist x z) := by
    rw [show (fun x : 𝔼 => p / dist x z) = p • (fun x : 𝔼 => ‖x - z‖⁻¹) by
      funext x
      simp [div_eq_mul_inv, dist_eq_norm]]
    exact (LiebThirring.locallyIntegrable_inv_norm_sub z).smul p
  exact ((hPole q y).sub
    (hPole (q * R / dist y c) (EuclideanGeometry.inversion c R y))).indicator
    (sphereExterior c R).isOpen.measurableSet

private theorem spherePotential_harmonic (c : 𝔼) (R q : ℝ) (y x : 𝔼)
    (hx : x ≠ y) (hxI : x ≠ EuclideanGeometry.inversion c R y) :
    HarmonicAt (groundedSpherePotential c R q y) x := by
  have he : groundedSpherePotential c R q y = fun z =>
      q * ‖z - y‖⁻¹ - (q * R / dist y c) * ‖z - EuclideanGeometry.inversion c R y‖⁻¹ := by
    funext z
    simp only [groundedSpherePotential, div_eq_mul_inv, dist_eq_norm]
  rw [he]
  exact (harmonicAt_inv_norm_sub q hx).sub
    (harmonicAt_inv_norm_sub (q * R / dist y c) hxI)

private theorem normal_derivative_of_density (V : 𝔼 → ℝ) (x n : 𝔼)
    (hV : DifferentiableAt ℝ V x) :
    fderiv ℝ V x n = -(4 * Real.pi) * groundedImageSurfaceCharge V x n := by
  have hline : HasDerivAt (fun t : ℝ => x + t • n) n 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add x
  have hd : HasDerivAt (fun t : ℝ => V (x + t • n)) (fderiv ℝ V x n) 0 :=
    hV.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  rw [groundedImageSurfaceCharge, hd.deriv]
  field_simp [Real.pi_ne_zero] <;> ring

private theorem sphereExterior_green (c : 𝔼) {R : ℝ} (hR : 0 < R) (W ψ : 𝔼 → ℝ)
    (hW : ContDiff ℝ 2 W) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    (∫ x in (sphereExterior c R : Set 𝔼), W x * Δ ψ x - ψ x * Δ W x) =
      -(∫ n : 𝕊, R ^ 2 *
        (W (groundedSphereChart c R n) * fderiv ℝ ψ (groundedSphereChart c R n) n.val -
          ψ (groundedSphereChart c R n) * fderiv ℝ W (groundedSphereChart c R n) n.val)
        ∂(volume : Measure 𝔼).toSphere) := by
  let J : 𝔼 → 𝔼 := fun x => WithLp.toLp 2 (fun i => LiebThirring.slicingGreenComponent W ψ i x)
  have hJcomp (i : Fin 3) : (fun x => J x i) = LiebThirring.slicingGreenComponent W ψ i := rfl
  have hJD : ContDiff ℝ 1 J := by
    apply (contDiff_piLp 2).2
    intro i
    rw [hJcomp]
    exact LiebThirring.contDiff_slicingGreenComponent hW hψ i
  have hJc : HasCompactSupport J := by
    let K := ⋃ i : Fin 3, tsupport (LiebThirring.slicingGreenComponent W ψ i)
    have hK : IsCompact K := isCompact_iUnion fun i =>
      LiebThirring.hasCompactSupport_slicingGreenComponent (g := W) hψc i
    have hsup : Function.support J ⊆ K := by
      intro x hx
      by_contra hn
      apply hx
      ext i
      have hi : x ∉ tsupport (LiebThirring.slicingGreenComponent W ψ i) :=
        fun hm => hn (mem_iUnion.mpr ⟨i, hm⟩)
      change LiebThirring.slicingGreenComponent W ψ i x = 0
      exact image_eq_zero_of_notMem_tsupport hi
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsup hK.isClosed)
  have hDiv (x : 𝔼) : LiebThirring.positionDivergence J x = W x * Δ ψ x - ψ x * Δ W x := by
    rw [LiebThirring.positionDivergence, LiebThirring.laplacian_green_eq_sum hW hψ]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hJcomp, LiebThirring.fderiv_position_component J hJD]
  have hinner (x n : 𝔼) :
      ⟪J x, n⟫_ℝ = W x * fderiv ℝ ψ x n - ψ x * fderiv ℝ W x n := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← LiebThirring.sum_slicingGreenComponent]
    apply Finset.sum_congr rfl
    intro i _
    change n i * star (J x i) = n i * LiebThirring.slicingGreenComponent W ψ i x
    rw [show J x i = LiebThirring.slicingGreenComponent W ψ i x from rfl]
    simp [mul_comm]
  have h := compact_exterior_divergence c hR J hJD hJc
  simpa only [sphereExterior, Opens.coe_mk, hDiv, hinner, groundedSphereChart] using h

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

/-- The full-space test pairing contains the bulk source and the signed spherical charge. -/
theorem grounded_sphere_zero_extension_pairing (c : 𝔼) (R q : ℝ) (y : 𝔼)
    (hR : 0 < R) (hy : R < dist y c) (φ : 𝓓((⊤ : Opens 𝔼), ℝ)) :
    let U := groundedSphereZeroExtension c R q y
    let σ := groundedSphereSurfaceDensity c R q y
    Integrable (fun x => U x * Δ (φ : 𝔼 → ℝ) x) ∧
    Integrable (fun x => σ x * φ x) (groundedSphereArea c R) ∧
    (∫ x, U x * Δ (φ : 𝔼 → ℝ) x) =
      -4 * Real.pi * q * φ y -
        4 * Real.pi * (∫ x, σ x * φ x ∂groundedSphereArea c R) := by
  classical
  dsimp only
  let H := sphereExterior c R
  let V := groundedSpherePotential c R q y
  let U := groundedSphereZeroExtension c R q y
  let σ := groundedSphereSurfaceDensity c R q y
  let yI := EuclideanGeometry.inversion c R y
  let τ : 𝔼 → ℝ := fun x => ‖x - c‖ ^ 2 - R ^ 2
  have hτShift : ContDiff ℝ (⊤ : ℕ∞) (fun x : 𝔼 => x - c) :=
    contDiff_id.sub contDiff_const
  have hτSq : ContDiff ℝ (⊤ : ℕ∞) (fun x : 𝔼 => ‖x - c‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp hτShift
  have hτD : ContDiff ℝ (⊤ : ℕ∞) τ := hτSq.sub contDiff_const
  have hτC : Continuous τ := hτD.continuous
  have hyI : dist yI c < R := (grounded_sphere_image c q hR hy).1
  have hτmem (x : 𝔼) : x ∈ H ↔ 0 < τ x := by
    change R < dist x c ↔ 0 < ‖x - c‖ ^ 2 - R ^ 2
    rw [dist_eq_norm, sub_pos]
    exact (sq_lt_sq₀ hR.le (norm_nonneg _)).symm
  have htY : 0 < τ y := (hτmem y).1 hy
  have htI : 0 < -τ yI := by
    have hd : ‖yI - c‖ < R := by simpa only [dist_eq_norm] using hyI
    exact neg_pos.mpr (sub_neg.mpr ((sq_lt_sq₀ (norm_nonneg _) hR.le).2 hd))
  let d := min (τ y) (-τ yI)
  have hd : 0 < d := lt_min htY htI
  have hdY : d ≤ τ y := min_le_left _ _
  have hdI : d ≤ -τ yI := min_le_right _ _
  let χ : ContDiffBump (0 : ℝ) := ⟨d / 8, d / 4, by positivity, by linarith⟩
  let η : ContDiffBump (0 : ℝ) := ⟨d / 3, d / 2, by positivity, by linarith⟩
  let ψ : 𝔼 → ℝ := fun x => χ (τ x) * φ x
  let W : 𝔼 → ℝ := fun x => η (τ x) * V x
  let F : 𝔼 → ℝ := (H : Set 𝔼).indicator fun x => (1 - χ (τ x)) * φ x
  have hH : MeasurableSet (H : Set 𝔼) := H.isOpen.measurableSet
  have hA : LocallyIntegrable U := sphereZeroExtension_locallyIntegrable c R q y
  have hσ : Integrable σ (groundedSphereArea c R) := sphereSurfaceDensity_integrable c q y hR hy
  have hLapInt (g : 𝓓((⊤ : Opens 𝔼), ℝ)) :
      Integrable (fun x => U x * Δ (g : 𝔼 → ℝ) x) := by
    have hi := (LineDeriv.laplacianCLM ℝ 𝔼 𝓓((⊤ : Opens 𝔼), ℝ) g).integrable_smul
      (hA.locallyIntegrableOn (⊤ : Opens 𝔼))
    simpa only [smul_eq_mul, lineDeriv_laplacian_apply, mul_comm] using hi
  have hσInt : Integrable (fun x => σ x * φ x) (groundedSphereArea c R) := by
    simpa only [smul_eq_mul, mul_comm] using
      φ.integrable_smul (hσ.locallyIntegrable.locallyIntegrableOn (⊤ : Opens 𝔼))
  refine ⟨hLapInt φ, hσInt, ?_⟩
  have hχ (x : 𝔼) (hx : |τ x| ≤ d / 8) : χ (τ x) = 1 :=
    χ.one_of_mem_closedBall (by simpa [Real.dist_eq, χ] using hx)
  have hψD : ContDiff ℝ (⊤ : ℕ∞) ψ := (χ.contDiff.comp hτD).mul φ.contDiff
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.mul_left
  have hFzero (x : 𝔼) (hx : τ x < d / 8) : F x = 0 := by
    by_cases hx0 : x ∈ H
    · have hx' : 0 < τ x := (hτmem x).1 hx0
      rw [show F x = (1 - χ (τ x)) * φ x from indicator_of_mem hx0 _,
        hχ x (by rw [abs_of_pos hx']; exact hx.le), sub_self, zero_mul]
    · exact indicator_of_notMem hx0 _
  have hFaway (x : 𝔼) (hx : x ∈ H) : F =ᶠ[𝓝 x] (fun z => (1 - χ (τ z)) * φ z) := by
    filter_upwards [H.isOpen.mem_nhds hx] with z hz
    exact indicator_of_mem hz _
  have hFD : ContDiff ℝ (⊤ : ℕ∞) F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ H
    · have htest : ContDiff ℝ (⊤ : ℕ∞) (fun z : 𝔼 => (1 - χ (τ z)) * φ z) :=
        (contDiff_const.sub (χ.contDiff.comp hτD)).mul φ.contDiff
      exact htest.contDiffAt.congr_of_eventuallyEq (hFaway x hx)
    · have hx' : τ x ≤ 0 := le_of_not_gt ((hτmem x).not.mp hx)
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt hτC continuous_const).mem_nhds
        (show τ x < d / 8 by linarith)] with z hz
      exact hFzero z hz
  have hFc : HasCompactSupport F := by
    refine φ.hasCompactSupport.mono ?_
    intro x hx hφ
    apply hx
    change φ x = 0 at hφ
    by_cases hx' : x ∈ H
    · rw [show F x = (1 - χ (τ x)) * φ x from indicator_of_mem hx' _, hφ, mul_zero]
    · exact indicator_of_notMem hx' _
  have hFs : tsupport F ⊆ H := by
    have hhcl : tsupport F ⊆ {x : 𝔼 | d / 8 ≤ τ x} := by
      apply closure_minimal _ (isClosed_le continuous_const hτC)
      intro x hx
      exact le_of_not_gt (fun hlt => hx (hFzero x hlt))
    intro x hx
    exact (hτmem x).2 (lt_of_lt_of_le (by positivity : 0 < d / 8) (hhcl hx))
  let φfar : 𝓓(H, ℝ) := ⟨F, hFD, hFc, hFs⟩
  let φnear : 𝓓((⊤ : Opens 𝔼), ℝ) := ⟨ψ, hψD, hψc, by simp⟩
  have hNearEq (x : 𝔼) (hx : |τ x| < d / 3) : W =ᶠ[𝓝 x] V := by
    filter_upwards [(isOpen_lt hτC.abs continuous_const).mem_nhds hx] with z hz
    have hη : η (τ z) = 1 := η.one_of_mem_closedBall (by
      change dist (τ z) (0 : ℝ) ≤ d / 3
      rw [Real.dist_eq, sub_zero]
      exact (show |τ z| < d / 3 from hz).le)
    simp [W, hη]
  have hVharm (x : 𝔼) (hx : |τ x| < d) : HarmonicAt V x := by
    apply spherePotential_harmonic
    · rintro rfl
      rw [abs_of_pos htY] at hx
      exact (not_lt_of_ge hdY) hx
    · intro he
      change x = yI at he
      rw [he, abs_of_neg (neg_pos.mp htI)] at hx
      exact (not_lt_of_ge hdI) hx
  have hWD : ContDiff ℝ 2 W := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : |τ x| < d
    · have hcut : ContDiff ℝ 2 (fun z : 𝔼 => η (τ z)) := (η.contDiff.comp hτD).of_le (by simp)
      exact hcut.contDiffAt.mul (hVharm x hx).1
    · have hWzero : W =ᶠ[𝓝 x] (fun _ : 𝔼 => (0 : ℝ)) := by
        have hx' : d / 2 < |τ x| := by linarith [le_of_not_gt hx]
        filter_upwards [(isOpen_lt continuous_const hτC.abs).mem_nhds hx'] with z hz
        have hη : η (τ z) = 0 := η.zero_of_le_dist (by
          change d / 2 ≤ dist (τ z) (0 : ℝ)
          rw [Real.dist_eq, sub_zero]
          exact (show d / 2 < |τ z| from hz).le)
        simp [W, hη]
      exact contDiffAt_const.congr_of_eventuallyEq hWzero
  have hNearZero (x : 𝔼) (hx : d / 4 < |τ x|) : ψ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt continuous_const hτC.abs).mem_nhds hx] with z hz
    have hz' : χ (τ z) = 0 := χ.zero_of_le_dist (by
      change d / 4 ≤ dist (τ z) (0 : ℝ)
      rw [Real.dist_eq, sub_zero]
      exact (show d / 4 < |τ z| from hz).le)
    simp [ψ, hz']
  have hLapZero {f : 𝔼 → ℝ} {x : 𝔼} (he : f =ᶠ[𝓝 x] 0) : Δ f x = 0 := by
    have hl := (laplacian_congr_nhds he).eq_of_nhds
    change Δ f x = Δ (fun _ : 𝔼 => (0 : ℝ)) x at hl
    simpa only [laplacian_const, Pi.zero_apply] using hl
  have hGreenBulk (x : 𝔼) : W x * Δ ψ x - ψ x * Δ W x = V x * Δ ψ x := by
    by_cases hx : |τ x| ≤ d / 4
    · have he := hNearEq x (by linarith)
      have hl := (laplacian_congr_nhds he).trans (hVharm x (by linarith)).2
      simp [he.eq_of_nhds, hl.eq_of_nhds]
    · have he := hNearZero x (lt_of_not_ge hx)
      rw [hLapZero he, show ψ x = 0 from he.eq_of_nhds]
      simp
  have hGreenFace (n : 𝕊) :
      let x := groundedSphereChart c R n
      W x * fderiv ℝ ψ x n.val - ψ x * fderiv ℝ W x n.val =
        (4 * Real.pi) * (σ x * φ x) := by
    dsimp only
    let x := groundedSphereChart c R n
    have hx : ‖x - c‖ = R := sphereChart_norm_sub c hR n
    have ht : τ x = 0 := by simp [τ, hx]
    have hEq := hNearEq x (by rw [ht, abs_zero]; positivity)
    have hzero : V x = 0 := (grounded_sphere_image c q hR hy).2 x (by rwa [dist_eq_norm])
    have hψval : ψ x = φ x := by
      simp [ψ, hχ x (by rw [ht, abs_zero]; positivity)]
    have hVx : DifferentiableAt ℝ V x :=
      (hVharm x (by rw [ht, abs_zero]; exact hd)).1.differentiableAt (by norm_num)
    have hn := normal_derivative_of_density V x n.val hVx
    have hσx : σ x = groundedImageSurfaceCharge V x n.val := by
      change groundedImageSurfaceCharge V x (‖x - c‖⁻¹ • (x - c)) = _
      rw [sphereChart_normal c hR]
    change W x * fderiv ℝ ψ x n.val - ψ x * fderiv ℝ W x n.val = (4 * Real.pi) * (σ x * φ x)
    rw [hEq.eq_of_nhds, hzero, hEq.fderiv_eq, hψval, hn, ← hσx]
    ring
  have hNear := sphereExterior_green c hR W ψ hWD (hψD.of_le (by simp)) hψc
  simp_rw [hGreenBulk, hGreenFace] at hNear
  have hNearPair : (∫ x, U x * Δ ψ x) =
      -(4 * Real.pi) * (∫ x, σ x * φ x ∂groundedSphereArea c R) := by
    rw [sphereArea_integral c hR]
    have he : (fun x => U x * Δ ψ x) =
        (H : Set 𝔼).indicator (fun x => V x * Δ ψ x) := by
      funext x
      by_cases hx : x ∈ H
      · rw [show U x = V x from indicator_of_mem hx _, indicator_of_mem hx]
      · rw [show U x = 0 from indicator_of_notMem hx _, indicator_of_notMem hx, zero_mul]
    rw [he, integral_indicator hH]
    simpa [mul_left_comm, neg_mul, integral_neg, integral_const_mul] using hNear
  have hFarPair := (grounded_sphere_image_point_source c q hR hy φfar).2
  have hFarFull : (∫ x, U x * Δ F x) = -4 * Real.pi * q * φ y := by
    have he : (fun x => U x * Δ F x) = fun x => V x * Δ F x := by
      funext x
      by_cases hx : x ∈ H
      · rw [show U x = V x from indicator_of_mem hx _]
      · have hx' : τ x ≤ 0 := le_of_not_gt ((hτmem x).not.mp hx)
        have hz : F =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isOpen_lt hτC continuous_const).mem_nhds
            (show τ x < d / 8 by linarith)] with z hz
          exact hFzero z hz
        simp only [hLapZero hz, mul_zero]
    have hχy : χ (τ y) = 0 := χ.zero_of_le_dist (by
      have hbd : d / 4 ≤ τ y := by linarith
      simpa [χ, Real.dist_eq, abs_of_pos htY] using hbd)
    have hFy : F y = φ y := by
      rw [show F y = (1 - χ (τ y)) * φ y from indicator_of_mem hy _, hχy, sub_zero, one_mul]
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

/-- The ambient distributional Laplacian is the point source plus the surface charge. -/
theorem grounded_sphere_zero_extension_poisson_distribution (c : 𝔼) (R q : ℝ) (y : 𝔼)
    (hR : 0 < R) (hy : R < dist y c) :
    let Ω : Opens 𝔼 := ⊤
    LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ)
      (Distribution.ofFun Ω (groundedSphereZeroExtension c R q y) volume ⊤) =
      (-4 * Real.pi * q) • (Distribution.delta y : 𝓓'(Ω, ℝ)) -
      (4 * Real.pi) • Distribution.ofFun Ω (groundedSphereSurfaceDensity c R q y)
        (groundedSphereArea c R) ⊤ := by
  dsimp only
  ext φ
  let b := stdOrthonormalBasis ℝ 𝔼
  have hdual (T : 𝓓'((⊤ : Opens 𝔼), ℝ)) :
      LineDeriv.laplacianCLM ℝ 𝔼 𝓓'((⊤ : Opens 𝔼), ℝ) T φ =
        T (LineDeriv.laplacianCLM ℝ 𝔼 𝓓((⊤ : Opens 𝔼), ℝ) φ) := by
    rw [LineDeriv.laplacianCLM_eq_sum b, LineDeriv.laplacianCLM_eq_sum b]
    simp [sum_apply, Distribution.lineDerivOp_apply_apply, map_sum]
  have hU := (sphereZeroExtension_locallyIntegrable c R q y).locallyIntegrableOn (⊤ : Opens 𝔼)
  have hσ := (sphereSurfaceDensity_integrable c q y hR hy).locallyIntegrable.locallyIntegrableOn
    (⊤ : Opens 𝔼)
  rw [hdual, Distribution.ofFun_apply hU]
  change (∫ x, (LineDeriv.laplacianCLM ℝ 𝔼 𝓓((⊤ : Opens 𝔼), ℝ) φ) x *
      groundedSphereZeroExtension c R q y x) =
    (-4 * Real.pi * q) * Distribution.delta y φ -
      (4 * Real.pi) * Distribution.ofFun (⊤ : Opens 𝔼) (groundedSphereSurfaceDensity c R q y)
        (groundedSphereArea c R) ⊤ φ
  rw [Distribution.delta_apply, Distribution.ofFun_apply hσ]
  simpa only [smul_eq_mul, lineDeriv_laplacian_apply, mul_comm] using
    (grounded_sphere_zero_extension_pairing c R q y hR hy φ).2.2

end Coelestis.Electromagnetism
