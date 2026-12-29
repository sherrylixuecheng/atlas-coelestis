import Coelestis.Electromagnetism.BiotSavart
import CoelestisShared.SpaceNewtonKernel
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# EL-17 · Coulomb gauge and vector Poisson equation for the Newton potential of a current

`Electromagnetism.BiotSavart` proves the local magnetostatic Maxwell equations and the exterior-loop
Ampère law for the Newton vector potential `A = magnetostaticPotential μ₀ K J`, assuming that `A`
is C² (`hA`), satisfies Coulomb gauge `∇ ⬝ A = 0` (`hGauge`) and the vector Poisson equation
`Δᵥ A = -μ₀ J` (`hPoisson`). Here these three hypotheses are derived from conditions on the current
alone:

* `hA` from: `J` is C² and vanishes outside the compact set `K`;
* `hGauge` from: `J` is C¹, vanishes outside the compact set `K`, and `∇ ⬝ J = 0`
  (steady current, continuity equation with `∂ρ/∂t = 0`);
* `hPoisson` from: `J` is C² and vanishes outside the compact set `K`.

**Proof sketch.** Since `J` vanishes outside `K`, each component of `A` is the convolution
`(μ₀ / 4π) (Jᵢ ⋆ N)` with the Newton kernel `N y = ‖y‖⁻¹`, which is locally integrable in three
dimensions (`locallyIntegrable_of_norm_le_rpow`). Mathlib's convolution calculus
(`HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.hasFDerivAt_convolution_left`)
puts the derivatives on the compactly supported smooth factor: `∂ⱼ (Jᵢ ⋆ N) = (∂ⱼ Jᵢ) ⋆ N`. Then
`∇ ⬝ A = (μ₀ / 4π) ((∇ ⬝ J) ⋆ N) = 0`, and `Δ Aᵢ = (μ₀ / 4π) ((Δ Jᵢ) ⋆ N) = -μ₀ Jᵢ` by the Newton
kernel identity `∫ ‖x - y‖⁻¹ Δg(y) dy = -4π g(x)`
(`Coelestis.Shared.integral_inv_norm_sub_mul_space_laplacian`, from the vendored LiebThirring
fundamental solution).

The corollaries `magnetostatic_maxwell_of_current` and `magnetostatic_ampere_circulation_of_current`
restate the two global results of `Electromagnetism.BiotSavart` with `hA`, `hGauge` and `hPoisson`
replaced by these current conditions. The original theorems are unchanged.

Not covered: the Stokes hypothesis `hStokes` of the Ampère circulation law (Stokes' theorem for a
parametrized spanning surface is not available in Mathlib), and currents that are only continuous or
only Hölder continuous (the classical Newton-potential regularity theory).

Catalogue id: EL-17. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Space MeasureTheory Set
open scoped Convolution

/-- The Newton kernel `y ↦ ‖y‖⁻¹` on three-space. -/
private noncomputable def newtonKernelInv (y : Space 3) : ℝ := ‖y‖⁻¹

/-- Convolution of a scalar density with the Newton kernel. -/
private noncomputable def newtonConv (f : Space 3 → ℝ) : Space 3 → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] newtonKernelInv

private theorem newtonKernelInv_locallyIntegrable :
    LocallyIntegrable newtonKernelInv (volume : Measure (Space 3)) := by
  have hrank : Module.finrank ℝ (Space 3) = 3 := Space.finrank_eq_dim
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) ?_ ?_ ?_ ?_
  · rw [hrank]; norm_num
  · rw [hrank]; norm_num
  · filter_upwards with x
    simp [newtonKernelInv, Real.rpow_neg_one]
  · exact (continuous_norm.measurable.inv).aestronglyMeasurable

private theorem newtonConv_apply (f : Space 3 → ℝ) (x : Space 3) :
    newtonConv f x = ∫ t, f t * ‖x - t‖⁻¹ := by
  simp [newtonConv, convolution_def, newtonKernelInv]

private theorem newtonConv_integrable {f : Space 3 → ℝ} (hcf : HasCompactSupport f)
    (hf : Continuous f) (x : Space 3) : Integrable (fun t => f t * ‖x - t‖⁻¹) := by
  have h := hcf.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hf
    newtonKernelInv_locallyIntegrable x
  simpa [ConvolutionExistsAt, newtonKernelInv] using h

private theorem newtonConv_sum (f : Fin 3 → Space 3 → ℝ) (hcf : ∀ j, HasCompactSupport (f j))
    (hf : ∀ j, Continuous (f j)) (x : Space 3) :
    newtonConv (fun t => ∑ j, f j t) x = ∑ j, newtonConv (f j) x := by
  simp only [newtonConv_apply, Finset.sum_mul]
  exact integral_finsetSum _ fun j _ => newtonConv_integrable (hcf j) (hf j) x

private theorem hasCompactSupport_deriv {f : Space 3 → ℝ} (hcf : HasCompactSupport f)
    (j : Fin 3) : HasCompactSupport (∂[j] f) :=
  (hcf.fderiv ℝ).comp_left (g := fun L : Space 3 →L[ℝ] ℝ => L (basis j)) (by simp)

private theorem contDiff_deriv_of {n : ℕ} {f : Space 3 → ℝ} (hf : ContDiff ℝ (n + 1) f)
    (j : Fin 3) : ContDiff ℝ n (∂[j] f) :=
  (hf.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

private theorem newtonConv_contDiff {n : ℕ} {f : Space 3 → ℝ} (hcf : HasCompactSupport f)
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (newtonConv f) :=
  hcf.contDiff_convolution_left (n := (n : ℕ∞)) (ContinuousLinearMap.mul ℝ ℝ) hf
    newtonKernelInv_locallyIntegrable

/-- Derivatives fall on the compactly supported factor. -/
private theorem deriv_newtonConv {f : Space 3 → ℝ} (hcf : HasCompactSupport f)
    (hf : ContDiff ℝ 1 f) (j : Fin 3) : ∂[j] (newtonConv f) = newtonConv (∂[j] f) := by
  funext x
  have h := hcf.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hf
    newtonKernelInv_locallyIntegrable x
  have hex : ConvolutionExistsAt (fderiv ℝ f) newtonKernelInv x
      ((ContinuousLinearMap.mul ℝ ℝ).precompL (Space 3)) volume :=
    (hcf.fderiv ℝ).convolutionExists_left _ (hf.continuous_fderiv one_ne_zero)
      newtonKernelInv_locallyIntegrable x
  change fderiv ℝ (newtonConv f) x (basis j) = _
  rw [newtonConv, h.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex,
    newtonConv, convolution_def]
  rfl

private theorem deriv_const_mul_fun {h : Space 3 → ℝ} (c : ℝ) (hh : Differentiable ℝ h)
    (j : Fin 3) : ∂[j] (fun x => c * h x) = fun x => c * ∂[j] h x := by
  funext x
  change fderiv ℝ (fun x => c * h x) x (basis j) = c * fderiv ℝ h x (basis j)
  rw [fderiv_const_mul (hh x)]
  rfl

/-- Componentwise, the Newton potential of a current vanishing outside `K` is the Newton
convolution of that component. -/
private theorem magnetostaticPotential_apply_eq (μ₀ : ℝ) {K : Set (Space 3)}
    {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ_support : ∀ x ∉ K, J x = 0)
    (x : Space 3) (i : Fin 3) :
    magnetostaticPotential μ₀ K J x i = μ₀ / (4 * Real.pi) * newtonConv (fun y => J y i) x := by
  simp only [magnetostaticPotential, PiLp.toLp_apply]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    rw [hJ_support y hy]; simp), newtonConv_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  ring

private theorem component_hasCompactSupport {K : Set (Space 3)} (hK : IsCompact K)
    {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ_support : ∀ x ∉ K, J x = 0) (i : Fin 3) :
    HasCompactSupport (fun y => J y i) :=
  HasCompactSupport.intro hK fun y hy => by simp [hJ_support y hy]

private theorem component_contDiff {n : ℕ} {J : Space 3 → EuclideanSpace ℝ (Fin 3)}
    (hJ : ContDiff ℝ n J) (i : Fin 3) : ContDiff ℝ n (fun y => J y i) :=
  contDiff_euclidean.1 hJ i

/-- `hA` of `magnetostatic_maxwell` from the current: a C² current vanishing outside a compact set
has a C² Newton potential. -/
theorem magnetostaticPotential_contDiff_of_current (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 2 J)
    (hJ_support : ∀ x ∉ K, J x = 0) :
    ContDiff ℝ 2 (magnetostaticPotential μ₀ K J) := by
  refine contDiff_euclidean.2 fun i => ?_
  have hfun : (fun x => magnetostaticPotential μ₀ K J x i) =
      fun x => μ₀ / (4 * Real.pi) * newtonConv (fun y => J y i) x :=
    funext fun x => magnetostaticPotential_apply_eq μ₀ hJ_support x i
  rw [hfun]
  exact contDiff_const.mul (newtonConv_contDiff (n := 2)
    (component_hasCompactSupport hK hJ_support i) (component_contDiff (n := 2) hJ i))

/-- `hGauge` of `magnetostatic_maxwell` from the current: the Newton potential of a C¹,
divergence-free current vanishing outside a compact set is in Coulomb gauge. -/
theorem magnetostaticPotential_coulombGauge_of_current (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 1 J)
    (hJ_support : ∀ x ∉ K, J x = 0) (hDiv : (∇ ⬝ J) = 0) :
    (∇ ⬝ magnetostaticPotential μ₀ K J) = 0 := by
  have hc := component_hasCompactSupport hK hJ_support
  have hd := component_contDiff (n := 1) hJ
  funext x
  have hcomp (i : Fin 3) : (fun x => magnetostaticPotential μ₀ K J x i) =
      fun x => μ₀ / (4 * Real.pi) * newtonConv (fun y => J y i) x :=
    funext fun x => magnetostaticPotential_apply_eq μ₀ hJ_support x i
  have hterm (i : Fin 3) : ∂[i] (fun x => magnetostaticPotential μ₀ K J x i) x =
      μ₀ / (4 * Real.pi) * newtonConv (∂[i] fun y => J y i) x := by
    rw [hcomp i, deriv_const_mul_fun _
      ((newtonConv_contDiff (n := 1) (hc i) (hd i)).differentiable (by norm_num)),
      deriv_newtonConv (hc i) (hd i)]
  have hsum := newtonConv_sum (fun i => ∂[i] fun y => J y i)
    (fun i => hasCompactSupport_deriv (hc i) i)
    (fun i => (contDiff_deriv_of (n := 0) (by simpa using hd i) i).continuous) x
  have hdivJ : (fun t => ∑ i, ∂[i] (fun y => J y i) t) = fun _ => (0 : ℝ) :=
    funext fun t => congrFun hDiv t
  rw [hdivJ] at hsum
  change ∑ i, ∂[i] (fun x => magnetostaticPotential μ₀ K J x i) x = 0
  simp only [hterm, ← Finset.mul_sum, ← hsum]
  simp [newtonConv_apply]

/-- `hPoisson` of `magnetostatic_maxwell` from the current: the Newton potential of a C² current
vanishing outside a compact set solves the vector Poisson equation `Δᵥ A = -μ₀ J`. -/
theorem magnetostaticPotential_poisson_of_current (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 2 J)
    (hJ_support : ∀ x ∉ K, J x = 0) :
    Δᵥ (magnetostaticPotential μ₀ K J) = fun x => -(μ₀ • J x) := by
  funext x
  ext i
  set c : ℝ := μ₀ / (4 * Real.pi)
  set g : Space 3 → ℝ := fun y => J y i
  have hcg : HasCompactSupport g := component_hasCompactSupport hK hJ_support i
  have hg2 : ContDiff ℝ 2 g := component_contDiff (n := 2) hJ i
  have hg1 : ContDiff ℝ 1 g := hg2.of_le (by norm_num)
  have hcomp : (fun x => magnetostaticPotential μ₀ K J x i) = fun x => c * newtonConv g x :=
    funext fun x => magnetostaticPotential_apply_eq μ₀ hJ_support x i
  have hdj (j : Fin 3) : ContDiff ℝ 1 (∂[j] g) := contDiff_deriv_of (n := 1) hg2 j
  have hcdj (j : Fin 3) : HasCompactSupport (∂[j] g) := hasCompactSupport_deriv hcg j
  have hfirst (j : Fin 3) : ∂[j] (fun x => c * newtonConv g x) =
      fun x => c * newtonConv (∂[j] g) x := by
    rw [deriv_const_mul_fun _ ((newtonConv_contDiff (n := 1) hcg hg1).differentiable
      (by norm_num)), deriv_newtonConv hcg hg1]
  have hsecond (j : Fin 3) : ∂[j] (∂[j] (fun x => c * newtonConv g x)) x =
      c * newtonConv (∂[j] (∂[j] g)) x := by
    rw [hfirst j, deriv_const_mul_fun _ ((newtonConv_contDiff (n := 1) (hcdj j)
      (hdj j)).differentiable (by norm_num)), deriv_newtonConv (hcdj j) (hdj j)]
  have hsum := newtonConv_sum (fun j => ∂[j] (∂[j] g))
    (fun j => hasCompactSupport_deriv (hcdj j) j)
    (fun j => (contDiff_deriv_of (n := 0) (by simpa using hdj j) j).continuous) x
  have hlap : Δ g = fun t => ∑ j, ∂[j] (∂[j] g) t := laplacian_eq_sum_snd_deriv g
  have hkey := Coelestis.Shared.integral_inv_norm_sub_mul_space_laplacian hg2 hcg x
  change Δ (fun x => magnetostaticPotential μ₀ K J x i) x = -(μ₀ * J x i)
  rw [hcomp, laplacian_eq_sum_snd_deriv]
  show ∑ j, ∂[j] (∂[j] (fun x => c * newtonConv g x)) x = _
  rw [Finset.sum_congr rfl fun j _ => hsecond j, ← Finset.mul_sum, ← hsum, ← hlap,
    newtonConv_apply]
  have hrw : (fun t => Δ g t * ‖x - t‖⁻¹) = fun t => ‖t - x‖⁻¹ * Δ g t := by
    funext t
    rw [norm_sub_rev, mul_comm]
  rw [hrw, hkey]
  simp only [c, g]
  field_simp [Real.pi_ne_zero]

/-- The local magnetostatic Maxwell equations for the Newton potential of a steady current:
a C², divergence-free current vanishing outside a compact set. The hypotheses `hA`, `hGauge` and
`hPoisson` of `magnetostatic_maxwell` are derived. -/
theorem magnetostatic_maxwell_of_current (μ₀ : ℝ) {K : Set (Space 3)} (hK : IsCompact K)
    {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 2 J)
    (hJ_support : ∀ x ∉ K, J x = 0) (hDiv : (∇ ⬝ J) = 0) :
    (∇ ⬝ (∇ ⨯ magnetostaticPotential μ₀ K J)) = 0 ∧
      (∇ ⨯ (∇ ⨯ magnetostaticPotential μ₀ K J)) = fun x => μ₀ • J x :=
  magnetostatic_maxwell μ₀ K J hJ_support
    (magnetostaticPotential_contDiff_of_current μ₀ hK hJ hJ_support)
    (magnetostaticPotential_coulombGauge_of_current μ₀ hK (hJ.of_le (by norm_num)) hJ_support hDiv)
    (magnetostaticPotential_poisson_of_current μ₀ hK hJ hJ_support)

/-- Ampère's circulation law for the Biot–Savart field of a steady current (C², divergence-free,
vanishing outside a compact set), along a loop outside the source region. Only Stokes' identity
for the curl of the potential on the loop and spanning surface is still assumed. -/
theorem magnetostatic_ampere_circulation_of_current (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 2 J)
    (hJ_support : ∀ x ∉ K, J x = 0) (hDiv : (∇ ⬝ J) = 0)
    {base : Space 3} (loop : Path base base) (surface : ℝ → ℝ → Space 3)
    (hLoop : ∀ t : unitInterval, loop t ∉ K)
    (hStokes : curveIntegral
      (fun x => innerSL ℝ (Space.mk ((∇ ⨯ magnetostaticPotential μ₀ K J) x).ofLp)) loop =
      magnetostaticFlux (∇ ⨯ (∇ ⨯ magnetostaticPotential μ₀ K J)) surface) :
    curveIntegral (fun x => innerSL ℝ (Space.mk (biotSavartField μ₀ K J x).ofLp)) loop =
      μ₀ * magnetostaticFlux J surface :=
  magnetostatic_ampere_circulation μ₀ hK hJ.continuous hJ_support
    (magnetostaticPotential_contDiff_of_current μ₀ hK hJ hJ_support)
    (magnetostaticPotential_coulombGauge_of_current μ₀ hK (hJ.of_le (by norm_num)) hJ_support hDiv)
    (magnetostaticPotential_poisson_of_current μ₀ hK hJ hJ_support) loop surface hLoop hStokes

end Coelestis.Electromagnetism
