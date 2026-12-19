import Physlib.SpaceAndTime.Space.Derivatives.Curl
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Physlib.SpaceAndTime.Space.Integrals.Basic

/-!
# EL-17 · Continuum magnetostatics

The source is a steady current density on Euclidean three-space. Integrate its
Newton kernel and the Biot–Savart kernel over a compact source region `K` using
Euclidean volume. Outside `K`, differentiation of the Newton potential gives
the Biot–Savart field for any continuous density restricted to `K`. For the
global Maxwell and Ampère statements, the density is required to vanish outside
`K`, so the Poisson source, surface current, and source-region integrals agree.
The Maxwell equations for the curl of the potential also assume that the
potential is C² and satisfies Coulomb gauge and the vector Poisson equation.

The exterior derivative does not treat the source singularity. The potential's
global C² regularity, gauge and Poisson equation are separate hypotheses.

**Proof sketch.** On the product of the exterior and the source region, the
Newton kernel and its observation-point derivative are continuous. Compactness
then permits differentiation under the integral. The two partial derivatives
in each curl component combine into the corresponding cross-product component.
For the Maxwell equations, use the divergence-of-curl and curl-of-curl identities.
-/

namespace Coelestis.Electromagnetism

open Space Matrix MeasureTheory Set
open scoped InnerProductSpace

/-- Newton vector potential of the current in the source region, componentwise. -/
noncomputable def magnetostaticPotential (μ₀ : ℝ) (K : Set (Space 3))
    (J : Space 3 → EuclideanSpace ℝ (Fin 3)) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => ∫ y in K, ((μ₀ / (4 * Real.pi)) * ‖x - y‖⁻¹) * J y i

/-- Biot–Savart kernel for the source vector `current` and displacement
`r` from source to observation point. -/
noncomputable def biotSavartKernel (μ₀ : ℝ) (current : EuclideanSpace ℝ (Fin 3))
    (r : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  ((μ₀ / (4 * Real.pi)) * (‖r‖ ^ 3)⁻¹) • WithLp.toLp 2 (current.ofLp ⨯₃ r.val)

/-- The Biot–Savart field of the current in the source region. -/
noncomputable def biotSavartField (μ₀ : ℝ) (K : Set (Space 3))
    (J : Space 3 → EuclideanSpace ℝ (Fin 3)) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => ∫ y in K, biotSavartKernel μ₀ (J y) (x - y) i

private noncomputable def newtonDerivative (x y : Space 3) : Space 3 →L[ℝ] ℝ :=
  (-(‖x - y‖ ^ 3)⁻¹) • innerSL ℝ (x - y)

set_option maxHeartbeats 800000 in
private theorem hasFDerivAt_newton {x y : Space 3} (hxy : x ≠ y) :
    HasFDerivAt (fun z : Space 3 => ‖z - y‖⁻¹) (newtonDerivative x y) x := by
  have hnorm : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hs := ((hasFDerivAt_id x).sub_const y).norm_sq.sqrt (pow_ne_zero 2 hnorm)
  simp only [id_eq, Real.sqrt_sq (norm_nonneg _), ContinuousLinearMap.comp_id] at hs
  have hi := (hasFDerivAt_inv hnorm).comp x hs
  change HasFDerivAt (fun z : Space 3 => ‖z - y‖⁻¹) _ x at hi
  convert hi using 1
  ext v
  simp only [newtonDerivative, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, _root_.smul_apply, smul_eq_mul]
  field_simp
  ring

private theorem deriv_magnetostaticPotential (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : Continuous J)
    {x : Space 3} (hx : x ∉ K) (i j : Fin 3) :
    ∂[j] (fun z => magnetostaticPotential μ₀ K J z i) x =
      ∫ y in K, ((μ₀ / (4 * Real.pi)) * (-(‖x - y‖ ^ 3)⁻¹)) *
        (x - y) j * J y i := by
  let F (z y : Space 3) : ℝ := ((μ₀ / (4 * Real.pi)) * ‖z - y‖⁻¹) * J y i
  let D (z y : Space 3) : Space 3 →L[ℝ] ℝ :=
    (J y i * (μ₀ / (4 * Real.pi))) • newtonDerivative z y
  have hsep : ∀ p ∈ Kᶜ ×ˢ K, p.1 ≠ p.2 :=
    fun p hp heq => hp.1 (heq.symm ▸ hp.2)
  have hnorm : ∀ p ∈ Kᶜ ×ˢ K, ‖p.1 - p.2‖ ≠ 0 :=
    fun p hp => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hsep p hp))
  have hF : ContinuousOn (Function.uncurry F) (Kᶜ ×ˢ K) := by
    unfold Function.uncurry F
    exact (continuousOn_const.mul ((continuous_fst.sub continuous_snd).norm.continuousOn.inv₀
      hnorm)).mul (by fun_prop)
  have hD : ContinuousOn (Function.uncurry D) (Kᶜ ×ˢ K) := by
    unfold Function.uncurry D newtonDerivative
    have hc : Continuous (fun p : Space 3 × Space 3 => J p.2 i) := by fun_prop
    refine (hc.continuousOn.mul continuousOn_const).smul ?_
    refine (((continuous_fst.sub continuous_snd).norm.pow 3).continuousOn.inv₀
      (fun p hp => pow_ne_zero 3 (hnorm p hp))).neg.smul ?_
    exact (innerSL ℝ).continuous.comp_continuousOn (continuous_fst.sub continuous_snd).continuousOn
  have hdiff (z y : Space 3) (hz : z ∈ Kᶜ) (hy : y ∈ K) :
      HasFDerivAt (fun w => F w y) (D z y) z := by
    convert ((hasFDerivAt_newton (hsep (z, y) ⟨hz, hy⟩)).const_mul
      (μ₀ / (4 * Real.pi))).mul_const (J y i) using 1
    ext v
    simp [D]
    ring
  have hEq : Set.EqOn (fun p : Space 3 × Space 3 =>
      fderiv ℝ (fun z => F z p.2) p.1) (Function.uncurry D) (Kᶜ ×ˢ K) :=
    fun p hp => (hdiff p.1 p.2 hp.1 hp.2).fderiv
  have hderiv := hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) (hK.isClosed.isOpen_compl.mem_nhds hx) hK hK.measurableSet
    hK.measure_lt_top.ne (Set.Subset.rfl) hF
    (fun y hy z hz => (hdiff z y hz hy).differentiableAt.differentiableWithinAt)
    (hD.congr hEq)
  have hDint : IntegrableOn (D x) K := (hD.uncurry_left x hx).integrableOn_compact hK
  change fderiv ℝ (fun z => ∫ y in K, F z y) x (Space.basis j) = _
  rw [hderiv.fderiv]
  have hEq' : (∫ y in K, fderiv ℝ (fun z => F z y) x) = ∫ y in K, D x y := by
    exact setIntegral_congr_fun hK.measurableSet (fun y hy => (hdiff x y hx hy).fderiv)
  rw [hEq', ContinuousLinearMap.integral_apply hDint]
  apply integral_congr_ae
  filter_upwards with y
  simp [D, newtonDerivative, innerSL_apply_apply, Space.inner_basis]
  ring

/-- Outside a compact source region, the curl of the Newton potential is the
Biot–Savart integral. -/
theorem curl_magnetostaticPotential_eq_biotSavart (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : Continuous J)
    {x : Space 3} (hx : x ∉ K) :
    (∇ ⨯ magnetostaticPotential μ₀ K J) x = biotSavartField μ₀ K J x := by
  ext i
  change ∂[i + 1] (fun z => magnetostaticPotential μ₀ K J z (i + 2)) x -
    ∂[i + 2] (fun z => magnetostaticPotential μ₀ K J z (i + 1)) x = _
  rw [deriv_magnetostaticPotential μ₀ hK hJ hx, deriv_magnetostaticPotential μ₀ hK hJ hx]
  have hInt (j k : Fin 3) : IntegrableOn (fun y =>
      ((μ₀ / (4 * Real.pi)) * (-(‖x - y‖ ^ 3)⁻¹)) * (x - y) j * J y k) K := by
    apply ContinuousOn.integrableOn_compact hK
    refine (((continuousOn_const.mul ?_).mul (by fun_prop)).mul (by fun_prop))
    exact (((continuous_const.sub continuous_id).norm.pow 3).continuousOn.inv₀
      (fun y hy => pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
        (fun hxy : x = y => hx (by simpa only [hxy] using hy)))))).neg
  rw [← integral_sub (hInt _ _) (hInt _ _)]
  change (∫ y in K, _) = ∫ y in K, _
  apply integral_congr_ae
  filter_upwards with y
  fin_cases i <;> simp [biotSavartKernel, cross_apply, Matrix.cons_val] <;> ring

/-- A C² Newton potential generated by a current supported in `K` and satisfying
Coulomb gauge and the vector Poisson equation generates a field obeying both
local magnetostatic Maxwell equations. -/
theorem magnetostatic_maxwell (μ₀ : ℝ) (K : Set (Space 3)) (J : Space 3 → EuclideanSpace ℝ (Fin 3))
    (_hJ_support : ∀ x ∉ K, J x = 0)
    (hA : ContDiff ℝ 2 (magnetostaticPotential μ₀ K J))
    (hGauge : (∇ ⬝ magnetostaticPotential μ₀ K J) = 0)
    (hPoisson : Δᵥ (magnetostaticPotential μ₀ K J) = fun x => -(μ₀ • J x)) :
    (∇ ⬝ (∇ ⨯ magnetostaticPotential μ₀ K J)) = 0 ∧
      (∇ ⨯ (∇ ⨯ magnetostaticPotential μ₀ K J)) = fun x => μ₀ • J x := by
  refine ⟨Space.div_of_curl_eq_zero _ hA, ?_⟩
  rw [Space.curl_of_curl _ hA, hGauge, Space.grad_zero, hPoisson]
  funext x
  simp

/-- Oriented flux through a parametrized surface on the unit square. -/
noncomputable def magnetostaticFlux (V : Space 3 → EuclideanSpace ℝ (Fin 3))
    (surface : ℝ → ℝ → Space 3) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
    ⟪V (surface s t), WithLp.toLp 2
      ((fderiv ℝ (fun u => surface u t) s 1).val ⨯₃
       (fderiv ℝ (surface s) t 1).val)⟫_ℝ

/-- Ampère's circulation law for a current supported in `K`, along a loop outside
the source region, assuming Stokes' identity for the curl of the potential
on the oriented loop and spanning surface. -/
theorem magnetostatic_ampere_circulation (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : Continuous J)
    (hJ_support : ∀ x ∉ K, J x = 0)
    (hA : ContDiff ℝ 2 (magnetostaticPotential μ₀ K J))
    (hGauge : (∇ ⬝ magnetostaticPotential μ₀ K J) = 0)
    (hPoisson : Δᵥ (magnetostaticPotential μ₀ K J) = fun x => -(μ₀ • J x))
    {base : Space 3} (loop : Path base base) (surface : ℝ → ℝ → Space 3)
    (hLoop : ∀ t : unitInterval, loop t ∉ K)
    (hStokes : curveIntegral
      (fun x => innerSL ℝ (Space.mk ((∇ ⨯ magnetostaticPotential μ₀ K J) x).ofLp)) loop =
      magnetostaticFlux (∇ ⨯ (∇ ⨯ magnetostaticPotential μ₀ K J)) surface) :
    curveIntegral (fun x => innerSL ℝ (Space.mk (biotSavartField μ₀ K J x).ofLp)) loop =
      μ₀ * magnetostaticFlux J surface := by
  have hcurve : curveIntegral (fun x => innerSL ℝ (Space.mk (biotSavartField μ₀ K J x).ofLp)) loop =
      curveIntegral
        (fun x => innerSL ℝ (Space.mk ((∇ ⨯ magnetostaticPotential μ₀ K J) x).ofLp)) loop := by
    simp only [curveIntegral_def, curveIntegralFun_def]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
    have hout : loop.extend t ∉ K := by
      rw [loop.extend_apply ht']
      exact hLoop ⟨t, ht'⟩
    dsimp only
    rw [curl_magnetostaticPotential_eq_biotSavart μ₀ hK hJ hout]
  rw [hcurve, hStokes, (magnetostatic_maxwell μ₀ K J hJ_support hA hGauge hPoisson).2]
  simp only [magnetostaticFlux, real_inner_smul_left, intervalIntegral.integral_const_mul]

end Coelestis.Electromagnetism
