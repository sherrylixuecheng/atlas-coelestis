import Coelestis.Plasma.GradShafranovAxisExtension
import Coelestis.Plasma.GradShafranovCriticalLimit

/-!
# The normalized Grad–Shafranov residual at the geometric axis (PL-11)

Use the squared-radius flux `ψ(R,Z) = ψ₀ + R² u(R²,Z)` and toroidal profile
`F(a) = (a - ψ₀) g(a)`. For C² `u` and C¹ `g` and pressure profile `p`,
the usual scalar residual at positive radius factors as `R² H(R²,Z)`.
The chain rule computes the radial and axial second derivatives. Cancelling
the radial denominator then yields an expression for `H` that is
continuous at squared radius zero. Its value there is the right radial
limit of the scalar residual divided by `R²`.

The permeability parameter is arbitrary for these scalar identities.
The profiles are prescribed. The results give the axis condition as a
limit of the scalar equation, without a pointwise force-balance hypothesis.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter Set
open scoped Topology

/-- Regular expression for the scalar residual divided by `R²`, with
coordinates `q = (R², Z)`. -/
noncomputable def gsNormalizedAxisResidual (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ)
    (g p : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  let χ := ψ₀ + q.1 * u q
  8 * fluxDerivR u q + 4 * q.1 * fluxDerivR (fluxDerivR u) q +
    fluxDerivZ (fluxDerivZ u) q +
    u q * g χ * (g χ + q.1 * u q * deriv g χ) + μ * deriv p χ

private theorem gs_radial_trace_hasDerivAt (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f)
    (R Z : ℝ) : HasDerivAt (fun t : ℝ => f (t, Z)) (fluxDerivR f (R, Z)) R := by
  have hLine : HasDerivAt (fun t : ℝ => (t, Z)) ((1 : ℝ), (0 : ℝ)) R :=
    (hasDerivAt_id R).prodMk (hasDerivAt_const R Z)
  exact (hf (R, Z)).hasFDerivAt.comp_hasDerivAt R hLine

private theorem gs_axial_trace_hasDerivAt (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f)
    (s Z : ℝ) : HasDerivAt (fun t : ℝ => f (s, t)) (fluxDerivZ f (s, Z)) Z := by
  have hLine : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) Z :=
    (hasDerivAt_const Z s).prodMk (hasDerivAt_id Z)
  exact (hf (s, Z)).hasFDerivAt.comp_hasDerivAt Z hLine

private theorem gs_squared_radial_trace_hasDerivAt (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f)
    (R Z : ℝ) :
    HasDerivAt (fun t : ℝ => f (t ^ 2, Z)) (2 * R * fluxDerivR f (R ^ 2, Z)) R := by
  have hSq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * R) R := by
    convert hasDerivAt_pow 2 R using 1
    ring
  simpa only [Function.comp_def, mul_comm] using
    (gs_radial_trace_hasDerivAt f hf (R ^ 2) Z).comp R hSq

private theorem gs_squared_flux_operator (ψ₀ : ℝ) (u : ℝ × ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (R Z : ℝ) (hR : 0 < R) :
    gradShafranovOperator R (fluxDerivR (gsSquaredFlux ψ₀ u) (R, Z))
      (fluxDerivR (fluxDerivR (gsSquaredFlux ψ₀ u)) (R, Z))
      (fluxDerivZ (fluxDerivZ (gsSquaredFlux ψ₀ u)) (R, Z)) =
      R ^ 2 * (8 * fluxDerivR u (R ^ 2, Z) +
        4 * R ^ 2 * fluxDerivR (fluxDerivR u) (R ^ 2, Z) +
        fluxDerivZ (fluxDerivZ u) (R ^ 2, Z)) := by
  have huDiff := hu.differentiable (by decide)
  have hψ : ContDiff ℝ 2 (gsSquaredFlux ψ₀ u) := by
    unfold gsSquaredFlux
    fun_prop
  have hψDiff := hψ.differentiable (by decide)
  have huDeriv : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by decide)
  have hψDeriv : ContDiff ℝ 1 (fderiv ℝ (gsSquaredFlux ψ₀ u)) := hψ.fderiv_right (by decide)
  have huR : ContDiff ℝ 1 (fluxDerivR u) := huDeriv.clm_apply contDiff_const
  have huZ : ContDiff ℝ 1 (fluxDerivZ u) := huDeriv.clm_apply contDiff_const
  have hψR : ContDiff ℝ 1 (fluxDerivR (gsSquaredFlux ψ₀ u)) := hψDeriv.clm_apply contDiff_const
  have hψZ : ContDiff ℝ 1 (fluxDerivZ (gsSquaredFlux ψ₀ u)) := hψDeriv.clm_apply contDiff_const
  have hSq (r : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
    convert hasDerivAt_pow 2 r using 1 <;> ring
  have hRadial (r : ℝ) : fluxDerivR (gsSquaredFlux ψ₀ u) (r, Z) =
      2 * r * (u (r ^ 2, Z) + r ^ 2 * fluxDerivR u (r ^ 2, Z)) := by
    apply (gs_radial_trace_hasDerivAt _ hψDiff r Z).unique
    apply (((hSq r).mul (gs_squared_radial_trace_hasDerivAt u huDiff r Z)).const_add
      ψ₀).congr_deriv
    ring
  have hAxial (z : ℝ) : fluxDerivZ (gsSquaredFlux ψ₀ u) (R, z) =
      R ^ 2 * fluxDerivZ u (R ^ 2, z) := by
    exact (gs_axial_trace_hasDerivAt _ hψDiff R z).unique
      (((gs_axial_trace_hasDerivAt u huDiff (R ^ 2) z).const_mul (R ^ 2)).const_add ψ₀)
  have hRadial₂ : fluxDerivR (fluxDerivR (gsSquaredFlux ψ₀ u)) (R, Z) =
      2 * u (R ^ 2, Z) + 10 * R ^ 2 * fluxDerivR u (R ^ 2, Z) +
        4 * R ^ 4 * fluxDerivR (fluxDerivR u) (R ^ 2, Z) := by
    have hL := gs_radial_trace_hasDerivAt _ (hψR.differentiable (by decide)) R Z
    simp only [hRadial] at hL
    apply hL.unique
    have hU := gs_squared_radial_trace_hasDerivAt u huDiff R Z
    have hUR := gs_squared_radial_trace_hasDerivAt (fluxDerivR u)
      (huR.differentiable (by decide)) R Z
    have h := ((hasDerivAt_id' R).const_mul 2).mul (hU.add ((hSq R).mul hUR))
    apply h.congr_deriv
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  have hAxial₂ : fluxDerivZ (fluxDerivZ (gsSquaredFlux ψ₀ u)) (R, Z) =
      R ^ 2 * fluxDerivZ (fluxDerivZ u) (R ^ 2, Z) := by
    have hL := gs_axial_trace_hasDerivAt _ (hψZ.differentiable (by decide)) R Z
    simp only [hAxial] at hL
    exact hL.unique ((gs_axial_trace_hasDerivAt (fluxDerivZ u)
      (huZ.differentiable (by decide)) (R ^ 2) Z).const_mul (R ^ 2))
  rw [gradShafranovOperator, hRadial, hRadial₂, hAxial₂]
  field_simp [hR.ne'] <;> ring

/-- At positive radius, the classical residual is `R²` times the regular expression. -/
theorem gradShafranov_residual_eq_radius_sq_mul_normalized
    (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hg : Differentiable ℝ g) (R Z : ℝ) (hR : 0 < R) :
    gradShafranovResidual (gsSquaredFlux ψ₀ u) (gsAxisToroidalProfile ψ₀ g) p μ (R, Z) =
      R ^ 2 * gsNormalizedAxisResidual ψ₀ μ u g p (R ^ 2, Z) := by
  have hToroidal (a : ℝ) : deriv (gsAxisToroidalProfile ψ₀ g) a =
      g a + (a - ψ₀) * deriv g a := by
    have h := (((hasDerivAt_id' a).sub_const ψ₀).mul (hg a).hasDerivAt).deriv
    change deriv ((fun x : ℝ => x - ψ₀) * g) a = _
    simpa only [one_mul] using h
  rw [gradShafranovResidual, gs_squared_flux_operator ψ₀ u hu R Z hR, hToroidal]
  simp only [gsSquaredFlux, gsAxisToroidalProfile, gsNormalizedAxisResidual]
  ring

/-- The regular expression is continuous in the squared-radius and axial coordinates. -/
theorem gradShafranov_normalized_axis_residual_continuous
    (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 1 p) :
    Continuous (gsNormalizedAxisResidual ψ₀ μ u g p) := by
  have hFirst : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by decide)
  have hR : ContDiff ℝ 1 (fluxDerivR u) := hFirst.clm_apply contDiff_const
  have hZ : ContDiff ℝ 1 (fluxDerivZ u) := hFirst.clm_apply contDiff_const
  have hRR : Continuous (fluxDerivR (fluxDerivR u)) :=
    (hR.continuous_fderiv (by decide)).clm_apply continuous_const
  have hZZ : Continuous (fluxDerivZ (fluxDerivZ u)) :=
    (hZ.continuous_fderiv (by decide)).clm_apply continuous_const
  have hRU : Continuous (fluxDerivR u) := hR.continuous
  have huCont := hu.continuous
  have hgCont := hg.continuous
  have hgDeriv := hg.continuous_deriv (by decide)
  have hpDeriv := hp.continuous_deriv (by decide)
  unfold gsNormalizedAxisResidual
  fun_prop

/-- The regular expression on the axis involves the first squared-radius
derivative and the second axial derivative of `u`. -/
theorem gradShafranov_normalized_axis_residual_at_zero
    (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ) (Z : ℝ) :
    gsNormalizedAxisResidual ψ₀ μ u g p (0, Z) =
      8 * fluxDerivR u (0, Z) + fluxDerivZ (fluxDerivZ u) (0, Z) +
        u (0, Z) * (g ψ₀) ^ 2 + μ * deriv p ψ₀ := by
  simp only [gsNormalizedAxisResidual, zero_mul, add_zero]
  ring

/-- The positive-radius quotient has a finite right limit at the geometric axis. -/
theorem gradShafranov_normalized_residual_tendsto_axis
    (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 1 p) (Z : ℝ) :
    Tendsto (fun R => gradShafranovResidual (gsSquaredFlux ψ₀ u)
      (gsAxisToroidalProfile ψ₀ g) p μ (R, Z) / R ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (gsNormalizedAxisResidual ψ₀ μ u g p (0, Z))) := by
  have hPath : Continuous (fun R : ℝ => (R ^ 2, Z)) := by fun_prop
  have hCont := (gradShafranov_normalized_axis_residual_continuous ψ₀ μ u g p hu hg hp).comp
    hPath
  have hAt : ContinuousAt
      (fun R : ℝ => gsNormalizedAxisResidual ψ₀ μ u g p (R ^ 2, Z)) 0 :=
    hCont.continuousAt
  have hLim : Tendsto (fun R : ℝ => gsNormalizedAxisResidual ψ₀ μ u g p (R ^ 2, Z))
      (𝓝[>] (0 : ℝ)) (𝓝 (gsNormalizedAxisResidual ψ₀ μ u g p (0, Z))) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hAt.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with R hR
  change 0 < R at hR
  rw [gradShafranov_residual_eq_radius_sq_mul_normalized ψ₀ μ u g p hu
    (hg.differentiable (by decide)) R Z hR]
  field_simp [hR.ne']

end Coelestis.Plasma
