import Coelestis.Plasma.GradShafranovEquilibriumBridgeAssembly
import Coelestis.Plasma.GradShafranovNormalizedAxisResidual

/-!
# Normalized Grad–Shafranov compatibility through the geometric axis (PL-11)

For the squared-radius flux `ψ(R,Z) = ψ₀ + R² u(R²,Z)` and toroidal profile
`F(s) = (s - ψ₀) g(s)`, take C² `u`, C¹ `g` and pressure profile `p`, and
positive permeability. On the positive-radius part of an open Cartesian
region, require the lifted flux to be nonconstant on every contained ball.

Cartesian force balance on the entire region is then equivalent to vanishing
of the normalized residual at every point. Off the axis the equivalence
follows by dividing the usual scalar equation by `R²`. At an axis point,
continuity extends the equation along a horizontal ray inside the region.
In particular the normalized axis value given by
`gradShafranov_normalized_axis_residual_at_zero` vanishes. The profiles
are prescribed, and the result does not construct a boundary-value solution.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter Set
open scoped Topology

/-- Force balance throughout the open region is equivalent to the normalized
scalar equation throughout it, including on the geometric axis. -/
theorem gradShafranov_normalized_equilibrium_iff_on_open_region
    (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ)
    (Ω : Set (Fin 3 → ℝ)) (hOpen : IsOpen Ω)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 1 p) (hμ : 0 < μ)
    (hNonflat : ∀ x ∈ Ω ∩ {x | 0 < cylRadius x}, ∀ ε > 0,
      Metric.ball x ε ⊆ Ω ∩ {x | 0 < cylRadius x} →
      ∃ y ∈ Metric.ball x ε,
        gsSquaredFlux ψ₀ u (cylRadius y, y 2) ≠ gsSquaredFlux ψ₀ u (cylRadius x, x 2)) :
    (∀ x ∈ Ω, ∀ i, crossProduct (μ⁻¹ • partialCurl3 (gsAxisRegularField ψ₀ u g) x)
      (gsAxisRegularField ψ₀ u g x) i =
      partialDeriv3 (fun y => p (ψ₀ + (gsSquaredCoords y).1 * u (gsSquaredCoords y))) x i) ↔
    (∀ x ∈ Ω, gsNormalizedAxisResidual ψ₀ μ u g p (gsSquaredCoords x) = 0) := by
  have hBridge := gradShafranov_axis_regular_equilibrium_iff_on_open_region
    ψ₀ μ u g p Ω hOpen hu hg hp hμ hNonflat
  have hCoords (x : Fin 3 → ℝ) : (cylRadius x ^ 2, x 2) = gsSquaredCoords x := by
    unfold cylRadius gsSquaredCoords
    rw [Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2)]
  have hFactor (x : Fin 3 → ℝ) (hR : 0 < cylRadius x) :
      gradShafranovResidual (gsSquaredFlux ψ₀ u) (gsAxisToroidalProfile ψ₀ g) p μ
          (cylRadius x, x 2) =
        cylRadius x ^ 2 * gsNormalizedAxisResidual ψ₀ μ u g p (gsSquaredCoords x) := by
    rw [gradShafranov_residual_eq_radius_sq_mul_normalized ψ₀ μ u g p hu
      (hg.differentiable (by decide)) (cylRadius x) (x 2) hR, hCoords]
  constructor
  · intro hBalance
    have hScalar := hBridge.mp hBalance
    have hOffAxis (x : Fin 3 → ℝ) (hx : x ∈ Ω) (hR : 0 < cylRadius x) :
        gsNormalizedAxisResidual ψ₀ μ u g p (gsSquaredCoords x) = 0 := by
      have h := hScalar x ⟨hx, hR⟩
      rw [hFactor x hR] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hR.ne')
    intro x hx
    by_cases hR : 0 < cylRadius x
    · exact hOffAxis x hx hR
    · have hRadiusZero : cylRadius x = 0 :=
        le_antisymm (le_of_not_gt hR) (Real.sqrt_nonneg _)
      have hRadicandZero : x 0 ^ 2 + x 1 ^ 2 = 0 := by
        simpa only [gsSquaredCoords, hRadiusZero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
          (congrArg Prod.fst (hCoords x)).symm
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by
        linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      let path (t : ℝ) : Fin 3 → ℝ := Function.update x 0 t
      have hPath : Continuous path := by
        have hPair : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
        have hUpdate : Continuous (fun q : (Fin 3 → ℝ) × ℝ => Function.update q.1 0 q.2) :=
          continuous_update 0
        exact hUpdate.comp hPair
      have hPathZero : path 0 = x := by
        unfold path
        rw [← hx0, Function.update_eq_self]
      have hPathLimit : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 x) := by
        have hAt : Tendsto path (𝓝 (0 : ℝ)) (𝓝 (path 0)) := hPath.continuousAt
        rw [hPathZero] at hAt
        exact hAt.mono_left nhdsWithin_le_nhds
      have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ Ω :=
        hPathLimit.eventually (hOpen.mem_nhds hx)
      have hVanishing :
          (fun t => gsNormalizedAxisResidual ψ₀ μ u g p (gsSquaredCoords (path t))) =ᶠ[
            𝓝[>] (0 : ℝ)] fun _ => (0 : ℝ) := by
        filter_upwards [hNear, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t htΩ ht
        change 0 < t at ht
        apply hOffAxis (path t) htΩ
        apply Real.sqrt_pos.mpr
        change 0 < (Function.update x 0 t 0) ^ 2 + (Function.update x 0 t 1) ^ 2
        rw [Function.update_self]
        positivity
      have hSquareCoords : Continuous gsSquaredCoords := by
        unfold gsSquaredCoords
        fun_prop
      have hContinuous :=
        (gradShafranov_normalized_axis_residual_continuous ψ₀ μ u g p hu hg hp).comp hSquareCoords
      have hLimit : Tendsto
          (fun t => gsNormalizedAxisResidual ψ₀ μ u g p (gsSquaredCoords (path t)))
          (𝓝[>] (0 : ℝ)) (𝓝 (gsNormalizedAxisResidual ψ₀ μ u g p (gsSquaredCoords x))) :=
        hContinuous.continuousAt.tendsto.comp hPathLimit
      exact tendsto_nhds_unique_of_eventuallyEq hLimit tendsto_const_nhds hVanishing
  · intro hNormalized
    apply hBridge.mpr
    intro x hx
    rw [hFactor x hx.2, hNormalized x hx.1, mul_zero]

end Coelestis.Plasma
