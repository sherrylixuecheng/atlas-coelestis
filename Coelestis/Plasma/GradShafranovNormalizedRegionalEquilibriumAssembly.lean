import Coelestis.Plasma.GradShafranovEquilibriumBridgeAssembly
import Coelestis.Plasma.GradShafranovNormalizedAxisResidual
import Coelestis.Plasma.GradShafranovAxisCompatibilityAssembly

/-!
# PL-11 · Grad–Shafranov equilibrium through the geometric axis

For the regular squared-radius flux, Cartesian force balance on an open
region is equivalent to vanishing of the normalized scalar residual
on the entire region. At positive radius the classical residual is the
normalized residual times the radius squared. The normalized residual
is continuous, and positive-radius points approach every axis point
inside the open region. The resulting axial relation applies to
equilibria on an open region, with the off-axis nonflatness condition
and the regular squared-radius profiles retained.
See Grad and Rubin (1958), DOI 10.1016/0891-3919(58)90139-6.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter Set
open scoped Topology

private theorem axis_radial_squared_eq (x : Fin 3 → ℝ) :
    cylRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  unfold cylRadius
  exact Real.sq_sqrt (by positivity)

private theorem open_region_subset_closure_positive_radius
    (Ω : Set (Fin 3 → ℝ)) (hOpen : IsOpen Ω) :
    Ω ⊆ closure (Ω ∩ {x | 0 < cylRadius x}) := by
  intro x hx
  by_cases hR : 0 < cylRadius x
  · exact subset_closure ⟨hx, hR⟩
  have hZero : cylRadius x = 0 := le_antisymm (le_of_not_gt hR) (Real.sqrt_nonneg _)
  have hSq : x 0 ^ 2 + x 1 ^ 2 = 0 := by
    simpa only [hZero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using (axis_radial_squared_eq x).symm
  have hx₀ : x 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  let ray (r : ℝ) := x + r • (Pi.single (0 : Fin 3) (1 : ℝ))
  have hRay : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have hRay₀ : ray 0 = x := by simp [ray]
  have hTendsto : Tendsto ray (𝓝 (0 : ℝ)) (𝓝 x) := by
    have hBase : Tendsto ray (𝓝 (0 : ℝ)) (𝓝 (ray 0)) := hRay.continuousAt
    simpa only [hRay₀] using hBase
  have hRightLimit : Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝 x) :=
    hTendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto hRightLimit
  have hNear : ∀ᶠ r in 𝓝 (0 : ℝ), ray r ∈ Ω := hTendsto.eventually (hOpen.mem_nhds hx)
  have hRight : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  filter_upwards [hNear.filter_mono nhdsWithin_le_nhds, hRight] with r hIn hr
  have hCoord : ray r 0 = r := by simp [ray, hx₀]
  refine ⟨hIn, ?_⟩
  change 0 < Real.sqrt ((ray r 0) ^ 2 + (ray r 1) ^ 2)
  rw [hCoord]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg _))

/-- Independent closure proof of the normalized equilibrium equivalence. -/
private theorem gradShafranov_normalized_equilibrium_iff_on_open_region_via_closure
    (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ)
    (Ω : Set (Fin 3 → ℝ)) (hOpen : IsOpen Ω)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 1 p) (hμ : 0 < μ)
    (hNonflat : ∀ x ∈ Ω ∩ {x | 0 < cylRadius x}, ∀ ε > 0,
      Metric.ball x ε ⊆ Ω ∩ {x | 0 < cylRadius x} →
      ∃ y ∈ Metric.ball x ε,
        gsSquaredFlux ψ₀ u (cylRadius y, y 2) ≠ gsSquaredFlux ψ₀ u (cylRadius x, x 2))
    : (∀ x ∈ Ω, ∀ i, crossProduct (μ⁻¹ • partialCurl3 (gsAxisRegularField ψ₀ u g) x)
      (gsAxisRegularField ψ₀ u g x) i =
      partialDeriv3 (fun y => p (ψ₀ + (gsSquaredCoords y).1 * u (gsSquaredCoords y))) x i) ↔
      (∀ x ∈ Ω, gsNormalizedAxisResidual ψ₀ μ u g p (gsSquaredCoords x) = 0) := by
  let S := Ω ∩ {x | 0 < cylRadius x}
  let N (x : Fin 3 → ℝ) := gsNormalizedAxisResidual ψ₀ μ u g p (gsSquaredCoords x)
  have hN : Continuous N :=
    (gradShafranov_normalized_axis_residual_continuous ψ₀ μ u g p hu hg hp).comp (by
      unfold gsSquaredCoords
      fun_prop)
  have hDivide (x : Fin 3 → ℝ) (hR : 0 < cylRadius x) :
      gradShafranovResidual (gsSquaredFlux ψ₀ u) (gsAxisToroidalProfile ψ₀ g) p μ
        (cylRadius x, x 2) = cylRadius x ^ 2 * N x := by
    simpa only [N, gsSquaredCoords, axis_radial_squared_eq] using
      gradShafranov_residual_eq_radius_sq_mul_normalized ψ₀ μ u g p hu
        (hg.differentiable (by decide)) (cylRadius x) (x 2) hR
  refine (gradShafranov_axis_regular_equilibrium_iff_on_open_region
    ψ₀ μ u g p Ω hOpen hu hg hp hμ hNonflat).trans ?_
  constructor
  · intro hOff x hx
    have hSub : S ⊆ {x | N x = 0} := by
      intro y hy
      have hZero : cylRadius y ^ 2 * N y = 0 := (hDivide y hy.2).symm.trans (hOff y hy)
      exact (mul_eq_zero.mp hZero).resolve_left (pow_ne_zero _ hy.2.ne')
    have hClosed : IsClosed {x | N x = 0} := isClosed_eq hN continuous_const
    exact closure_minimal hSub hClosed (open_region_subset_closure_positive_radius Ω hOpen hx)
  · intro hZero x hx
    have hNzero : N x = 0 := hZero x hx.1
    rw [hDivide x hx.2, hNzero, mul_zero]

/-- The explicit normalized scalar equation at an axis point of an open equilibrium region. -/
theorem gradShafranov_normalized_axis_equation_of_regional_balance
    (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ)
    (Ω : Set (Fin 3 → ℝ)) (hOpen : IsOpen Ω)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 1 p) (hμ : 0 < μ)
    (hNonflat : ∀ x ∈ Ω ∩ {x | 0 < cylRadius x}, ∀ ε > 0,
      Metric.ball x ε ⊆ Ω ∩ {x | 0 < cylRadius x} →
      ∃ y ∈ Metric.ball x ε,
        gsSquaredFlux ψ₀ u (cylRadius y, y 2) ≠ gsSquaredFlux ψ₀ u (cylRadius x, x 2))
    (hBalance : (∀ x ∈ Ω, ∀ i, crossProduct (μ⁻¹ • partialCurl3 (gsAxisRegularField ψ₀ u g) x)
      (gsAxisRegularField ψ₀ u g x) i =
      partialDeriv3 (fun y => p (ψ₀ + (gsSquaredCoords y).1 * u (gsSquaredCoords y))) x i))
    (x : Fin 3 → ℝ) (hx : x ∈ Ω) (hAxis : cylRadius x = 0) :
    8 * fluxDerivR u (0, x 2) + fluxDerivZ (fluxDerivZ u) (0, x 2) +
      u (0, x 2) * (g ψ₀) ^ 2 + μ * deriv p ψ₀ = 0 := by
  have h := (gradShafranov_normalized_equilibrium_iff_on_open_region_via_closure
    ψ₀ μ u g p Ω hOpen hu hg hp hμ hNonflat).mp hBalance x hx
  have hSq : x 0 ^ 2 + x 1 ^ 2 = 0 := by
    simpa only [hAxis, zero_pow (by decide : (2 : ℕ) ≠ 0)] using (axis_radial_squared_eq x).symm
  rw [show gsSquaredCoords x = (0, x 2) from Prod.ext hSq rfl,
    gradShafranov_normalized_axis_residual_at_zero] at h
  exact h

end Coelestis.Plasma
