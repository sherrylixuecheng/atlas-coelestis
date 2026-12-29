import Coelestis.Plasma.GradShafranovCriticalLimit

/-!
# Grad–Shafranov equivalence on an open positive-radius region (PL-112)

On an open Cartesian region off the axis, suppose the lifted flux
`x ↦ ψ (cylRadius x, x 2)` is nonconstant on every ball contained in the region.
Then meridionally regular points are dense in the region: if both meridional
derivatives vanish on a ball, the lifted differential vanishes there and the
mean-value inequality makes the lifted flux constant on the ball.

For C² flux and prescribed C¹ toroidal and pressure profiles, regional
Cartesian force balance implies the scalar equation by continuity from the
regular points. Conversely, the scalar equation gives force balance at regular
points, and force balance holds pointwise at critical points independently of
the scalar equation. Neither profile construction nor the geometric axis is
covered.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Set

private theorem meridional_differential_eq_zero (L : (ℝ × ℝ) →L[ℝ] ℝ)
    (hRadial : L (1, 0) = 0) (hAxial : L (0, 1) = 0) : L = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have hDecomp : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
    rcases v with ⟨a, b⟩
    simp
  rw [hDecomp, map_add, map_smul, map_smul, hRadial, hAxial]
  simp

/-- Meridionally regular points are dense in an open positive-radius region
whose lifted flux has no locally constant patch. -/
theorem gradShafranov_regular_points_dense
    (ψ : ℝ × ℝ → ℝ) (Ω : Set (Fin 3 → ℝ)) (hOpen : IsOpen Ω)
    (hψ : Differentiable ℝ ψ) (hRadius : ∀ x ∈ Ω, 0 < cylRadius x)
    (hNonflat : ∀ x ∈ Ω, ∀ ε > 0, Metric.ball x ε ⊆ Ω →
      ∃ y ∈ Metric.ball x ε, ψ (cylRadius y, y 2) ≠ ψ (cylRadius x, x 2)) :
    Ω ⊆ closure {x ∈ Ω |
      fluxDerivR ψ (cylRadius x, x 2) ≠ 0 ∨ fluxDerivZ ψ (cylRadius x, x 2) ≠ 0} := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hOpen x hx
  let ε := min δ r
  have hε : 0 < ε := lt_min hδ hr
  have hSubset : Metric.ball x ε ⊆ Ω :=
    (Metric.ball_subset_ball (min_le_right δ r)).trans hBall
  suffices ∃ y ∈ Metric.ball x ε,
      fluxDerivR ψ (cylRadius y, y 2) ≠ 0 ∨ fluxDerivZ ψ (cylRadius y, y 2) ≠ 0 by
    obtain ⟨y, hy, hRegular⟩ := this
    refine ⟨y, ⟨hSubset hy, hRegular⟩, ?_⟩
    exact (Metric.mem_ball'.mp hy).trans_le (min_le_left δ r)
  by_contra! hFlat
  let g : (Fin 3 → ℝ) → ℝ := fun y => ψ (cylRadius y, y 2)
  have hDerivative (z : Fin 3 → ℝ) (hz : z ∈ Metric.ball x ε) :
      HasFDerivAt (𝕜 := ℝ) g 0 z := by
    have hRadicand : 0 < z 0 ^ 2 + z 1 ^ 2 := Real.sqrt_pos.mp (hRadius z (hSubset hz))
    have hRadial : DifferentiableAt ℝ cylRadius z :=
      (show DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y 0 ^ 2 + y 1 ^ 2) z by fun_prop).sqrt
        hRadicand.ne'
    have hCoords : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => (cylRadius y, y 2)) z :=
      hRadial.prodMk (by fun_prop)
    have hZero := meridional_differential_eq_zero (fderiv ℝ ψ (cylRadius z, z 2))
      (hFlat z hz).1 (hFlat z hz).2
    have hDeriv := (hψ (cylRadius z, z 2)).hasFDerivAt.comp z hCoords.hasFDerivAt
    simpa [g, Function.comp_def, hZero] using hDeriv
  obtain ⟨y, hy, hDifferent⟩ := hNonflat x hx ε hε hSubset
  apply hDifferent
  exact (convex_ball x ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun z hz => (hDerivative z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, (hDerivative z hz).fderiv])
    hy (Metric.mem_ball_self hε)

/-- Regional equivalence of actual Cartesian force balance and the scalar
Grad–Shafranov equation, including at degenerate flux critical points. -/
theorem gradShafranov_cartesian_iff_on_open_region
    (ψ : ℝ × ℝ → ℝ) (F p : ℝ → ℝ) (μ : ℝ)
    (Ω : Set (Fin 3 → ℝ)) (hOpen : IsOpen Ω)
    (hψ : ContDiff ℝ 2 ψ) (hF : ContDiff ℝ 1 F) (hp : ContDiff ℝ 1 p) (hμ : 0 < μ)
    (hRadius : ∀ x ∈ Ω, 0 < cylRadius x)
    (hNonflat : ∀ x ∈ Ω, ∀ ε > 0, Metric.ball x ε ⊆ Ω →
      ∃ y ∈ Metric.ball x ε, ψ (cylRadius y, y 2) ≠ ψ (cylRadius x, x 2)) :
    (∀ x ∈ Ω, ∀ i, crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ F) x)
      (axisymField ψ F x) i = partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x i) ↔
    (∀ x ∈ Ω, gradShafranovResidual ψ F p μ (cylRadius x, x 2) = 0) := by
  have hFDiff := hF.differentiable (by decide)
  have hpDiff := hp.differentiable (by decide)
  constructor
  · intro hBalance x hx
    apply gradShafranov_of_regular_balance_limit ψ F p μ x hψ hF hp hμ (hRadius x hx)
    refine closure_mono ?_ (gradShafranov_regular_points_dense ψ Ω hOpen
      (hψ.differentiable (by decide)) hRadius hNonflat hx)
    rintro y ⟨hy, hRegular⟩
    exact ⟨hRadius y hy, hRegular, hBalance y hy⟩
  · intro hResidual x hx
    by_cases hRegular : fluxDerivR ψ (cylRadius x, x 2) ≠ 0 ∨
        fluxDerivZ ψ (cylRadius x, x 2) ≠ 0
    · exact (gradShafranov_cartesian_iff ψ F (deriv F) p (deriv p) μ x hψ
        (fun s => (hFDiff s).hasDerivAt) (fun s => (hpDiff s).hasDerivAt)
        hμ (hRadius x hx) hRegular).mpr (hResidual x hx)
    · push Not at hRegular
      exact gradShafranov_critical_point_balance ψ F p μ x hψ hFDiff hpDiff (hRadius x hx)
        (meridional_differential_eq_zero _ hRegular.1 hRegular.2)

end Coelestis.Plasma
