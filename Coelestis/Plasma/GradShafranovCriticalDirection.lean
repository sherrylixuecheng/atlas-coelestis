import Coelestis.Plasma.GradShafranovCriticalLimit
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# PL-110 · Regular points approaching a nonflat Grad–Shafranov critical point

At a meridional critical point, a nonzero second derivative in one
direction makes the first directional derivative nonzero along that
direction sufficiently close to, and away from, the point. At positive
radius the meridional path lifts into Cartesian space at fixed azimuth.
If the nearby regular points obey the actual Cartesian force balance,
their accumulation gives the scalar residual at the critical point
by the PL-88 limit theorem.

The direction hypothesis applies to nondegenerate meridional O and X
points and does not require a classification of the level sets. This
treats positive radius and prescribed C¹ profiles. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace Coelestis.Plasma

/-- A nonzero second directional derivative produces regular nearby points
along the punctured meridional line through a critical point. -/
theorem gradShafranov_eventually_regular_direction
    (ψ : ℝ × ℝ → ℝ) (q v : ℝ × ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hCritical : fderiv ℝ ψ q = 0)
    (hSecond : (fderiv ℝ (fderiv ℝ ψ) q v) v ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ),
      fluxDerivR ψ (q + s • v) ≠ 0 ∨ fluxDerivZ ψ (q + s • v) ≠ 0 := by
  let g (z : ℝ × ℝ) := fderiv ℝ ψ z v
  have hC1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by decide)
  have hSmooth : DifferentiableAt ℝ (fderiv ℝ ψ) q :=
    hC1.differentiable (by decide) q
  have hg : fderiv ℝ g q v = (fderiv ℝ (fderiv ℝ ψ) q v) v := by
    dsimp only [g]
    rw [fderiv_clm_apply hSmooth (differentiableAt_const v)]
    simp
  have hPath : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
  have hDiff : DifferentiableAt ℝ g q := hSmooth.clm_apply (differentiableAt_const v)
  have hAlong : HasDerivAt (fun s : ℝ => g (q + s • v))
      ((fderiv ℝ (fderiv ℝ ψ) q v) v) 0 := by
    rw [← hg]
    exact hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPath (by simp)
  have hNonzero : ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ), g (q + s • v) ≠ 0 := by
    simpa [g, hCritical] using hAlong.eventually_ne hSecond
  filter_upwards [hNonzero] with s hs
  by_contra! hz
  apply hs
  let L := fderiv ℝ ψ (q + s • v)
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp [smul_eq_mul]
  change L v = 0
  have h₁ : L (1, 0) = 0 := hz.1
  have h₂ : L (0, 1) = 0 := hz.2
  calc
    L v = L (v.1 • (1, 0) + v.2 • (0, 1)) := congrArg L hv
    _ = 0 := by
      simp only [map_add, ContinuousLinearMap.map_smul, h₁, h₂, smul_zero, add_zero]

private theorem critical_direction_lift_radius (x : Fin 3 → ℝ) (hx : 0 < cylRadius x)
    (r z : ℝ) (hr : 0 < r) :
    cylRadius ![r / cylRadius x * x 0, r / cylRadius x * x 1, z] = r := by
  let k := r / cylRadius x
  have hk : 0 ≤ k := div_nonneg hr.le hx.le
  change Real.sqrt ((k * x 0) ^ 2 + (k * x 1) ^ 2) = r
  rw [show (k * x 0) ^ 2 + (k * x 1) ^ 2 = k ^ 2 * (x 0 ^ 2 + x 1 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk]
  exact div_mul_cancel₀ r hx.ne'

/-- The scalar equation holds at a positive-radius critical point with a
nonzero second directional derivative and locally balanced regular points. -/
theorem gradShafranov_of_nonzero_second_direction
    (ψ : ℝ × ℝ → ℝ) (F p : ℝ → ℝ) (μ : ℝ) (x : Fin 3 → ℝ) (v : ℝ × ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hF : ContDiff ℝ 1 F) (hp : ContDiff ℝ 1 p) (hμ : 0 < μ)
    (hR : 0 < cylRadius x)
    (hCritical : fderiv ℝ ψ (cylRadius x, x 2) = 0)
    (hSecond : (fderiv ℝ (fderiv ℝ ψ) (cylRadius x, x 2) v) v ≠ 0)
    (hBalance : ∀ᶠ y in 𝓝 x,
      (fluxDerivR ψ (cylRadius y, y 2) ≠ 0 ∨ fluxDerivZ ψ (cylRadius y, y 2) ≠ 0) →
      ∀ i, crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ F) y) (axisymField ψ F y) i =
        partialDeriv3 (fun z => p (ψ (cylRadius z, z 2))) y i) :
    gradShafranovResidual ψ F p μ (cylRadius x, x 2) = 0 := by
  let q := (cylRadius x, x 2)
  let r (s : ℝ) := q.1 + s * v.1
  let z (s : ℝ) := q.2 + s * v.2
  let γ (s : ℝ) : Fin 3 → ℝ := ![r s / q.1 * x 0, r s / q.1 * x 1, z s]
  have hγ : Continuous γ := by
    apply continuous_pi fun i => ?_
    fin_cases i
    · change Continuous (fun s : ℝ => (q.1 + s * v.1) / q.1 * x 0)
      fun_prop
    · change Continuous (fun s : ℝ => (q.1 + s * v.1) / q.1 * x 1)
      fun_prop
    · change Continuous (fun s : ℝ => q.2 + s * v.2)
      fun_prop
  have hγ0 : γ 0 = x := by
    ext i
    fin_cases i <;> simp [γ, r, z, q, hR.ne']
  have hγN : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := hγ0 ▸ hγ.continuousAt
  have hγP : Tendsto γ (𝓝[≠] (0 : ℝ)) (𝓝 x) := hγN.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ), 0 < r s := by
    have hr : Continuous r := by dsimp [r]; fun_prop
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply hr.continuousAt.eventually
    exact (lt_mem_nhds (by simpa [r, q] using hR))
  have hNear := gradShafranov_eventually_regular_direction ψ q v hψ hCritical hSecond
  apply gradShafranov_of_regular_balance_limit ψ F p μ x hψ hF hp hμ hR
  apply mem_closure_of_tendsto hγP
  filter_upwards [hNear, hPos, hγP.eventually hBalance] with s hs hRs hBal
  have hrad : cylRadius (γ s) = r s := critical_direction_lift_radius x hR (r s) (z s) hRs
  have hcoord : (cylRadius (γ s), γ s 2) = q + s • v := by
    rw [hrad]
    rfl
  have hReg : fluxDerivR ψ (cylRadius (γ s), γ s 2) ≠ 0 ∨
      fluxDerivZ ψ (cylRadius (γ s), γ s 2) ≠ 0 := by simpa only [hcoord] using hs
  exact ⟨hrad.symm ▸ hRs, hReg, hBal hReg⟩

end Coelestis.Plasma
