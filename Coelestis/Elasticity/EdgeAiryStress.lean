import Mathlib

/-!
# EA-20 · Stress from the polar Airy function

For an edge dislocation with x-directed Burgers vector take the supplied
Airy potential −C r log(r) sin(θ). Differentiate in polar coordinates
off the core to recover all three stress components used in EA-37.
Deriving this potential from the displacement jump is outside the claim.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity
open Filter
open scoped Topology

noncomputable def edgeAiry (C r θ : ℝ) := -C * (r * Real.log r) * Real.sin θ

theorem edgeAiry_radial (C r θ : ℝ) (hr : 0 < r) :
    deriv (fun s => edgeAiry C s θ) r = -C * (Real.log r + 1) * Real.sin θ := by
  have h := (((hasDerivAt_id' r).mul (Real.hasDerivAt_log hr.ne')).const_mul (-C)).mul_const
    (Real.sin θ)
  simpa [edgeAiry, hr.ne'] using h.deriv

theorem edgeAiry_angular (C r θ : ℝ) :
    deriv (edgeAiry C r) θ = -C * (r * Real.log r) * Real.cos θ := by
  exact ((Real.hasDerivAt_sin θ).const_mul (-C * (r * Real.log r))).deriv

/-- The polar Airy operator in the order rr, θθ, rθ. -/
theorem edgeAiry_stress (C r θ : ℝ) (hr : 0 < r) :
    deriv (fun s => edgeAiry C s θ) r / r + deriv (deriv (edgeAiry C r)) θ / r ^ 2 =
      -C * Real.sin θ / r ∧
    deriv (deriv (fun s => edgeAiry C s θ)) r = -C * Real.sin θ / r ∧
    -deriv (fun s => deriv (edgeAiry C s) θ / s) r = C * Real.cos θ / r := by
  have hlog := Real.hasDerivAt_log hr.ne'
  have he : deriv (edgeAiry C r) = fun t => -C * (r * Real.log r) * Real.cos t :=
    funext (edgeAiry_angular C r)
  refine ⟨?_, ?_, ?_⟩
  · rw [edgeAiry_radial C r θ hr, he,
      ((Real.hasDerivAt_cos θ).const_mul (-C * (r * Real.log r))).deriv]
    field_simp
    <;> ring
  · have h : deriv (fun s => edgeAiry C s θ) =ᶠ[nhds r]
        fun s => -C * (Real.log s + 1) * Real.sin θ := by
      filter_upwards [lt_mem_nhds hr] with s hs
      exact edgeAiry_radial C s θ hs
    rw [h.deriv_eq, (((hlog.add_const 1).const_mul (-C)).mul_const (Real.sin θ)).deriv]
    ring
  · have h : (fun s => deriv (edgeAiry C s) θ / s) =ᶠ[nhds r]
        fun s => -C * Real.log s * Real.cos θ := by
      filter_upwards [lt_mem_nhds hr] with s hs
      rw [edgeAiry_angular]
      field_simp
      <;> ring
    rw [h.deriv_eq, ((hlog.const_mul (-C)).mul_const (Real.cos θ)).deriv]
    ring

end Coelestis.Elasticity
