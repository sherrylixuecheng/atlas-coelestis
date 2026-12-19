import Mathlib

/-!
# MK-12 · Exterior radial Mullins–Sekerka problem

The radially symmetric quasistatic diffusion equation is in divergence form
`(r² u')' = 0`. With Gibbs–Thomson value `2Γ/R` at the sphere and
driving concentration `Δ` at infinity, the solution is unique and has a
Coulomb tail. Its derivative and Stefan velocity supply the background
for the shape analysis. Nonspherical curvature linearization is a separate step.
Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Filter Set
open scoped Topology

/-- The unique radial field with prescribed radius and far-field values. -/
theorem mullinsSekerka_radial_solution
    (u : ℝ → ℝ) (R Γ Δ : ℝ) (hR : 0 < R)
    (hu : Differentiable ℝ u)
    (hLap : ∀ r > R, HasDerivAt (fun x => x ^ 2 * deriv u x) 0 r)
    (hBoundary : u R = 2 * Γ / R)
    (hFar : Tendsto u atTop (𝓝 Δ)) :
    ∀ r ≥ R, u r = Δ + (2 * Γ / R - Δ) * R / r := by
  let K := (R + 1) ^ 2 * deriv u (R + 1)
  have hconst : EqOn (fun x => x ^ 2 * deriv u x) (fun _ => K) (Ioi R) := by
    apply isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi R).isPreconnected
    · exact fun x hx => (hLap x hx).differentiableAt.differentiableWithinAt
    · exact differentiableOn_const _
    · exact fun x hx => by rw [(hLap x hx).deriv, deriv_const]
    · show R < R + 1
      linarith
    · rfl
  have hK (r : ℝ) (hr : r ∈ Ioi R) : deriv u r = K / r ^ 2 := by
    exact eq_div_iff (pow_ne_zero _ (hR.trans hr).ne') |>.mpr
      (by simpa only [mul_comm] using hconst hr)
  have hconst' : EqOn (fun r => u r + K / r) (fun _ => u (R+1) + K/(R+1)) (Ioi R) := by
    apply isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi R).isPreconnected
    · exact fun x hx => ((hu x).hasDerivAt.add
          (((hasDerivAt_id x).inv (hR.trans hx).ne').const_mul K)).differentiableAt.differentiableWithinAt
    · exact differentiableOn_const _
    · intro x hx
      have hx0 := (hR.trans hx).ne'
      have hd : HasDerivAt (fun r => u r + K / r) 0 x := by
        convert ((hu x).hasDerivAt.add (((hasDerivAt_id x).inv hx0).const_mul K)) using 1
        · funext r
          simp [div_eq_mul_inv]
        · rw [hK x hx]
          simp only [id_eq]

          ring
      rw [hd.deriv, deriv_const]
    · show R < R + 1
      linarith
    · rfl
  have hInfinity : Tendsto (fun x : ℝ => u x + K / x) atTop (𝓝 Δ) := by
    simpa [div_eq_mul_inv] using hFar.add (tendsto_inv_atTop_zero.const_mul K)
  have hc : u (R + 1) + K / (R + 1) = Δ := by
    apply tendsto_nhds_unique _ hInfinity
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop R] with x hx
    exact (hconst' hx).symm
  have hrel (r : ℝ) (hr : r ≥ R) : u r + K / r = Δ := by
    rcases hr.eq_or_lt with rfl | hr
    · have hlim : Tendsto (fun x : ℝ => u x + K / x) (𝓝[>] R) (𝓝 (u R + K / R)) :=
        ((hu R).continuousAt.add (continuousAt_const.div continuousAt_id hR.ne')).continuousWithinAt
      apply tendsto_nhds_unique hlim
      apply tendsto_const_nhds.congr'
      filter_upwards [show ∀ᶠ x in 𝓝[>] R, R < x from self_mem_nhdsWithin] with x hx
      exact ((hconst' hx).trans hc).symm
    · exact (hconst' hr).trans hc
  have hcoef : K = (Δ - 2 * Γ / R) * R := by
    have h := hrel R le_rfl
    rw [hBoundary] at h
    have h' : K / R = Δ - 2 * Γ / R := by linarith
    exact (div_eq_iff hR.ne').mp h'
  intro r hr
  have hi := hrel r hr
  rw [hcoef] at hi
  linarith only [hi, show (Δ - 2 * Γ / R) * R / r =
      -((2 * Γ / R - Δ) * R / r) by ring]

/-- Boundary gradient of the radial Dirichlet profile used in the Stefan law. -/
theorem mullinsSekerka_radial_boundary_derivative (R Γ Δ : ℝ) (hR : 0 < R) :
    HasDerivAt (fun r => Δ + (2 * Γ / R - Δ) * R / r)
      ((Δ - 2 * Γ / R) / R) R := by
  have h := (((hasDerivAt_id R).inv hR.ne').const_mul ((2 * Γ / R - Δ) * R)).const_add Δ
  convert h using 1
  · funext x
    simp [div_eq_mul_inv]
  · simp only [id_eq]

    field_simp [hR.ne']
    ring

end Coelestis.Microstructure
