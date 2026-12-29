import Coelestis.Microstructure.MullinsSekerkaLinearizedMode

/-! MK-12 · Quadrupole witness for the linearized per-mode free-boundary problem. -/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Microstructure

private theorem p2_deriv : deriv (fun w : ℝ => (3 * w ^ 2 - 1) / 2) = fun v => 3 * v := by
  funext v
  have h := (((hasDerivAt_pow 2 v).const_mul 3).sub_const 1).div_const 2
  rw [h.deriv]
  norm_num
  ring

/-- Known answer: the Legendre profile P₂(u) = (3u² − 1)/2 at u = 0 has angular Laplacian
3 = −2·3·P₂(0). -/
private theorem p2_angular :
    mullinsSekerkaAngularLaplace (fun u _ => (3 * u ^ 2 - 1) / 2) 0 0 = 3 := by
  have h : HasDerivAt (fun v : ℝ => (1 - v ^ 2) * (3 * v)) 3 0 := by
    have h' := ((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1).mul ((hasDerivAt_id' (0 : ℝ)).const_mul 3)
    convert h' using 1
    norm_num
  simp only [mullinsSekerkaAngularLaplace, p2_deriv, deriv_const']
  rw [h.deriv]
  norm_num

/-- Non-vacuity and a derived known answer: at Δ = 6, Γ = R = M = 1 the quadrupole
displacement δ(t) = e^{−8t} with zero exterior disturbance satisfies every hypothesis
(Gibbs–Thomson exactly balances the base-gradient displacement), with Y = P₂ nonzero at the
angular point; the derived flux relation at t = 0 then forces the growth rate −8. -/
example : mullinsSekerkaModeGrowth 1 6 1 1 1 = -8 := by
  have hw := mullinsSekerka_linearized_mode_law 1 6 1 1 1 one_pos
    (fun u _ => (3 * u ^ 2 - 1) / 2) 0 0
    (by rw [p2_angular]; norm_num) (by norm_num) (fun s => Real.exp (-8 * s)) (fun _ _ => 0)
    (fun _ _ _ => differentiableAt_const _) (by intro t r _; simp)
    (by intro t r _; simp [mullinsSekerkaAngularLaplace])
    (fun _ => tendsto_const_nhds) (fun _ => continuousWithinAt_const)
    (by
      intro t
      rw [(mullinsSekerka_radialField_base_derivs 6 1 1 one_pos).1,
        mullinsSekerka_angularLaplace_const_mul, p2_angular]
      norm_num [mullinsSekerkaBaseGradient]
      ring)
    (by fun_prop)
    (by
      intro t
      have hd := ((hasDerivAt_id' t).const_mul (-8)).exp
      have h0 : derivWithin (fun _ : ℝ => (0 : ℝ)) (Ici 1) 1 = 0 :=
        congrFun (derivWithin_const _ _) _
      rw [hd.deriv, (mullinsSekerka_radialField_base_derivs 6 1 1 one_pos).2, h0]
      norm_num [mullinsSekerkaBaseGradient]
      ring)
  have h := hw.2.2.2.1 0
  have hd := ((hasDerivAt_id' (0 : ℝ)).const_mul (-8)).exp
  rw [hd.deriv] at h
  norm_num at h
  linarith

/-- Known answer from the definition, matching the derived value. -/
example : mullinsSekerkaModeGrowth 1 6 1 1 1 = -8 := by
  norm_num [mullinsSekerkaModeGrowth, mullinsSekerkaBaseGradient]

end Coelestis.Microstructure
