import Coelestis.GeneralRelativity.KerrSmarr
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# GR-59 · First law of Kerr black-hole mechanics for the closed-form horizon quantities

Theory: for a vacuum Kerr black hole (units `G = c = ħ = k_B = 1`) the mass, entropy and angular
momentum obey the first law `dM = T_H dS + Ω_H dJ`.

Setting and assumptions: the horizon quantities are the closed forms of `KerrSmarr`
(`r₊ = M + √(M² − a²)`, `S = π(r₊² + a²)`, `T_H = κ/(2π)`, `Ω_H = a/(r₊² + a²)`, `J = aM`).
A variation is a differentiable path `s ↦ (M(s), a(s))` with derivatives `M'`, `a'` at `t`.
Physical assumptions, explicit hypotheses: positive mass `0 < M(t)` (`hMass`) and a strictly
sub-extremal hole `a(t)² < M(t)²` (`hStrict`).
Version: the first law as an identity of derivatives along any such path, i.e. of the
differential one-forms in `(M, a)`. The strict inequality is needed: at extremality
`√(M² − a²)` is not differentiable, so `S` has no derivative along a path with `M' ≠ a'`
(for example `M(s) = 1 + s`, `a(s) = 1`), while `T_H = 0` there.
Proof sketch: differentiate `S` with the chain rule for `√`; with `q = √(M² − a²)` and
`R = r₊ = M + q`, `r₊² + a² = 2MR` gives `T_H = q/(4πMR)` and `Ω_H = a/(2MR)`, and
`T_H S' + Ω_H J' − M' = −M'(R² + a² − 2MR)/(2MR) = 0`.
Not covered: that the closed forms are the Killing-horizon quantities of the Kerr metric, the
Komar-integral or Iyer–Wald derivation, Kerr–Newman, the extremal limit.
Catalogue id: GR-59 (proposed GR-59.5). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- First law of Kerr black-hole mechanics `dM = T_H dS + Ω_H dJ` along any differentiable
variation of `(M, a)` through a strictly sub-extremal Kerr black hole. -/
theorem kerr_first_law {m α : ℝ → ℝ} {t m' α' : ℝ} (hMass : 0 < m t)
    (hStrict : α t ^ 2 < m t ^ 2) (hm : HasDerivAt m m' t) (hα : HasDerivAt α α' t) :
    DifferentiableAt ℝ (fun s => kerrEntropy (m s) (α s)) t ∧
      DifferentiableAt ℝ (fun s => kerrAngularMomentum (m s) (α s)) t ∧
      m' = kerrTemperature (m t) (α t) * deriv (fun s => kerrEntropy (m s) (α s)) t
        + kerrAngularVelocity (m t) (α t)
          * deriv (fun s => kerrAngularMomentum (m s) (α s)) t := by
  have hDpos : 0 < m t ^ 2 - α t ^ 2 := by linarith
  have hD : HasDerivAt (fun s => m s ^ 2 - α s ^ 2) (2 * m t * m' - 2 * α t * α') t := by
    convert (hm.pow 2).sub (hα.pow 2) using 1
    norm_num
  have hQ := hD.sqrt hDpos.ne'
  have hS : HasDerivAt (fun s => kerrEntropy (m s) (α s))
      (4 * Real.pi * (2 * (m t + Real.sqrt (m t ^ 2 - α t ^ 2))
        * (m' + (2 * m t * m' - 2 * α t * α') / (2 * Real.sqrt (m t ^ 2 - α t ^ 2)))
        + 2 * α t * α') / 4) t := by
    show HasDerivAt
      (fun s => 4 * Real.pi * ((m s + Real.sqrt (m s ^ 2 - α s ^ 2)) ^ 2 + α s ^ 2) / 4) _ t
    convert ((((hm.add hQ).pow 2).add (hα.pow 2)).const_mul
      (4 * Real.pi)).div_const 4 using 1
    norm_num
  have hJ : HasDerivAt (fun s => kerrAngularMomentum (m s) (α s)) (α' * m t + α t * m') t := by
    show HasDerivAt (fun s => α s * m s) _ t
    exact hα.mul hm
  refine ⟨hS.differentiableAt, hJ.differentiableAt, ?_⟩
  rw [hS.deriv, hJ.deriv]
  have hq : 0 < Real.sqrt (m t ^ 2 - α t ^ 2) := Real.sqrt_pos.mpr hDpos
  have hq2 : Real.sqrt (m t ^ 2 - α t ^ 2) ^ 2 = m t ^ 2 - α t ^ 2 := Real.sq_sqrt hDpos.le
  set q := Real.sqrt (m t ^ 2 - α t ^ 2) with hqdef
  have hR : (m t + q) ^ 2 + α t ^ 2 = 2 * m t * (m t + q) := by linear_combination hq2
  have hRpos : 0 < m t + q := by linarith
  have hT : kerrTemperature (m t) (α t) = q / (4 * Real.pi * m t * (m t + q)) := by
    simp only [kerrTemperature, kerrSurfaceGravity, kerrRPlus, kerrRMinus]
    rw [← hqdef, hR]
    field_simp
    ring
  have hΩ : kerrAngularVelocity (m t) (α t) = α t / (2 * m t * (m t + q)) := by
    simp only [kerrAngularVelocity, kerrRPlus]
    rw [← hqdef, hR]
  have e1 : kerrTemperature (m t) (α t)
        * (4 * Real.pi * (2 * (m t + q) * (m' + (2 * m t * m' - 2 * α t * α') / (2 * q))
          + 2 * α t * α') / 4)
      = (q * (m t + q) * m' + (m t + q) * (m t * m' - α t * α') + q * α t * α')
          / (2 * m t * (m t + q)) := by
    rw [hT]
    field_simp
    ring
  have e2 : kerrAngularVelocity (m t) (α t) * (α' * m t + α t * m')
      = α t * (α' * m t + α t * m') / (2 * m t * (m t + q)) := by
    rw [hΩ, div_mul_eq_mul_div]
  rw [e1, e2, ← add_div, eq_div_iff (by positivity)]
  linear_combination (-m') * hR

end Coelestis.GeneralRelativity
