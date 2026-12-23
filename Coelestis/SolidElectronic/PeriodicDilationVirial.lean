import Mathlib

/-!
# BS-19 · Hydrostatic virial stress for a pulled-back periodic form

A common scaling of all cell periods by (1+t) sends every reciprocal
mode to its old value divided by (1+t). The quadratic kinetic form
therefore scales by (1/(1+t)^2). The interaction is assumed to be
homogeneous of degree minus one under simultaneous cell and position
dilation. Along a differentiable feasible state branch through a
reference minimizer, the state derivative drops out and the hydrostatic
stress trace is ((-2T-V)/Ω). The interaction scaling law is supplied
at form level, with no construction of the periodic Coulomb operator.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.SolidElectronic

noncomputable def periodicModeKinetic {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (u : ι → ℂ) : ℝ :=
  ∑ j, p j ^ 2 * ‖u j‖ ^ 2 / 2

/-- Scaling the reciprocal modes gives the exact kinetic pullback factor. -/
theorem periodic_mode_dilation {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (u : ι → ℂ) (a : ℝ) :
    periodicModeKinetic (fun j => p j / a) u = periodicModeKinetic p u / a ^ 2 := by
  unfold periodicModeKinetic
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [div_pow]
  ring

/-- Derivative per reference volume along common fractional dilation.
The reference minimization is on the fixed, normalized trial set. -/
theorem periodic_dilation_virial {D : Type*} (T V : D → ℝ) (S : Set D)
    (ψ : ℝ → D) (dT dV Ω : ℝ)
    (hT : HasDerivAt (fun t => T (ψ t)) dT 0)
    (hV : HasDerivAt (fun t => V (ψ t)) dV 0)
    (hfeas : ∀ᶠ t in 𝓝 (0 : ℝ), ψ t ∈ S)
    (hmin : ∀ u ∈ S, T (ψ 0) + V (ψ 0) ≤ T u + V u) :
    HasDerivAt
      (fun t : ℝ => (T (ψ t) / (1 + t) ^ 2 + V (ψ t) / (1 + t)) / Ω)
      ((-2 * T (ψ 0) - V (ψ 0)) / Ω) 0 := by
  have hLocal : IsLocalMin (fun t => T (ψ t) + V (ψ t)) 0 :=
    hfeas.mono fun t ht => hmin (ψ t) ht
  have hState : dT + dV = 0 := hLocal.hasDerivAt_eq_zero (hT.add hV)
  have hscale : HasDerivAt (fun t : ℝ => 1 + t) 1 0 :=
    (hasDerivAt_id' (x := (0 : ℝ))).const_add 1
  have hK : HasDerivAt (fun t => T (ψ t) / (1 + t) ^ 2) (dT - T (ψ 0) * 2) 0 := by
    simpa using hT.fun_div (hscale.fun_pow 2) (by norm_num)
  have hP : HasDerivAt (fun t => V (ψ t) / (1 + t)) (dV - V (ψ 0)) 0 := by
    simpa using hV.fun_div hscale (by norm_num)
  have hDeriv : (dT - T (ψ 0) * 2) + (dV - V (ψ 0)) =
      -2 * T (ψ 0) - V (ψ 0) := by
    linarith only [hState]
  simpa only [hDeriv] using (hK.fun_add hP).div_const Ω

end Coelestis.SolidElectronic
