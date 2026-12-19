import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# MK-16 · Constitutional supercooling of a steady planar alloy front

The liquid solute profile on the liquid side is the exponential steady boundary
layer for an imposed positive growth velocity and diffusivity. The partition
coefficient lies in `(0,1)`, and the linear liquidus drops with solute fraction.
Comparing the imposed temperature gradient to the derivative of the local liquidus
at the interface yields the positive-slope onset condition. The result does not
address morphological stability or the equality case.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Liquidus relative to interface temperature, normalized to vanish at the front. -/
noncomputable def planarLiquidusRise (V D m C₀ k x : ℝ) : ℝ :=
  m * C₀ * (1 - k) / k * (1 - Real.exp (-(V / D) * x))

/-- The interfacial temperature deficit has a positive right slope exactly below
the constitutional-supercooling threshold. -/
theorem planar_supercooling_threshold (V D m C₀ k G : ℝ)
    (hV : 0 < V) (_hD : 0 < D) (_hk : 0 < k) :
    (0 < deriv (fun x => planarLiquidusRise V D m C₀ k x - G * x) 0) ↔
      G / V < m * C₀ * (1 - k) / (k * D) := by
  have hexp := (Real.hasDerivAt_exp (-(V / D) * (0 : ℝ))).comp 0
    ((hasDerivAt_id (0 : ℝ)).const_mul (-(V / D)))
  have hlinear := (hasDerivAt_id (0 : ℝ)).const_mul G
  have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hexp).const_mul
    (m * C₀ * (1 - k) / k)).sub hlinear
  have hd := h.deriv
  have hd' : deriv (fun x => planarLiquidusRise V D m C₀ k x - G * x) 0 =
      m * C₀ * (1 - k) / k * (V / D) - G := by
    simpa [planarLiquidusRise, Function.comp_def, Pi.sub_def] using hd
  rw [hd', div_lt_iff₀ hV, sub_pos]
  rw [← div_div]
  ring_nf

end Coelestis.Microstructure
