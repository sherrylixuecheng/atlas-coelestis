import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Massless Callan–Symanzik equation at fixed bare data (QF-13)

With external kinematics fixed, write a renormalized scalar correlator as
`G(t, g)` for logarithmic scale `t` and one real coupling `g`. Along the
scale-dependent trajectory `g(t)`, assume the bare correlator is invariant
and is given by `exp(n * z(t)) G(t, g(t))`, where `z` is the logarithm of
the positive per-field normalization. The derivative of `z` is the anomalous
dimension in this convention and the derivative of `g` is the beta function
evaluated along the trajectory. The product and chain rules give the
homogeneous massless equation at the reference point.

The scale invariance of the bare correlator and the multiplicative field
normalization are assumptions. Deriving them from quantum field theory,
including mass or operator-mixing terms, and computing the beta function
from diagrams are outside this result.
-/

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- Near a scale at which the bare correlator is constant, logarithmic scale,
coupling and field normalization derivatives obey the massless Callan–Symanzik equation. -/
theorem massless_callan_symanzik_of_fixed_bare
    (n : ℕ) (t β γ bare : ℝ) (g z : ℝ → ℝ) (G : ℝ × ℝ → ℝ)
    (DG : (ℝ × ℝ) →L[ℝ] ℝ)
    (hCoupling : HasDerivAt g β t) (hField : HasDerivAt z γ t)
    (hCorrelator : HasFDerivAt G DG (t, g t))
    (hFixedBare : (fun s => Real.exp ((n : ℝ) * z s) * G (s, g s)) =ᶠ[𝓝 t]
      fun _ => bare) :
    DG (1, 0) + β * DG (0, 1) + (n : ℝ) * γ * G (t, g t) = 0 := by
  have hPath : HasDerivAt (fun s => (s, g s)) (1, β) t :=
    (hasDerivAt_id t).prodMk hCoupling
  have hWeighted := ((hField.const_mul (n : ℝ)).exp).mul
    (hCorrelator.comp_hasDerivAt t hPath)
  have hZero := (hWeighted.congr_of_eventuallyEq hFixedBare.symm).unique
    (hasDerivAt_const t bare)
  have hTransport : DG (1, β) = DG (1, 0) + β * DG (0, 1) := by
    have hSplit : ((1, β) : ℝ × ℝ) = (1, 0) + β • (0, 1) := by simp
    rw [hSplit, map_add, map_smul]
    rfl
  change Real.exp ((n : ℝ) * z t) * ((n : ℝ) * γ) * G (t, g t) +
    Real.exp ((n : ℝ) * z t) * DG (1, β) = 0 at hZero
  rw [hTransport] at hZero
  have hFactored : Real.exp ((n : ℝ) * z t) *
      (DG (1, 0) + β * DG (0, 1) + (n : ℝ) * γ * G (t, g t)) = 0 := by
    linear_combination hZero
  exact (mul_eq_zero.mp hFactored).resolve_left (Real.exp_ne_zero _)

end Coelestis.QuantumFieldTheory
