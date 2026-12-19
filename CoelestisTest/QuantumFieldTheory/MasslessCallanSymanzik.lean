import Coelestis.QuantumFieldTheory.MasslessCallanSymanzik
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

private noncomputable def exponent : (ℝ × ℝ) →L[ℝ] ℝ :=
  -(ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)

private noncomputable def correlator (p : ℝ × ℝ) : ℝ :=
  Real.exp (exponent p)

/-- Along g(t) = t and z(t) = 2t, both partial derivatives are −1 at
the reference scale, and the field normalization contributes +2. -/
example :
    exponent (1, 0) = -1 ∧ exponent (0, 1) = -1 ∧
      exponent (1, 0) + 1 * exponent (0, 1) + (1 : ℝ) * 2 * correlator (0, 0) = 0 := by
  have hCoupling : HasDerivAt id (1 : ℝ) 0 := hasDerivAt_id 0
  have hField : HasDerivAt (fun s : ℝ => 2 * s) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  have hCorrelator : HasFDerivAt correlator exponent ((0, 0) : ℝ × ℝ) := by
    have hAtOrigin : exponent (0, 0) = 0 := by simp [exponent]
    have hExp := (exponent.hasFDerivAt (x := ((0, 0) : ℝ × ℝ))).exp
    rw [hAtOrigin, Real.exp_zero, one_smul] at hExp
    exact hExp
  have hFixedBare : (fun s : ℝ => Real.exp (1 * (2 * s)) * correlator (s, id s)) =ᶠ[𝓝 0]
      fun _ => 1 := Eventually.of_forall fun s => by
    change Real.exp (1 * (2 * s)) * Real.exp (exponent (s, id s)) = 1
    rw [← Real.exp_add]
    have hZero : (1 : ℝ) * (2 * s) + exponent (s, id s) = 0 := by
      simp [exponent]
      ring
    rw [hZero, Real.exp_zero]
  refine ⟨by simp [exponent], by simp [exponent], ?_⟩
  simpa only [Nat.cast_one, id] using
    massless_callan_symanzik_of_fixed_bare 1 0 1 2 1 id (fun s => 2 * s)
      correlator exponent hCoupling hField hCorrelator hFixedBare

end Coelestis.QuantumFieldTheory
