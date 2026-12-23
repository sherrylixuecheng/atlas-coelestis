import Coelestis.AMOPhysics.RadialWronskianUniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open Coelestis.AMOPhysics

open Filter Topology

example : ∃ c : ℝ, ∀ r : ℝ, 0 < r → 2 * r = c * r := by
  apply radial_wronskian_proportional (df := fun _ => 2) (dg := fun _ => 1) (q := fun _ => 0)
  · intro r _; simpa using (hasDerivAt_id r).const_mul 2
  · intro r _; exact hasDerivAt_id r
  · intro r _; simpa using hasDerivAt_const r (2 : ℝ)
  · intro r _; simpa using hasDerivAt_const r (1 : ℝ)
  · intro r hr; exact hr.ne'
  · simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ)))


-- Non-free radial equation q ≡ 1 with regular solutions 3 sinh r and sinh r:
-- the theorem gives proportionality, and the constant is forced to be 3.
example : ∃ c : ℝ, c = 3 ∧ ∀ r : ℝ, 0 < r → 3 * Real.sinh r = c * Real.sinh r := by
  have hProp : ∃ c : ℝ, ∀ r : ℝ, 0 < r → 3 * Real.sinh r = c * Real.sinh r := by
    apply radial_wronskian_proportional (df := fun r => 3 * Real.cosh r)
      (dg := Real.cosh) (q := fun _ => 1)
    · intro r _; exact (Real.hasDerivAt_sinh r).const_mul 3
    · intro r _; exact Real.hasDerivAt_sinh r
    · intro r _; simpa using (Real.hasDerivAt_cosh r).const_mul 3
    · intro r _; simpa using Real.hasDerivAt_cosh r
    · intro r hr; exact (Real.sinh_pos_iff.mpr hr).ne'
    · have : (fun r => 3 * Real.sinh r * Real.cosh r - 3 * Real.cosh r * Real.sinh r) =
          fun _ => (0 : ℝ) := by funext r; ring
      rw [this]; exact tendsto_const_nhds
  obtain ⟨c, hc⟩ := hProp
  have hs : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
  exact ⟨c, (mul_right_cancel₀ hs (hc 1 one_pos)).symm, hc⟩
