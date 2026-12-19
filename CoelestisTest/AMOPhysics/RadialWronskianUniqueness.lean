import Coelestis.AMOPhysics.RadialWronskianUniqueness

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
