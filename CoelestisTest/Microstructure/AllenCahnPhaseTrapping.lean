import Coelestis.Microstructure.AllenCahnPhaseTrapping

open Coelestis.Microstructure Filter
open scoped Topology

-- An unshifted exact planar profile realizes both inequalities.
example : Tendsto (fun s : ℝ => Real.tanh (s / Real.sqrt 2)) atTop (𝓝 1) := by
  have h := allenCahn_phase_limit_of_trapping 1 one_ne_zero
    (fun s => Real.tanh (s / Real.sqrt 2)) (fun _ => 0) (fun _ => 0)
    tendsto_const_nhds tendsto_const_nhds (Eventually.of_forall fun s => by simp)
  simpa using h
