import Coelestis.Microstructure.GrooveEnergyUniqueness

open Coelestis.Microstructure Set MeasureTheory Filter
open scoped Topology

-- The flat profile realizes the homogeneous boundary and decay assumptions.
example : (∫ _x : ℝ in Ioi 0, (0 : ℝ) * 0) = ∫ _x : ℝ in Ioi 0, (0 : ℝ)^2 := by
  apply groove_biharmonic_energy (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  · intro x _
    exact ⟨hasDerivAt_const x 0, hasDerivAt_const x 0, hasDerivAt_const x 0, hasDerivAt_const x 0⟩
  · rfl
  · rfl
  · simp [Pi.mul_def]
  · simp [Pi.mul_def]
  · simp [Pi.mul_def]
  · simp [Pi.mul_def]
  · simp [Pi.mul_def]
