import Coelestis.QuantumFieldTheory.AtomicOSReconstruction

namespace Coelestis.QuantumFieldTheory

open scoped NNReal ComplexOrder

/-- One positive weight and energy at two sample times give a positive Gram matrix. -/
example : (finiteOSKernel (fun _ : Unit => 3) (fun _ => 2)
    (![(0 : ℝ≥0), 1] : Fin 2 → ℝ≥0)).PosSemidef :=
  (finite_os_kernel_gram _ _ (by intro; norm_num) _).2

example : finiteOSKernel (fun _ : Unit => 3) (fun _ => 2)
    (![(0 : ℝ≥0), 1] : Fin 2 → ℝ≥0) 0 1 = (2 : ℂ) * (Real.exp (-3) : ℝ) := by
  simp [finiteOSKernel]

example : finiteOSTransfer (fun _ : Unit => 3) 1 () () = (Real.exp (-3) : ℝ) := by
  simp [finiteOSTransfer]

end Coelestis.QuantumFieldTheory
