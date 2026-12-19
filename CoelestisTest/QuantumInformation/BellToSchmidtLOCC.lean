import Coelestis.QuantumInformation.BellToSchmidtLOCC

open Coelestis.QuantumInformation

open Matrix

example :
    let K₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let K₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    K₀ᴴ * K₀ + K₁ᴴ * K₁ = 1 := by
  simpa using (bell_to_schmidt_two_outcomes (q := 1) (by norm_num) (by norm_num)).1
