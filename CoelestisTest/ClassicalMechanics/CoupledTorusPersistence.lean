import Coelestis.ClassicalMechanics.CoupledTorusPersistence

open Coelestis.ClassicalMechanics


/-- A two-mode coupled frequency map can preserve both frequencies
along a joint action continuation. -/
example (ε x y : ℝ) :
    ((x - ε) + (y + ε), 2 * (x - ε) + (y + ε) + ε) = (x + y, 2 * x + y) := by
  ext <;> ring
