import BoltzmannGaussian.Vandermonde
import Mathlib.Tactic.Module

/-!
# Transport neighborhood geometry

Only geometric control of nearby characteristics is formalized here.
-/

namespace BoltzmannGaussian

/-- Stability of a transported product neighborhood under a short characteristic. -/
theorem transportedNeighborhoodBound {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x xc v vm : E) (t : ℝ) :
    ‖(x - t • v) - (xc - t • vm)‖ ≤ ‖x - xc‖ + |t| * ‖v - vm‖ := by
  calc
    ‖(x - t • v) - (xc - t • vm)‖ = ‖(x - xc) + (-t) • (v - vm)‖ := by
      congr 1
      module
    _ ≤ ‖x - xc‖ + ‖(-t) • (v - vm)‖ := norm_add_le _ _
    _ = ‖x - xc‖ + |t| * ‖v - vm‖ := by simp [norm_smul]

end BoltzmannGaussian
