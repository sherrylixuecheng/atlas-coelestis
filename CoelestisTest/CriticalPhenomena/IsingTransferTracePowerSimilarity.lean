import Coelestis.CriticalPhenomena.IsingTransferTracePowerSimilarity
set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena
example {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (n : ℕ) :
    Matrix.trace ((1 * A * 1) ^ n) = Matrix.trace (A ^ n) := by
  apply ising_trace_power_similarity A 1 1 <;> simp
end Coelestis.CriticalPhenomena
