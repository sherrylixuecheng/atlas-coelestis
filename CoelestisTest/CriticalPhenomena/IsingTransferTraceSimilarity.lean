import Coelestis.CriticalPhenomena.IsingTransferTraceSimilarity
set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena
example {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix.trace (1 * A * 1) = Matrix.trace A := by
  apply ising_trace_similarity A 1 1 <;> simp
end Coelestis.CriticalPhenomena
