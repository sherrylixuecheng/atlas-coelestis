import CoelestisStatements.CriticalPhenomena.IsingTransferTraceSimilarity

/-! CP-05 · Similar transfer matrices have equal power traces. -/
set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena

/-- A finite transfer similarity preserves every power trace. -/
theorem ising_trace_power_similarity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι ℝ) (hleft : C * B = 1) (hright : B * C = 1) (n : ℕ) :
    Matrix.trace ((B * A * C) ^ n) = Matrix.trace (A ^ n) := by
  sorry

end Coelestis.CriticalPhenomena
