import Coelestis.CriticalPhenomena.IsingTransferTraceSimilarity

/-! CP-05 · Similar transfer matrices have equal power traces. -/
set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena

theorem ising_trace_power_similarity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι ℝ) (hleft : C * B = 1) (hright : B * C = 1) (n : ℕ) :
    Matrix.trace ((B * A * C) ^ n) = Matrix.trace (A ^ n) := by
  have hpow : ∀ m : ℕ, (B * A * C) ^ m = B * A ^ m * C := by
    intro m
    induction m with
    | zero => simp [hright]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc C B, hleft, Matrix.one_mul]
  rw [hpow]
  exact ising_trace_similarity (A ^ n) B C hleft hright

end Coelestis.CriticalPhenomena
