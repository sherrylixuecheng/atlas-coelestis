import Mathlib

/-!
# Boundary impurity eigenstate of a half-line tight-binding chain (CD-46)

The lattice is `ℕ`, the hopping amplitude is one, and only the boundary site
has potential (V). Decay ratio (r) is real with (0<|r|<1). Choosing
(V=r^{-1}) matches the boundary and interior recurrence, yielding the
square-summable eigenstate (r^n) of energy (r+r^{-1}).
This is a deterministic single-impurity calculation. The random Anderson
operator and almost-sure pure-point spectrum are outside its scope.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- Unit hopping on the half-line with potential only at the boundary site. -/
noncomputable def boundaryImpurityOp (V : ℝ) (ψ : ℕ → ℝ) : ℕ → ℝ
  | 0 => V * ψ 0 + ψ 1
  | n + 1 => ψ n + ψ (n + 2)

/-- A localized eigenstate for a boundary impurity of magnitude greater than the hopping. -/
theorem boundaryImpurity_geometric_eigenstate (r : ℝ) (hr : r ≠ 0) (hDecay : |r| < 1) :
    (fun n : ℕ => r ^ n) 0 = 1 ∧
      Summable (fun n : ℕ => (r ^ n) ^ 2) ∧
      ∀ n : ℕ, boundaryImpurityOp r⁻¹ (fun m => r ^ m) n = (r + r⁻¹) * r ^ n := by
  refine ⟨pow_zero r, ?_, ?_⟩
  · have hrSquare : |r ^ 2| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg _) hDecay (by decide)
    simpa only [← pow_mul, Nat.mul_comm] using
      (summable_geometric_of_abs_lt_one hrSquare)
  · intro n
    cases n with
    | zero => simp [boundaryImpurityOp, add_comm]
    | succ n =>
      change r ^ n + r ^ (n + 2) = (r + r⁻¹) * r ^ (n + 1)
      rw [pow_succ r (n + 1), pow_succ r n]
      field_simp [hr] <;> ring

end Coelestis.CondensedMatter
