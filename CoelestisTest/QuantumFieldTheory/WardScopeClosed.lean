import Coelestis.QuantumFieldTheory.WardScopeClosed

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

-- The Frobenius normed structure used by `ward_scope_closed_forward`.
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

/-- Non-vacuity: constant inverse pair, zero vertex, `p = 0`. -/
example : (fun _ : ℝ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) 0 = 0 :=
  ward_scope_closed_forward (n := Fin 1) 0 (fun _ => 1) (fun _ => 1) (fun _ => 0) 0
    (fun _ => ⟨mul_one 1, mul_one 1⟩) (hasDerivAt_const (0 : ℝ) (1 : Matrix (Fin 1) (Fin 1) ℂ))
    continuousAt_const (fun q _ => by simp)

example {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℝ) (S SInv : ℝ → Matrix n n ℂ) (Γ : ℝ → Matrix n n ℂ)
    (dSInv : Matrix n n ℂ)
    (hInv : ∀ k : ℝ, S k * SInv k = 1 ∧ SInv k * S k = 1)
    (hDeriv : HasDerivAt SInv dSInv p) (hΓ : ContinuousAt Γ 0)
    (hWard : ∀ q : ℝ, q ≠ 0 →
      (q : ℂ) • Γ q = SInv (p + q) - SInv p) :
    Γ 0 = dSInv := by
  exact ward_scope_closed_forward p S SInv Γ dSInv hInv hDeriv hΓ hWard

end Coelestis.QuantumFieldTheory
