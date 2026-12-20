import Coelestis.QuantumFieldTheory.WardScopeClosed

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example :
    ward_scope_closed_forward (n := Fin 1) 2
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (0 : Matrix (Fin 1) (Fin 1) ℂ) (by intro k; simp)
      (by simpa using (hasDerivAt_const (x := (2 : ℝ))
        (c := (1 : Matrix (Fin 1) (Fin 1) ℂ))))
      (by fun_prop)
      (by intro q hq; simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, smul_eq_mul]) = by
  norm_num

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
