import Mathlib

/-!
# QF-158 · Scope-closed algebraic Ward identity (part of QF-33)

For real momenta `p` and transfer `q`, the inverse propagator `SInv` and
vertex `Γ` are supplied finite matrices.  The only Ward input is the exact
contracted identity `q • Γ q = SInv (p + q) - SInv p` for nonzero `q`.
Differentiability of `SInv` at `p` and continuity of `Γ` at zero identify the
forward vertex with the derivative of the inverse propagator.  The inverse
relations to a supplied propagator are recorded explicitly.  This child does
not derive the gauge-current identity, a QED path integral, renormalization,
or a continuum/all-orders Ward--Takahashi theorem.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

theorem ward_scope_closed_forward {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℝ) (S SInv : ℝ → Matrix n n ℂ) (Γ : ℝ → Matrix n n ℂ)
    (dSInv : Matrix n n ℂ)
    (hInv : ∀ k : ℝ, S k * SInv k = 1 ∧ SInv k * S k = 1)
    (hDeriv : HasDerivAt SInv dSInv p)
    (hΓ : ContinuousAt Γ 0)
    (hWard : ∀ q : ℝ, q ≠ 0 →
      (q : ℂ) • Γ q = SInv (p + q) - SInv p) :
    Γ 0 = dSInv := by
  sorry

end Coelestis.QuantumFieldTheory
