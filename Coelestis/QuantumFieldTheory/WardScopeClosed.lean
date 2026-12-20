import CoelestisStatements.QuantumFieldTheory.WardScopeClosed
import Coelestis.QuantumFieldTheory.WardForwardVertex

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
  have hShift : HasDerivAt (fun q : ℝ => SInv (p + q)) dSInv 0 := by
    have hArg : HasDerivAt (fun q : ℝ => p + q) 1 0 := by
      simpa using (hasDerivAt_const (x := (0 : ℝ)) (c := p)).add (hasDerivAt_id' 0)
    convert hDeriv.comp 0 hArg using 1 <;> simp
  apply ward_forward_vertex (fun q : ℝ => SInv (p + q)) Γ dSInv hShift hΓ
  intro q hq
  simpa using hWard q hq

end Coelestis.QuantumFieldTheory
