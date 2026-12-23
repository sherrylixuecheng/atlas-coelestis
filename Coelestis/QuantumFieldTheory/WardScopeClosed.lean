import Coelestis.QuantumFieldTheory.WardForwardVertex
import Mathlib.Analysis.Matrix.Normed

/-!
# QF-158 · Scope-closed algebraic Ward identity for supplied inverse matrices

For a real momentum `p`, the inverse propagator `SInv` and vertex `Γ` are
supplied functions of a real variable with values in finite square complex
matrices. The hypotheses are: `S k` and `SInv k` are
two-sided inverses for every `k` (`hInv`), `SInv` has derivative `dSInv` at
`p`, `Γ` is continuous at `0`, and the contracted identity
`(q : ℂ) • Γ q = SInv (p + q) - SInv p` holds for every `q ≠ 0`. The
conclusion is the forward identity `Γ 0 = dSInv`.

Proof sketch: shift the derivative of `SInv` at `p` to the derivative of
`q ↦ SInv (p + q)` at `0`, then apply `ward_forward_vertex` (QF-33
component). The inverse relation `hInv` is recorded as a hypothesis but is not
used by the proof.

This does not derive the Ward identity from gauge symmetry or a QED path
integral, and excludes continuum regulators, renormalization and all-orders
Ward–Takahashi identities. Catalogue: QF-158 (proposition QF-158.1),
scope-closed algebraic child of QF-33.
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
  letI : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
  have hShift : HasDerivAt (fun q : ℝ => SInv (p + q)) dSInv 0 := by
    have hDeriv' : HasDerivAt SInv dSInv (p + 0) := by simpa using hDeriv
    exact hDeriv'.comp_const_add p 0
  apply ward_forward_vertex (fun q : ℝ => SInv (p + q)) Γ dSInv hShift hΓ
  intro q hq
  simpa using hWard q hq

end Coelestis.QuantumFieldTheory
