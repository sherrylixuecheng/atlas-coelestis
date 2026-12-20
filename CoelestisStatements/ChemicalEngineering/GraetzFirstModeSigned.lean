import Mathlib
import CoelestisStatements.ChemicalEngineering.GraetzFirstModeUnique

/-!
# CE-10 · Simplicity of the first Graetz mode without a sign assumption

On the unit-radius Hagen–Poiseuille tube, suppose a positive regular radial
mode exists at separation constant `q`. Any continuous profile `S` and flux
`K` with the same constant, zero wall profile, zero axis flux, and the
radial Graetz differential equations on `(0,1)` are a common real multiple
of the reference profile and flux on `[0,1]`. The multiplier is fixed by
the profile ratio at half radius. The equal-parameter Lagrange identity
makes the Wronskian constant, and its value at the wall is zero. The
profile ratio then has derivative zero throughout the open interval.

This gives simplicity at an eigenvalue with a positive mode. Existence
and simplicity of higher modes, completeness, reconstruction from inlet
data, and the tube Nusselt limit are separate problems.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set

namespace Coelestis.ChemicalEngineering

/-- At the positive first-mode eigenvalue, the regular radial eigenspace is one-dimensional. -/
theorem graetz_first_mode_signed (q : ℝ) (R J S K : ℝ → ℝ)
    (hReference : IsGraetzPositiveMode q R J)
    (hS : Continuous S) (hK : Continuous K) (_hAxis : K 0 = 0) (hWall : S 1 = 0)
    (hEq : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt S (K r / r) r ∧
      HasDerivAt K (-q * (r * (1 - r ^ 2)) * S r) r) :
    ∀ r ∈ Icc (0 : ℝ) 1,
      S r = (S (1 / 2) / R (1 / 2)) * R r ∧
      K r = (S (1 / 2) / R (1 / 2)) * J r := by
  sorry

end Coelestis.ChemicalEngineering
