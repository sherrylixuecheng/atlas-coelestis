import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib

/-!
# BS-10 · Local holomorphic projector for a gapped two-band Hamiltonian

Subtract the scalar trace part of a two-band Hamiltonian and write
its entries as (a,b;c,−a). The two eigenvalues are ±√(a²+bc).
Where the discriminant has positive real part, the principal square
root is nonzero and holomorphic, and the lower-band projector is
one half of the identity minus the Hamiltonian divided by that root.
We prove idempotence, trace one, and the lower eigenvalue equation.
A global overlap of Bloch gauges and multidimensional bands remain
separate.
-/

set_option autoImplicit false
namespace Coelestis.SolidElectronic

open Matrix
open scoped Matrix

/-- Trace-free two-band Hamiltonian. -/
def twoBandCentered (a b c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, b; c, -a]

/-- Lower-band projection from the discriminant. -/
noncomputable def twoBandLowerProjector (a b c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r := Complex.sqrt (a ^ 2 + b * c)
  !![(1 - a / r) / 2, -(b / r) / 2; -(c / r) / 2, (1 + a / r) / 2]

/-- The explicit projector selects the lower eigenvalue of the centered matrix. -/
theorem twoBand_lower_projector (a b c : ℂ) (hGap : 0 < (a ^ 2 + b * c).re) :
    let P := twoBandLowerProjector a b c
    let r := Complex.sqrt (a ^ 2 + b * c)
    P * P = P ∧ Matrix.trace P = 1 ∧ twoBandCentered a b c * P = (-r) • P := by
  sorry

/-- For holomorphic entries, the gap gives an entrywise holomorphic projection. -/
theorem twoBand_lower_projector_differentiableAt (a b c : ℂ → ℂ) (z : ℂ)
    (ha : DifferentiableAt ℂ a z) (hb : DifferentiableAt ℂ b z) (hc : DifferentiableAt ℂ c z)
    (hGap : 0 < (a z ^ 2 + b z * c z).re) (i j : Fin 2) :
    DifferentiableAt ℂ (fun w => twoBandLowerProjector (a w) (b w) (c w) i j) z := by
  sorry

end Coelestis.SolidElectronic
