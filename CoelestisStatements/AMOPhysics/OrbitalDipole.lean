import Mathlib.Basic.Complex.Basic
import PhyslibAlpha.QuantumMechanics.AngularMomentum.SelectionRules

/-!
# One-electron orbital electric-dipole selection rule (AM-35)

In a central-field orbital model, the angular subspaces are represented by the finite
complex standard `sl₂` modules of highest weights `2 * l` and `2 * l'`. The three
dipole components transform as the rank-one module (highest weight two). Inversion
acts on each orbital subspace by `(-1)^l`, and the electric dipole is odd. The block
parity relation expresses these inversion assumptions directly on the tensor operator.

The triangle rule bounds the difference of orbital angular momenta by one, and odd
parity excludes equality. The weight rule gives the magnetic change for each component.
Coefficients are taken in the standard weight bases, where nonvanishing is unaffected by
rescaling basis vectors. The theorem gives necessary conditions on those coefficients.
The radial integrals, the realization of the dipole by position on wavefunctions and
the effects of spin are outside this finite-dimensional statement.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open PhyslibAlpha.Sl2 PhyslibAlpha.Sl2.StandardSl2Module

/-- For a nonzero orbital E1 coefficient, `Δl = ±1` and `Δm = q` with `q = -1, 0, 1`.
The lowering indices `i`, `f` and `c` give magnetic labels `l - i`, `l' - f` and `1 - c`. -/
theorem orbitalDipole_selection_rule {l l' : ℕ}
    {T : StandardSl2Module ℂ 2 →ₗ[ℂ] StandardSl2Module ℂ (2 * l) →ₗ[ℂ]
      StandardSl2Module ℂ (2 * l')}
    (hRankOne : IsTensorOperator T)
    (hOdd : ((-1 : ℂ) ^ l') • T = (-1 : ℂ) • (((-1 : ℂ) ^ l) • T))
    (c : Fin 3) (i : Fin (2 * l + 1)) (f : Fin (2 * l' + 1))
    (hCoeff : T (vNat 2 c.val) (vNat (2 * l) i.val) f ≠ 0) :
    (l' = l + 1 ∨ l = l' + 1) ∧
    ((l' : ℤ) - f.val) - ((l : ℤ) - i.val) = 1 - (c.val : ℤ) ∧
    (1 - (c.val : ℤ) = -1 ∨ 1 - (c.val : ℤ) = 0 ∨ 1 - (c.val : ℤ) = 1) := by
  sorry

end Coelestis.AMOPhysics
