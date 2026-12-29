import QFT.Wightman.Framework.Axioms
import Math.Lorentz.Polar.PrincipalSquareRoot

/-!
# QA-06 · Univalence selection rule for mixed field content

Setting: a Poincaré-covariant Wightman family whose field components may have different spin
parities. The central element acts by a diagonal matrix with entries `sign a`.

`wightman_eq_zero_of_univalence_ne_one`: a distribution whose components have total sign
`∏ sign (α i) ≠ 1` vanishes. The case where all signs coincide is the odd-point rule for
half-integer
spin. No locality or spectrum condition is used.

Proof idea: apply covariance to the pair `(-1, 0)`, which acts trivially on spacetime.

Catalogue id QA-06. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open QFT Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition

/-- **QA-06 · Univalence selection rule.** -/
theorem wightman_eq_zero_of_univalence_ne_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (hCov : PoincareCovariant R W)
    (sign : ι → ℂ) (hParity : R.σ ((-1 : SL2C), (-1 : SL2C)) = Matrix.diagonal sign)
    (n : ℕ) (α : Fin n → ι) (hSign : ∏ i, sign (α i) ≠ 1) : W n α = 0 := by
  sorry

end Coelestis.AdvancedQuantum
