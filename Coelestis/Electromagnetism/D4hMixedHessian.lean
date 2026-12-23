import PaulTrap3D.ReconfigurableD4h
import Mathlib.Tactic

/-!
# Analytic mixed derivatives of the D4h potential (EL-49)

Differentiate each gradient component of the fixed D4h quartic in the two
other coordinate directions. The six actual derivatives agree in symmetric
pairs and with the imported off-diagonal Hessian polynomials.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open PaulTrap3D

/-- The off-diagonal D4h Hessian entries are actual mixed partial derivatives in both orders. -/
theorem d4h_mixed_hessian (a b x y z : ℝ) :
    HasDerivAt (fun t => gradX a b x t z) (hessXY a x y) y ∧
    HasDerivAt (fun t => gradY a b t y z) (hessXY a x y) x ∧
    HasDerivAt (fun t => gradX a b x y t) (hessXZ a x z) z ∧
    HasDerivAt (fun t => gradZ a b t y z) (hessXZ a x z) x ∧
    HasDerivAt (fun t => gradY a b x y t) (hessYZ a y z) z ∧
    HasDerivAt (fun t => gradZ a b x t z) (hessYZ a y z) y := by
  have hQuad (q c t : ℝ) : HasDerivAt (fun u : ℝ => q * u ^ 2 + c) (q * (2 * t)) t := by
    simpa using (((hasDerivAt_pow 2 t).const_mul q).add_const c)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert hQuad ((-12 + 12 * a) * x) (gradX a b x 0 z) y using 1 <;>
      simp [gradX, hessXY] <;> try funext <;> ring
  · convert hQuad ((-12 + 12 * a) * y) (gradY a b 0 y z) x using 1 <;>
      simp [gradY, hessXY] <;> try funext <;> ring
  · convert hQuad (-48 * a * x) (gradX a b x y 0) z using 1 <;>
      simp [gradX, hessXZ] <;> try funext <;> ring
  · convert hQuad (-48 * a * z) (gradZ a b 0 y z) x using 1 <;>
      simp [gradZ, hessXZ] <;> try funext <;> ring
  · convert hQuad (-48 * a * y) (gradY a b x y 0) z using 1 <;>
      simp [gradY, hessYZ] <;> try funext <;> ring
  · convert hQuad (-48 * a * z) (gradZ a b x 0 z) y using 1 <;>
      simp [gradZ, hessYZ] <;> try funext <;> ring

end Coelestis.Electromagnetism
