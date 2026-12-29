import PaulTrap3D.ReconfigurableD4h
import Coelestis.Electromagnetism.D4hDerivedHessian

/-!
# The Crown-13 benchmark with the derived D₄ₕ Hessian · EL-42

For the specified quartic potential, the polynomial RF null predicate agrees
with criticality and nondegeneracy defined by actual coordinate derivatives.
This follows from the computed gradient and Hessian. At the Crown-13
parameters this transfers the listed sites and their bounds from the imported
benchmark. The statement treats the listed spatial sites.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

/-- The iterated-derivative site predicate agrees with the upstream polynomial predicate. -/
theorem d4h_nondegenerate_iff_upstream (a b x y z : ℝ) :
    IsNondegenerateCriticalSite a b x y z ↔ PaulTrap3D.IsNondegenRFNull a b x y z := by
  have hx : deriv (fun u => d4hPotential a b u y z) x = PaulTrap3D.gradX a b x y z :=
    (PaulTrap3D.hasDerivAt_phiD4h_x a b x y z).deriv
  have hy : deriv (fun u => d4hPotential a b x u z) y = PaulTrap3D.gradY a b x y z :=
    (PaulTrap3D.hasDerivAt_phiD4h_y a b x y z).deriv
  have hz : deriv (fun u => d4hPotential a b x y u) z = PaulTrap3D.gradZ a b x y z :=
    (PaulTrap3D.hasDerivAt_phiD4h_z a b x y z).deriv
  have hHess : d4hHessian a b x y z = PaulTrap3D.hessD4h a b x y z := by
    exact d4hHessian_eq a b x y z
  unfold IsNondegenerateCriticalSite PaulTrap3D.IsNondegenRFNull
  rw [hx, hy, hz, hHess]

/-- At the Crown-13 parameters, the listed sites are critical with nonzero
iterated-derivative Hessian determinant, and the ring and crown lie inside radius `1/2`. -/
theorem d4h_crown13_derived_benchmark :
    let a : ℝ := -4 / 25
    let b : ℝ := -1 / 5
    let xe : ℝ := Real.sqrt (5 / 148)
    let xc : ℝ := Real.sqrt (1 / 14)
    let zc : ℝ := Real.sqrt (13 / 224)
    IsNondegenerateCriticalSite a b 0 0 0 ∧
      (∀ sx sy : ℝ, sx ^ 2 = 1 → sy ^ 2 = 1 →
        IsNondegenerateCriticalSite a b (sx * xe) (sy * xe) 0 ∧
          (sx * xe) ^ 2 + (sy * xe) ^ 2 < 1 / 4) ∧
      (∀ sx sy sz : ℝ, sx ^ 2 = 1 → sy ^ 2 = 1 → sz ^ 2 = 1 →
        IsNondegenerateCriticalSite a b (sx * xc) (sy * xc) (sz * zc) ∧
          (sx * xc) ^ 2 + (sy * xc) ^ 2 + (sz * zc) ^ 2 < 1 / 4) := by
  simpa only [d4h_nondegenerate_iff_upstream] using PaulTrap3D.crown13_benchmark

end Coelestis.Electromagnetism
