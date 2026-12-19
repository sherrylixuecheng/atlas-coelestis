import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
import Mathlib.Tactic

/-!
# Covariant back-to-back coordinates for a massless pair (QF-22 supplement)

Two noncollinear future null momenta with positive Minkowski product
define their common center-of-momentum axis without choosing spatial
coordinates. The normalized sum is unit future timelike, and the normalized
difference is orthogonal unit spacelike. Each original momentum has the same
time coefficient and opposite axial coefficients. Linear transformations
fixing both axes therefore fix the momenta. The transformation of helicity
states and the forward charge limit remain open.
-/

open Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false


/-- The total momentum and momentum difference define normalized covariant
back-to-back axes for a null pair with positive product. -/
theorem massless_back_to_back_axes {d : ℕ} (p q : Lorentz.Vector d)
    (hp : ⟪p, p⟫ₘ = 0) (hq : ⟪q, q⟫ₘ = 0)
    (hpFuture : 0 < p.timeComponent) (hqFuture : 0 < q.timeComponent)
    (hPair : 0 < ⟪p, q⟫ₘ) :
    let M := Real.sqrt (2 * ⟪p, q⟫ₘ)
    let T := M⁻¹ • (p + q)
    let L := M⁻¹ • (p - q)
    0 < M ∧ 0 < T.timeComponent ∧
      ⟪T, T⟫ₘ = 1 ∧ ⟪L, L⟫ₘ = -1 ∧ ⟪T, L⟫ₘ = 0 ∧
      p = (M / 2) • (T + L) ∧ q = (M / 2) • (T - L) := by
  sorry

/-- A linear axis rotation fixing the normalized axes fixes both momenta. -/
theorem massless_back_to_back_rotation_fixes {d : ℕ} (p q T L : Lorentz.Vector d)
    (E : ℝ) (Λ : Lorentz.Vector d →ₗ[ℝ] Lorentz.Vector d)
    (hp : p = E • (T + L)) (hq : q = E • (T - L))
    (hT : Λ T = T) (hL : Λ L = L) :
    Λ p = p ∧ Λ q = q := by
  sorry

end Coelestis.QuantumFieldTheory
