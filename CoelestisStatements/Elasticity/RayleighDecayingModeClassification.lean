import CoelestisStatements.Elasticity.RayleighSurfaceWave
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# EA-63 · Completeness of decaying sagittal traveling quadrature

For a homogeneous isotropic plane-strain half-space, a subsonic traveling mode of the
form `u = U(z) sin(k(x−ct))`, `w = W(z) cos(k(x−ct))` has the decaying P/SV potential
representation if its horizontal profile tends to zero. The divergence and shear
amplitudes obey separate scalar ODEs. The two positive-depth growing terms are
excluded in order of their growth rates using the horizontal displacement itself.
The continuous surface traces give the existing free-surface secular equation.
The physical existence and uniqueness assertion is for the speed at a fixed
positive wave number. The global `C³` profiles supply ordinary derivatives at the
surface. Only one real quadrature is asserted here. Leaky modes, SH modes and
anisotropic media are outside this scope.
-/

namespace Coelestis.Elasticity

open Filter Set
open scoped Topology

/-- A nonzero sagittal single-quadrature solution of the actual plane-strain equations and
the traction-free boundary condition. Horizontal displacement decays at positive depth. -/
def IsDecayingRayleighQuadrature (lam mu rho k c : ℝ) (U W : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 U ∧ ContDiff ℝ 3 W ∧ Tendsto U atTop (𝓝 0) ∧
    (∃ z ≥ 0, U z ≠ 0 ∨ W z ≠ 0) ∧
    PlaneNavierHalfSpace lam mu rho
      (fun t x z => U z * Real.sin (k * (x - c * t)))
      (fun t x z => W z * Real.cos (k * (x - c * t))) ∧
    TractionFreeSurface lam mu
      (fun t x z => U z * Real.sin (k * (x - c * t)))
      (fun t x z => W z * Real.cos (k * (x - c * t)))

/-- The actual decaying subsonic mode has the P/SV representation, including the
free-surface traces of the same P/SV field. -/
theorem rayleigh_decaying_quadrature_potentials
    (lam mu rho k c : ℝ) (hmu : 0 < mu) (hrho : 0 < rho) (hlm : 0 < lam + mu)
    (hk : 0 < k) (hc : 0 < c) (hcT : c < Real.sqrt (mu / rho))
    (U W : ℝ → ℝ) (hMode : IsDecayingRayleighQuadrature lam mu rho k c U W) :
    let a := Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu))
    let b := Real.sqrt (1 - rho * c ^ 2 / mu)
    ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      (∀ t x z : ℝ, 0 ≤ z →
        U z * Real.sin (k * (x - c * t)) = rayleighU k c a b A B t x z ∧
        W z * Real.cos (k * (x - c * t)) = rayleighW k c a b A B t x z) ∧
      TractionFreeSurface lam mu (rayleighU k c a b A B) (rayleighW k c a b A B) := by
  sorry

/-- A subsonic speed supports a decaying traveling quadrature precisely at the
classical Rayleigh root. -/
theorem rayleigh_decaying_quadrature_iff
    (lam mu rho k c : ℝ) (hmu : 0 < mu) (hrho : 0 < rho) (hlm : 0 < lam + mu)
    (hk : 0 < k) (hc : 0 < c) (hcT : c < Real.sqrt (mu / rho)) :
    (∃ U W, IsDecayingRayleighQuadrature lam mu rho k c U W) ↔
      rayleighCubic (mu / (lam + 2 * mu)) (rho * c ^ 2 / mu) = 0 := by
  sorry

/-- At fixed positive wave number there is exactly one positive subsonic speed in
this class of nonzero decaying traveling modes. -/
theorem rayleigh_decaying_quadrature_unique_speed
    (lam mu rho k : ℝ) (hmu : 0 < mu) (hrho : 0 < rho) (hlm : 0 < lam + mu)
    (hk : 0 < k) :
    ∃! c : ℝ, 0 < c ∧ c < Real.sqrt (mu / rho) ∧
      ∃ U W, IsDecayingRayleighQuadrature lam mu rho k c U W := by
  sorry

end Coelestis.Elasticity
