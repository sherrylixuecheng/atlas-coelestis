import CoelestisStatements.Elasticity.IsotropicAcousticModes
import ContinuumMechanics.Elastostatics.NavierLame

/-!
# EA-24 · Planar bulk displacements in the actual Navier equations

In an infinite homogeneous isotropic solid, take Cartesian fields that depend
on space through the single coordinate `n⋅x` for a unit vector `n`.
Differentiation of the native stress residual gives the acoustic tensor.
The longitudinal and transverse profiles then obey separate scalar and
vector wave equations. A traveling wave of fixed nonzero polarization and
non-affine scalar shape has one of the two corresponding speeds. The result
is for planar bulk fields and imposes no boundary.
-/

namespace Coelestis.Elasticity

open Matrix

/-- The native zero-body-force dynamic Navier equation. The spatial residual is
the negative divergence of the actual infinitesimal Hooke stress. -/
noncomputable def SolvesBulkNavier (lam mu rho : ℝ)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ t x i, rho * deriv (fun s => deriv (fun v => u v x i) s) t =
    -ContinuumMechanics.NavierLame.res lam mu (fun j y => u t y j) i x

/-- Turn a planar profile into an actual Cartesian displacement field. -/
def planarBulkField (n : Fin 3 → ℝ) (V : ℝ → ℝ → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  V t (n ⬝ᵥ x) i

/-- Scalar longitudinal projection of the profile along the unit normal. -/
def bulkLongitudinalProfile (n : Fin 3 → ℝ) (V : ℝ → ℝ → Fin 3 → ℝ)
    (t s : ℝ) : ℝ :=
  n ⬝ᵥ V t s

/-- Vector transverse projection of the profile. -/
def bulkTransverseProfile (n : Fin 3 → ℝ) (V : ℝ → ℝ → Fin 3 → ℝ)
    (t s : ℝ) (i : Fin 3) : ℝ :=
  V t s i - bulkLongitudinalProfile n V t s * n i

/-- The actual stress divergence of a planar field is the acoustic tensor applied
to the second profile derivative. -/
theorem isotropic_planar_stress_divergence (lam mu : ℝ) (n : Fin 3 → ℝ)
    (hn : n ⬝ᵥ n = 1) (V : ℝ → Fin 3 → ℝ)
    (hV : ∀ i, ContDiff ℝ 2 (fun s => V s i)) (x : Fin 3 → ℝ) (i : Fin 3) :
    -ContinuumMechanics.NavierLame.res lam mu (fun j y => V (n ⬝ᵥ y) j) i x =
      isotropicAcousticAction lam mu n
        (fun j => deriv (deriv (fun s => V s j)) (n ⬝ᵥ x)) i := by
  sorry

/-- The actual three-component Navier equation is equivalent to the separate
longitudinal and transverse wave equations for these planar profiles. -/
theorem isotropic_planar_bulk_wave_iff
    (lam mu rho : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (V : ℝ → ℝ → Fin 3 → ℝ)
    (hTime : ∀ s i, ContDiff ℝ 2 (fun t => V t s i))
    (hSpace : ∀ t i, ContDiff ℝ 2 (fun s => V t s i)) :
    SolvesBulkNavier lam mu rho (planarBulkField n V) ↔
      (∀ t s, rho * deriv (deriv (fun v => bulkLongitudinalProfile n V v s)) t =
        (lam + 2 * mu) * deriv (deriv (bulkLongitudinalProfile n V t)) s) ∧
      (∀ t s i, rho * deriv (deriv (fun v => bulkTransverseProfile n V v s i)) t =
        mu * deriv (deriv (fun z => bulkTransverseProfile n V t z i)) s) := by
  sorry

/-- A nonzero fixed polarization and a non-affine scalar shape give a traveling
solution exactly when the polarization satisfies the native acoustic eigenproblem. -/
theorem isotropic_planar_traveling_shape_iff
    (lam mu rho c : ℝ) (n p : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    (hShape : ∃ s, deriv (deriv F) s ≠ 0) :
    SolvesBulkNavier lam mu rho
      (planarBulkField n (fun t s i => p i * F (s - c * t))) ↔
        isotropicAcousticAction lam mu n p = (rho * c ^ 2) • p := by
  sorry

/-- A nonzero traveling displacement with prescribed propagation normal and
nonnegative speed therefore travels at the longitudinal or transverse speed. -/
theorem isotropic_planar_traveling_shape_speed
    (lam mu rho c : ℝ) (hrho : 0 < rho) (hmu : 0 < mu)
    (hL : 0 < lam + 2 * mu) (hc : 0 ≤ c)
    (n p : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (hp : p ≠ 0)
    (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    (hShape : ∃ s, deriv (deriv F) s ≠ 0)
    (hPDE : SolvesBulkNavier lam mu rho
      (planarBulkField n (fun t s i => p i * F (s - c * t)))) :
    c = Real.sqrt ((lam + 2 * mu) / rho) ∨ c = Real.sqrt (mu / rho) := by
  sorry

end Coelestis.Elasticity
