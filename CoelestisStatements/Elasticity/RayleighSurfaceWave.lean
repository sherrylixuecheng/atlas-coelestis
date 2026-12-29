import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-!
# EA-63 · Rayleigh surface-wave speed from the secular equation (EA-?? · proposed)

Setting and assumptions: a homogeneous isotropic linear-elastic half-space with longitudinal
speed `c_L > 0` and transverse speed `c_T = κ c_L`, `0 < κ < 1`, so `κ² ∈ (0, 1)`. Write
`ξ = c_R² / c_T²` for the squared surface-wave speed in units of `c_T²`.
Version: assumption-based. The traction-free condition for a wave decaying into the solid,
`(2 − ξ)² = 4 √((1 − ξ)(1 − κ² ξ))` for `0 < ξ < 1`, is the starting point; its derivation from
the half-space wave equations is a separate proposition and is not proved here. The squared
(rationalized) form is the cubic `R(ξ) = ξ³ − 8ξ² + 8(3 − 2κ²)ξ − 16(1 − κ²)`.
Results: (i) `R` has exactly one root in `(0, 1)`; (ii) on `(0, 1)` a root of `R` is the same as
a solution of the unsquared secular equation; (iii) with `c_T = κ c_L` there is exactly one
speed `c_R` with `0 < c_R < c_T` and `R(c_R² / c_T²) = 0`, and `c_T < c_L`.
The hypothesis `0 < κ²` is the physical range; the algebra below only uses `κ² < 1`.
Proof sketch: `R(0) = −16(1 − κ²) < 0 < 1 = R(1)` gives a root by the intermediate value
theorem. Uniqueness is strict concavity (`R'' = 6ξ − 16 < 0` on `(0, 1)`) in divided-difference
form: for roots `r₁ < r₂ < 1`, `(r₂ − r₁)((1 − r₂)(1 − r₁)(7 − r₁ − r₂) + 1)
= (1 − r₁)R(r₂) − (1 − r₂)R(r₁) = 0`, impossible. Squaring uses
`(2 − ξ)⁴ − 16(1 − ξ)(1 − κ²ξ) = ξ R(ξ)` with `ξ > 0` and both sides nonnegative.
Not covered: the derivation of the secular equation from the Navier equations with a
traction-free surface, the displacement field, roots outside `(0, 1)` (leaky waves), and
anisotropic or layered media.
Source: Lord Rayleigh, "On waves propagated along the plane surface of an elastic solid",
Proc. London Math. Soc. s1-17 (1885) 4–11, DOI 10.1112/plms/s1-17.1.4.
Catalogue id: EA-?? (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- Squared Rayleigh function `R(ξ) = ξ³ − 8ξ² + 8(3 − 2κ²)ξ − 16(1 − κ²)`. The argument `κ2`
stands for `κ² = c_T² / c_L²` and `ξ` for `c_R² / c_T²`. -/
noncomputable def rayleighCubic (κ2 ξ : ℝ) : ℝ :=
  ξ ^ 3 - 8 * ξ ^ 2 + 8 * (3 - 2 * κ2) * ξ - 16 * (1 - κ2)

/-- (i) For `κ² ∈ (0, 1)` the squared Rayleigh function has exactly one root in `(0, 1)`. -/
theorem rayleigh_existsUnique_root (κ2 : ℝ) (hκ : κ2 ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! ξ : ℝ, ξ ∈ Set.Ioo (0 : ℝ) 1 ∧ rayleighCubic κ2 ξ = 0 := by
  sorry

/-- (ii) On `(0, 1)`, a root of the squared Rayleigh function is exactly a solution of the
unsquared secular equation `(2 − ξ)² = 4 √((1 − ξ)(1 − κ² ξ))`. -/
theorem rayleigh_secular_iff (κ2 ξ : ℝ) (hκ : κ2 ∈ Set.Ioo (0 : ℝ) 1)
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    rayleighCubic κ2 ξ = 0 ↔ (2 - ξ) ^ 2 = 4 * Real.sqrt ((1 - ξ) * (1 - κ2 * ξ)) := by
  sorry

/-- (iii) With `c_T = κ c_L`, `0 < κ < 1`, `c_L > 0`: `c_T < c_L`, and there is exactly one speed
`c_R` with `0 < c_R < c_T` whose ratio `ξ = c_R² / c_T²` is a root of the squared Rayleigh
function; hence `0 < c_R < c_T < c_L`. -/
theorem rayleigh_speed_order (κ cL cT : ℝ) (hκpos : 0 < κ) (hκlt : κ < 1) (hcL : 0 < cL)
    (hcT : cT = κ * cL) :
    cT < cL ∧ ∃! cR : ℝ, 0 < cR ∧ cR < cT ∧ rayleighCubic (κ ^ 2) (cR ^ 2 / cT ^ 2) = 0 := by
  sorry

end Coelestis.Elasticity

-- ==== appended: R-FL09-EA23-EA63 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## EA-63.4–EA-63.7 · The secular equation derived from the Navier equations

**Theory.** Rayleigh (1885): a homogeneous isotropic elastic half-space `z > 0` with Lamé
constants `λ`, `μ` and density `ρ` carries a surface wave `u = ∇φ + ∇×(ψ ŷ)` built from a
P potential `φ = A e^{−kaz} cos k(x − ct)` and an SV potential `ψ = B e^{−kbz} sin k(x − ct)` that
decay into the solid. Such a field solves the plane-strain Navier equations
`ρ ü = (λ + 2μ) ∇(∇·u) − μ ∇×∇×u` when `(λ + 2μ)(1 − a²) = ρc²` and `μ(1 − b²) = ρc²`, and its
surface `z = 0` is traction-free (`σ_xz = σ_zz = 0`) for some `(A, B) ≠ 0` iff
`(2 − ξ)² = 4ab` with `ξ = ρc²/μ = c²/c_T²`, which for `a = √(1 − κ²ξ)`, `b = √(1 − ξ)`,
`κ² = μ/(λ + 2μ) = c_T²/c_L²` is the secular equation of EA-63.2. Together with EA-63.1, for every
wavenumber `k > 0` there is exactly one speed `0 < c < c_T = √(μ/ρ)` that carries such a wave.

**Setting and assumptions** (explicit hypotheses). Displacement `(u, w)(t, x, z)` in the `x`-`z`
plane, solid `z > 0`, free surface `z = 0`. The Navier equations are imposed at every point with
`z > 0`, written with iterated one-variable derivatives (`PlaneNavierHalfSpace`); the traction-free
condition uses the first derivatives of the field at `z = 0` (`TractionFreeSurface`). For the
existence statements `μ > 0`, `ρ > 0`, `λ + μ > 0` (so `c_T < c_L`), `k > 0`, and the decay rates
are the positive roots `a = √(1 − ρc²/(λ + 2μ))`, `b = √(1 − ρc²/μ)`.

**Version.** The normal-mode (Ansatz) derivation: the field is the potential representation with
exponentially decaying amplitudes. It is not shown that every decaying
solution of the Navier equations with a free surface has this form.

**Not covered.** Leaky waves (`c ≥ c_T`), anisotropic or layered media, the energy and depth
profile of the wave beyond the formula for the field.

Catalogue ids EA-63.4–EA-63.7. Written by Claude Opus 5.5 medium (2026-12-25).
-/

namespace Coelestis.Elasticity

/-- Plane-strain Navier equations in the half-space `z > 0`:
`ρ u_tt = (λ + 2μ) u_xx + μ u_zz + (λ + μ) w_xz` and
`ρ w_tt = μ w_xx + (λ + 2μ) w_zz + (λ + μ) u_xz` for the displacement `(u, w)(t, x, z)`. -/
def PlaneNavierHalfSpace (lam mu rho : ℝ) (u w : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t x z : ℝ, 0 < z →
    rho * deriv (fun τ => deriv (fun τ' => u τ' x z) τ) t =
        (lam + 2 * mu) * deriv (fun ξ => deriv (fun ξ' => u t ξ' z) ξ) x +
          mu * deriv (fun ζ => deriv (fun ζ' => u t x ζ') ζ) z +
          (lam + mu) * deriv (fun ξ => deriv (fun ζ => w t ξ ζ) z) x ∧
      rho * deriv (fun τ => deriv (fun τ' => w τ' x z) τ) t =
        mu * deriv (fun ξ => deriv (fun ξ' => w t ξ' z) ξ) x +
          (lam + 2 * mu) * deriv (fun ζ => deriv (fun ζ' => w t x ζ') ζ) z +
          (lam + mu) * deriv (fun ξ => deriv (fun ζ => u t ξ ζ) z) x

/-- The surface `z = 0` is traction-free: `σ_xz = μ (u_z + w_x) = 0` and
`σ_zz = λ u_x + (λ + 2μ) w_z = 0` there. -/
def TractionFreeSurface (lam mu : ℝ) (u w : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ, mu * (deriv (fun ζ => u t x ζ) 0 + deriv (fun ξ => w t ξ 0) x) = 0 ∧
    lam * deriv (fun ξ => u t ξ 0) x + (lam + 2 * mu) * deriv (fun ζ => w t x ζ) 0 = 0

/-- Horizontal displacement `u = ∂ₓφ − ∂_zψ` of the potentials `φ = A e^{−kaz} cos k(x − ct)`,
`ψ = B e^{−kbz} sin k(x − ct)`. -/
noncomputable def rayleighU (k c a b A B : ℝ) (t x z : ℝ) : ℝ :=
  (-(k * A) * Real.exp (-(k * a * z)) + k * b * B * Real.exp (-(k * b * z))) *
    Real.sin (k * (x - c * t))

/-- Vertical displacement `w = ∂_zφ + ∂ₓψ` of the same potentials. -/
noncomputable def rayleighW (k c a b A B : ℝ) (t x z : ℝ) : ℝ :=
  (-(k * a * A) * Real.exp (-(k * a * z)) + k * B * Real.exp (-(k * b * z))) *
    Real.cos (k * (x - c * t))
/-- **The decaying P/SV potential field solves the Navier equations** (EA-63.4). If
`(λ + 2μ)(1 − a²) = ρc²` and `μ(1 − b²) = ρc²`, the displacement built from
`φ = A e^{−kaz} cos k(x − ct)` and `ψ = B e^{−kbz} sin k(x − ct)` satisfies the plane-strain Navier
equations. -/
theorem rayleigh_ansatz_navier (lam mu rho k c a b A B : ℝ)
    (ha : (lam + 2 * mu) * (1 - a ^ 2) = rho * c ^ 2) (hb : mu * (1 - b ^ 2) = rho * c ^ 2) :
    PlaneNavierHalfSpace lam mu rho (rayleighU k c a b A B) (rayleighW k c a b A B) := by
  sorry

/-- **Traction-free surface iff the secular equation** (EA-63.5). For `k ≠ 0`, `μ ≠ 0`, a decay
rate `a > 0` and a rate `b` with `(λ + 2μ)(1 − a²) = ρc²` and `μ(1 − b²) = ρc²`, some nonzero
amplitude pair `(A, B)` makes the surface `z = 0` of the potential field traction-free iff
`(2 − ρc²/μ)² = 4ab`. -/
theorem rayleigh_traction_free_iff (lam mu rho k c a b : ℝ) (hk : k ≠ 0) (hmu : mu ≠ 0)
    (ha0 : 0 < a)
    (ha : (lam + 2 * mu) * (1 - a ^ 2) = rho * c ^ 2) (hb : mu * (1 - b ^ 2) = rho * c ^ 2) :
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      TractionFreeSurface lam mu (rayleighU k c a b A B) (rayleighW k c a b A B)) ↔
      (2 - rho * c ^ 2 / mu) ^ 2 = 4 * a * b := by
  sorry

/-- **Rayleigh surface waves from the secular equation** (EA-63.6). For `μ, ρ > 0`, `λ + μ > 0`,
`k > 0` and a speed `0 < c < c_T = √(μ/ρ)`, with the decay rates
`a = √(1 − ρc²/(λ + 2μ))`, `b = √(1 − ρc²/μ)`: a nonzero potential field solving the Navier
equations with a traction-free surface exists iff `ξ = ρc²/μ` is a root of the rationalized
Rayleigh cubic with `κ² = μ/(λ + 2μ)`. -/
theorem rayleigh_surface_wave_iff (lam mu rho k c : ℝ) (hmu : 0 < mu) (hrho : 0 < rho)
    (hlm : 0 < lam + mu) (hk : 0 < k) (hc0 : 0 < c) (hcT : c < Real.sqrt (mu / rho)) :
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      PlaneNavierHalfSpace lam mu rho
        (rayleighU k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B)
        (rayleighW k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B) ∧
      TractionFreeSurface lam mu
        (rayleighU k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B)
        (rayleighW k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B)) ↔
      rayleighCubic (mu / (lam + 2 * mu)) (rho * c ^ 2 / mu) = 0 := by
  sorry

/-- **Rayleigh surface wave: existence and uniqueness of the speed** (EA-63.7). In an isotropic
elastic half-space with `μ, ρ > 0` and `λ + μ > 0`, for every wavenumber `k > 0` there is exactly
one speed `0 < c < c_T = √(μ/ρ)` for which a nonzero decaying P/SV potential field with decay
rates `a = √(1 − ρc²/(λ + 2μ))`, `b = √(1 − ρc²/μ)` solves the Navier equations with a
traction-free surface. -/
theorem rayleigh_surface_wave (lam mu rho k : ℝ) (hmu : 0 < mu) (hrho : 0 < rho)
    (hlm : 0 < lam + mu) (hk : 0 < k) :
    ∃! c : ℝ, 0 < c ∧ c < Real.sqrt (mu / rho) ∧ ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      PlaneNavierHalfSpace lam mu rho
        (rayleighU k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B)
        (rayleighW k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B) ∧
      TractionFreeSurface lam mu
        (rayleighU k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B)
        (rayleighW k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B) := by
  sorry

end Coelestis.Elasticity
