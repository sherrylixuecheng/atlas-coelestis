import Mathlib
import Stoodfast.Fields.Fluids.Compressible

/-!
# FL-09 · Rankine–Hugoniot jump condition for a scalar conservation law (statement)

**Theory.** A one-dimensional scalar conservation law `u_t + f(u)_x = 0` (for example the inviscid
Burgers equation `f(u) = u²/2`, or a traffic-flow or chromatography model) develops discontinuities
(shocks) in finite time, so solutions are understood in the weak (distributional) sense: `u` is a weak
solution if `∬ (u φ_t + f(u) φ_x) dx dt = 0` for every smooth compactly supported test function `φ`.
Let `u` equal a classical solution `u⁻` to the left of the straight shock line `x = s t` and another
classical solution `u⁺` to its right. The Rankine–Hugoniot theorem: `u` is a weak solution if and only
if, at every point of the shock line, the shock speed `s` and the one-sided values satisfy
`s (u⁺ − u⁻) = f(u⁺) − f(u⁻)`.

**Setting.** Real-valued `u(t, x)` on the whole `(t, x)`-plane, written `u t x`; flux `f : ℝ → ℝ` of
class `C¹`. The weak formulation `IsWeakSolution` uses test functions `φ` that are `C^∞` with compact
support in the plane and the iterated Lebesgue integral `∫ t, ∫ x`; partial derivatives are written
with `deriv` along each coordinate. The profile `shockProfile s uL uR` takes the value `uL t x` for
`x < s t` and `uR t x` for `x ≥ s t` (the value on the line itself does not matter, the line being
Lebesgue-null). Assumptions, all explicit hypotheses:
* `uL`, `uR` are `C¹` on the whole plane (that is, each side is `C¹` up to the shock line, with a
  `C¹` extension across it, the usual meaning of "piecewise `C¹`");
* `uL` satisfies `∂_t uL + ∂_x f(uL) = 0` pointwise on the open left side `x < s t`, and `uR` on the
  open right side `x > s t`.
The one-sided values on the shock at time `t` are `uL t (s t)` and `uR t (s t)`.

Two propositions:
* FL-09.1 `shock_weak_residual`: for every `C¹` compactly supported `φ`, the weak residual equals the
  line integral `∫ φ(t, s t) · (s [u] − [f(u)]) dt` of the jump defect along the shock (`[·]` = right
  minus left value). This is the divergence-theorem computation behind the condition.
* FL-09.2 `rankine_hugoniot`: the profile is a weak solution iff `s [u] = [f(u)]` at every time.

**Not covered here.** Curved shocks `x = σ(t)` (the condition then reads `σ'(t) [u] = [f(u)]`) and
shocks not passing through the origin; weak solutions on a half-plane `t > 0` with initial data;
several shocks or rarefaction waves; systems of conservation laws (the gas-dynamics Rankine–Hugoniot
relations for mass, momentum and energy across a normal shock); the Lax entropy condition (FL-16),
which selects the physically admissible shocks among those satisfying the jump condition; existence
and uniqueness of entropy solutions.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ContinuumMechanics/RankineHugoniot.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id FL-09 (propositions
FL-09.1, FL-09.2).
-/

namespace Coelestis.ContinuumMechanics

open MeasureTheory Function
open scoped ContDiff

/-- `u` is a weak solution of `u_t + f(u)_x = 0` on the `(t, x)`-plane: for every smooth
compactly supported test function `φ(t, x)`, `∫∫ (u φ_t + f(u) φ_x) dx dt = 0`. -/
def IsWeakSolution (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
    ∫ t, ∫ x, (u t x * deriv (fun τ => φ τ x) t + f (u t x) * deriv (φ t) x) = 0

/-- The function equal to `uL` left of the line `x = s t` and to `uR` on and right of it. -/
noncomputable def shockProfile (s : ℝ) (uL uR : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x < s * t then uL t x else uR t x

/-- **Weak residual of a shock profile** (FL-09.1). If `uL` and `uR` are `C¹` classical solutions
of `u_t + f(u)_x = 0` on the left and right of the line `x = s t`, then for every `C¹` compactly
supported test function `φ` the weak residual of the glued profile is the integral along the shock of
`φ` times the jump defect `s (u⁺ − u⁻) − (f(u⁺) − f(u⁻))`. -/
theorem shock_weak_residual (f : ℝ → ℝ) (s : ℝ) (uL uR : ℝ → ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (huL : ContDiff ℝ 1 (uncurry uL)) (huR : ContDiff ℝ 1 (uncurry uR))
    (hL : ∀ t x, x < s * t → deriv (fun τ => uL τ x) t + deriv (fun y => f (uL t y)) x = 0)
    (hR : ∀ t x, s * t < x → deriv (fun τ => uR τ x) t + deriv (fun y => f (uR t y)) x = 0)
    (φ : ℝ → ℝ → ℝ) (hφ : ContDiff ℝ 1 (uncurry φ)) (hφs : HasCompactSupport (uncurry φ)) :
    ∫ t, ∫ x, (shockProfile s uL uR t x * deriv (fun τ => φ τ x) t +
        f (shockProfile s uL uR t x) * deriv (φ t) x) =
      ∫ t, φ t (s * t) * (s * (uR t (s * t) - uL t (s * t)) -
        (f (uR t (s * t)) - f (uL t (s * t)))) := by
  sorry

/-- **Rankine–Hugoniot jump condition** (FL-09.2). A profile made of `C¹` classical solutions `uL`
left and `uR` right of the shock line `x = s t` is a weak solution of `u_t + f(u)_x = 0` if and only
if `s (u⁺ − u⁻) = f(u⁺) − f(u⁻)` at every point `(t, s t)` of the shock. -/
theorem rankine_hugoniot (f : ℝ → ℝ) (s : ℝ) (uL uR : ℝ → ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (huL : ContDiff ℝ 1 (uncurry uL)) (huR : ContDiff ℝ 1 (uncurry uR))
    (hL : ∀ t x, x < s * t → deriv (fun τ => uL τ x) t + deriv (fun y => f (uL t y)) x = 0)
    (hR : ∀ t x, s * t < x → deriv (fun τ => uR τ x) t + deriv (fun y => f (uR t y)) x = 0) :
    IsWeakSolution f (shockProfile s uL uR) ↔
      ∀ t, s * (uR t (s * t) - uL t (s * t)) = f (uR t (s * t)) - f (uL t (s * t)) := by
  sorry

/-- The Burgers flux `f(u) = u²/2`. -/
noncomputable def burgers (u : ℝ) : ℝ := u ^ 2 / 2

/-- The constant state `c` on the whole plane. -/
def const2 (c : ℝ) : ℝ → ℝ → ℝ := fun _ _ => c

theorem burgers_contDiff : ContDiff ℝ 1 burgers := by
  sorry

theorem const2_contDiff (c : ℝ) : ContDiff ℝ 1 (uncurry (const2 c)) := by
  sorry

theorem const2_pde (f : ℝ → ℝ) (c : ℝ) (t x : ℝ) :
    deriv (fun τ => const2 c τ x) t + deriv (fun y => f (const2 c t y)) x = 0 := by
  sorry

theorem burgers_shock_speed (a b s : ℝ) (hab : a ≠ b) :
    IsWeakSolution burgers (shockProfile s (const2 a) (const2 b)) ↔ s = (a + b) / 2 := by
  sorry

end Coelestis.ContinuumMechanics

-- ==== appended: R-FL09-EA23-EA63 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## FL-09.5–FL-09.10 · Curved shocks, systems and the gas-dynamics shock relations

**Theory.** The Rankine–Hugoniot conditions in their general one-dimensional form: across a
curved shock `x = σ(t)` a piecewise-`C¹` profile is a weak solution of the balance law
`ρ_t + F_x = 0` iff `σ'(t) [ρ] = [F]` at every point of the shock (`[·]` = right minus left trace).
Applied componentwise this gives the conditions for a system `u_t + f(u)_x = 0`, and applied to the
one-dimensional Euler equations of a perfect gas in conserved variables `(ρ, ρw, E)`,
`p = (γ − 1)(E − (ρw)²/(2ρ))`, it gives the mass, momentum and energy balances across a normal shock
in the shock frame, `u = w − σ'`, `v = 1/ρ`, `m = ρu`: `u = m v` on both sides,
`p + m² v` continuous, and `γ/(γ − 1) p v + u²/2` continuous. With these the perfect-gas
pressure ratio `p₂/p₁ = 1 + 2γ/(γ + 1)(M₁² − 1)` of FL-09.3 follows without assuming the balances.

**Setting and assumptions** (all explicit hypotheses). The shock curve `σ` is `C¹`. Each side's
density and flux fields are `C¹` on the whole `(t, x)`-plane (one-sided `C¹` traces with a `C¹`
extension across the shock, as in FL-09.2) and satisfy the equation classically on their open side.
Weak solutions are tested against `C^∞` compactly supported `φ` with the iterated integral
`∫ t, ∫ x`, as in `IsWeakSolution`. For a system the condition is imposed on each component; the flux
fields `(t, x) ↦ f(u(t, x))ᵢ` (not `f` itself) are assumed `C¹`, so fluxes such as Euler's, which
divide by the density, are allowed. For the Euler shock relations the densities are positive on the
shock and the mass flux `m` through it is nonzero (a shock, not a contact discontinuity); `γ > 1`.

**Proof.** The straight-shock argument of FL-09.1 with the shear `(t, y) ↦ (t, y + σ(t))`: on each
side the weak integrand is `∂_t(ρψ) + ∂_y((F − σ'ρ)ψ)` in sheared coordinates, Fubini and the
fundamental theorem of calculus leave the boundary term along `y = 0`. For the converse the test
functions `ψ(t) χ(x)` (with `χ` a smooth bump equal to `1` at `σ(t₀)`) need no smoothness of `σ`
beyond `C¹`. The gas-dynamics balances are the Galilean change to the shock frame of the three
jump conditions; the energy balance is divided by `m ≠ 0`.

**Not covered.** Weak solutions on a half-plane `t > 0` with initial data, several interacting
shocks, the entropy condition (FL-16), multidimensional shocks.

Catalogue ids FL-09.5–FL-09.10. Written by Claude Opus 5.5 medium (2026-12-25).
-/

namespace Coelestis.ContinuumMechanics

open MeasureTheory Set Filter Function Topology
open scoped ContDiff

/-- The function equal to `uL` left of the curve `x = σ(t)` and to `uR` on and right of it. -/
noncomputable def curvedProfile {α : Type*} (σ : ℝ → ℝ) (uL uR : ℝ → ℝ → α) (t x : ℝ) : α :=
  if x < σ t then uL t x else uR t x

/-- `u` is a weak solution of the system `u_t + f(u)_x = 0`: every component satisfies the weak
form against every smooth compactly supported test function `φ(t, x)`. -/
def IsWeakSolutionSystem {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (u : ℝ → ℝ → Fin n → ℝ) :
    Prop :=
  ∀ i : Fin n, ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
    ∫ t, ∫ x, (u t x i * deriv (fun τ => φ τ x) t + f (u t x) i * deriv (φ t) x) = 0

/-- Perfect-gas pressure `p = (γ − 1)(E − (ρw)²/(2ρ))` of the conserved state `q = (ρ, ρw, E)`. -/
noncomputable def eulerPressure (γ : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (q 2 - q 1 ^ 2 / (2 * q 0))

/-- Flux of the one-dimensional Euler equations in conserved variables `q = (ρ, ρw, E)`:
`(ρw, (ρw)²/ρ + p, (E + p) ρw/ρ)`. -/
noncomputable def eulerFlux (γ : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 1, q 1 ^ 2 / q 0 + eulerPressure γ q, (q 2 + eulerPressure γ q) * q 1 / q 0]
/-- **Weak residual across a curved shock** (FL-09.5). If `(ρL, FL)` and `(ρR, FR)` are `C¹`
classical solutions of `ρ_t + F_x = 0` left and right of the `C¹` curve `x = σ(t)`, the weak
residual of the glued profile against a `C¹` compactly supported `φ` is
`∫ φ(t, σ t) (σ'(t) [ρ] − [F]) dt`. -/
theorem balance_weak_residual (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ) (ρL FL ρR FR : ℝ → ℝ → ℝ)
    (hρL : ContDiff ℝ 1 (uncurry ρL)) (hFL : ContDiff ℝ 1 (uncurry FL))
    (hρR : ContDiff ℝ 1 (uncurry ρR)) (hFR : ContDiff ℝ 1 (uncurry FR))
    (hL : ∀ t x, x < σ t → deriv (fun τ => ρL τ x) t + deriv (FL t) x = 0)
    (hR : ∀ t x, σ t < x → deriv (fun τ => ρR τ x) t + deriv (FR t) x = 0)
    (φ : ℝ → ℝ → ℝ) (hφ : ContDiff ℝ 1 (uncurry φ)) (hφs : HasCompactSupport (uncurry φ)) :
    ∫ t, ∫ x, (curvedProfile σ ρL ρR t x * deriv (fun τ => φ τ x) t +
        curvedProfile σ FL FR t x * deriv (φ t) x) =
      ∫ t, φ t (σ t) * (deriv σ t * (ρR t (σ t) - ρL t (σ t)) - (FR t (σ t) - FL t (σ t))) := by
  sorry

/-- **Rankine–Hugoniot condition for a balance law across a curved shock** (FL-09.6). The profile
glued along the `C¹` curve `x = σ(t)` from `C¹` classical solutions of `ρ_t + F_x = 0` is a weak
solution iff `σ'(t) (ρR − ρL) = FR − FL` at every point `(t, σ t)` of the shock. -/
theorem balance_rankine_hugoniot (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ) (ρL FL ρR FR : ℝ → ℝ → ℝ)
    (hρL : ContDiff ℝ 1 (uncurry ρL)) (hFL : ContDiff ℝ 1 (uncurry FL))
    (hρR : ContDiff ℝ 1 (uncurry ρR)) (hFR : ContDiff ℝ 1 (uncurry FR))
    (hL : ∀ t x, x < σ t → deriv (fun τ => ρL τ x) t + deriv (FL t) x = 0)
    (hR : ∀ t x, σ t < x → deriv (fun τ => ρR τ x) t + deriv (FR t) x = 0) :
    (∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
      ∫ t, ∫ x, (curvedProfile σ ρL ρR t x * deriv (fun τ => φ τ x) t +
        curvedProfile σ FL FR t x * deriv (φ t) x) = 0) ↔
      ∀ t, deriv σ t * (ρR t (σ t) - ρL t (σ t)) = FR t (σ t) - FL t (σ t) := by
  sorry

/-- **Rankine–Hugoniot condition for a scalar conservation law across a curved shock**
(FL-09.7). A profile made of `C¹` classical solutions `uL` left and `uR` right of the `C¹` curve
`x = σ(t)` is a weak solution of `u_t + f(u)_x = 0` iff `σ'(t) (u⁺ − u⁻) = f(u⁺) − f(u⁻)` at every
point `(t, σ t)` of the shock. -/
theorem rankine_hugoniot_curved (f : ℝ → ℝ) (σ : ℝ → ℝ) (uL uR : ℝ → ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hσ : ContDiff ℝ 1 σ)
    (huL : ContDiff ℝ 1 (uncurry uL)) (huR : ContDiff ℝ 1 (uncurry uR))
    (hL : ∀ t x, x < σ t → deriv (fun τ => uL τ x) t + deriv (fun y => f (uL t y)) x = 0)
    (hR : ∀ t x, σ t < x → deriv (fun τ => uR τ x) t + deriv (fun y => f (uR t y)) x = 0) :
    IsWeakSolution f (curvedProfile σ uL uR) ↔
      ∀ t, deriv σ t * (uR t (σ t) - uL t (σ t)) = f (uR t (σ t)) - f (uL t (σ t)) := by
  sorry

/-- **Rankine–Hugoniot conditions for a system of conservation laws** (FL-09.8). For
`u_t + f(u)_x = 0` with `u ∈ ℝⁿ`, a profile glued along the `C¹` curve `x = σ(t)` from `C¹`
classical solutions with `C¹` flux fields is a weak solution iff
`σ'(t) (u⁺ − u⁻) = f(u⁺) − f(u⁻)` componentwise at every point of the shock. -/
theorem rankine_hugoniot_system {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (σ : ℝ → ℝ)
    (hσ : ContDiff ℝ 1 σ) (uL uR : ℝ → ℝ → Fin n → ℝ)
    (huL : ∀ i, ContDiff ℝ 1 (uncurry fun t x => uL t x i))
    (huR : ∀ i, ContDiff ℝ 1 (uncurry fun t x => uR t x i))
    (hfL : ∀ i, ContDiff ℝ 1 (uncurry fun t x => f (uL t x) i))
    (hfR : ∀ i, ContDiff ℝ 1 (uncurry fun t x => f (uR t x) i))
    (hL : ∀ i t x, x < σ t →
      deriv (fun τ => uL τ x i) t + deriv (fun y => f (uL t y) i) x = 0)
    (hR : ∀ i t x, σ t < x →
      deriv (fun τ => uR τ x i) t + deriv (fun y => f (uR t y) i) x = 0) :
    IsWeakSolutionSystem f (curvedProfile σ uL uR) ↔
      ∀ t i, deriv σ t * (uR t (σ t) i - uL t (σ t) i) =
        f (uR t (σ t)) i - f (uL t (σ t)) i := by
  sorry

/-- **Gas-dynamics Rankine–Hugoniot relations from the Euler equations** (FL-09.9). If the
profile glued along the `C¹` curve `x = σ(t)` from `C¹` classical solutions `qL`, `qR` of the
one-dimensional Euler equations of a perfect gas (`γ > 1`, conserved variables `(ρ, ρw, E)`, `C¹`
flux fields) is a weak solution, then at every time with positive densities on the shock and
nonzero mass flux `m = ρ⁻ (w⁻ − σ')` the shock-frame states satisfy the mass, momentum and energy
balances `u = m v`, `p₁ + m² v₁ = p₂ + m² v₂`, `γ/(γ − 1) p₁ v₁ + u₁²/2 = γ/(γ − 1) p₂ v₂ + u₂²/2`
with `v = 1/ρ` and `u = w − σ'`. -/
theorem euler_shock_rankine_hugoniot (γ : ℝ) (hγ : 1 < γ) (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ)
    (qL qR : ℝ → ℝ → Fin 3 → ℝ)
    (hqL : ∀ i, ContDiff ℝ 1 (uncurry fun t x => qL t x i))
    (hqR : ∀ i, ContDiff ℝ 1 (uncurry fun t x => qR t x i))
    (hfL : ∀ i, ContDiff ℝ 1 (uncurry fun t x => eulerFlux γ (qL t x) i))
    (hfR : ∀ i, ContDiff ℝ 1 (uncurry fun t x => eulerFlux γ (qR t x) i))
    (hL : ∀ i t x, x < σ t →
      deriv (fun τ => qL τ x i) t + deriv (fun y => eulerFlux γ (qL t y) i) x = 0)
    (hR : ∀ i t x, σ t < x →
      deriv (fun τ => qR τ x i) t + deriv (fun y => eulerFlux γ (qR t y) i) x = 0)
    (hweak : IsWeakSolutionSystem (eulerFlux γ) (curvedProfile σ qL qR)) (t : ℝ)
    (hρL : 0 < qL t (σ t) 0) (hρR : 0 < qR t (σ t) 0)
    (hm : qL t (σ t) 1 - deriv σ t * qL t (σ t) 0 ≠ 0) :
    Stoodfast.Physics.Continuum.RankineHugoniot γ (qL t (σ t) 1 - deriv σ t * qL t (σ t) 0)
      (eulerPressure γ (qL t (σ t))) (1 / qL t (σ t) 0) (qL t (σ t) 1 / qL t (σ t) 0 - deriv σ t)
      (eulerPressure γ (qR t (σ t))) (1 / qR t (σ t) 0)
      (qR t (σ t) 1 / qR t (σ t) 0 - deriv σ t) := by
  sorry

/-- **Normal-shock pressure ratio from the Euler equations** (FL-09.10). Under the hypotheses of
FL-09.9, with positive upstream pressure and a density jump, the pressure ratio across the shock
is `p₂/p₁ = 1 + 2γ/(γ + 1)(M₁² − 1)`, `M₁ = u₁/√(γ p₁ v₁)` the shock-frame upstream Mach number. -/
theorem euler_shock_pressure_ratio (γ : ℝ) (hγ : 1 < γ) (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ)
    (qL qR : ℝ → ℝ → Fin 3 → ℝ)
    (hqL : ∀ i, ContDiff ℝ 1 (uncurry fun t x => qL t x i))
    (hqR : ∀ i, ContDiff ℝ 1 (uncurry fun t x => qR t x i))
    (hfL : ∀ i, ContDiff ℝ 1 (uncurry fun t x => eulerFlux γ (qL t x) i))
    (hfR : ∀ i, ContDiff ℝ 1 (uncurry fun t x => eulerFlux γ (qR t x) i))
    (hL : ∀ i t x, x < σ t →
      deriv (fun τ => qL τ x i) t + deriv (fun y => eulerFlux γ (qL t y) i) x = 0)
    (hR : ∀ i t x, σ t < x →
      deriv (fun τ => qR τ x i) t + deriv (fun y => eulerFlux γ (qR t y) i) x = 0)
    (hweak : IsWeakSolutionSystem (eulerFlux γ) (curvedProfile σ qL qR)) (t : ℝ)
    (hρL : 0 < qL t (σ t) 0) (hρR : 0 < qR t (σ t) 0)
    (hm : qL t (σ t) 1 - deriv σ t * qL t (σ t) 0 ≠ 0)
    (hp : 0 < eulerPressure γ (qL t (σ t))) (hjump : qR t (σ t) 0 ≠ qL t (σ t) 0) :
    eulerPressure γ (qR t (σ t)) / eulerPressure γ (qL t (σ t)) =
      Stoodfast.Fields.Fluids.Compressible.normalShockRatio
        ((qL t (σ t) 1 / qL t (σ t) 0 - deriv σ t) /
          Real.sqrt (γ * eulerPressure γ (qL t (σ t)) * (1 / qL t (σ t) 0))) γ := by
  sorry

end Coelestis.ContinuumMechanics
