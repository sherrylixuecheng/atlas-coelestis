import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# PL-07 · Alfvén waves in linearized ideal MHD (statement)

A perfectly conducting, incompressible fluid of uniform mass density `ρ₀ > 0` sits in a
uniform magnetic field `B₀` (SI units, vacuum permeability `μ₀ > 0`). Small perturbations of
velocity `δv`, magnetic field `δb` and total pressure `δp_tot = δp + B₀·δb/μ₀` are taken as
plane waves `∝ exp(i(k·x − ωt))` with a real wavevector `k ∈ ℝ³` and a real frequency `ω`;
their complex amplitudes are vectors `δv, δb : Fin 3 → ℂ` and a number `δp : ℂ`.

**The model.** Substituting `∂ₜ ↦ −iω` and `∇ ↦ ik` in the linearized ideal incompressible
MHD equations (momentum, induction, `∇·v = 0`, `∇·B = 0`) gives the algebraic system
`AlfvenMode`:
* `−iωρ₀ δv = i(k·B₀) δb / μ₀ − i k δp`,
* `−iω δb = i(k·B₀) δv`,
* `k·δv = 0` and `k·δb = 0`.

These amplitude equations are the stated starting point. Deriving them from the nonlinear
ideal-MHD partial differential equations (PL-06, still to do) is not covered.

**Results.** With `v_A = B₀ / √(μ₀ρ₀)` the Alfvén velocity:
* `alfven_dispersion`: a solution with `δv ≠ 0` or `δb ≠ 0` exists exactly when
  `ω² = (k·v_A)²`, i.e. `ω = ±k·v_A`. No assumption `k ≠ 0` is needed: for `k = 0` both sides
  say `ω = 0`.
* `alfven_pressure_vanishes`: for `k ≠ 0` every solution has `δp = 0` (dot the momentum
  equation with `k` and use the two transversality conditions).
* `alfven_polarization`: on the branch `ω = s (k·v_A)`, `s = ±1`, with `k·B₀ ≠ 0`, the
  perturbations are locked together as `δb = −s √(μ₀ρ₀) δv` (and `δp = 0`).

Proof sketch: dotting the momentum equation with `k` kills `k δp`; eliminating `δb` (or `δv`)
between the two remaining equations gives `(ω²μ₀ρ₀ − (k·B₀)²) δv = 0` and the same for `δb`.
Conversely a nonzero complex vector orthogonal to `k` always exists in three dimensions, and
`δb = −(k·B₀/ω) δv` (or `δb = 0` when `ω = 0`) completes a solution.

Not covered: compressibility (fast and slow magnetosonic waves), resistivity and viscosity,
Hall and kinetic effects, nonuniform backgrounds, and the case `k·B₀ = 0`, where `ω = 0` and
`δb` is not tied to `δv`.

Catalogue id: PL-07.
-/

namespace Coelestis.Plasma

open Complex

/-- The Alfvén velocity `v_A = B₀ / √(μ₀ ρ₀)` of a uniform field `B₀` in a fluid of mass
density `ρ₀` (SI units, vacuum permeability `μ₀`). -/
noncomputable def alfvenVelocity (μ₀ ρ₀ : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (μ₀ * ρ₀))⁻¹ • B₀

/-- The plane-wave amplitude equations of linearized ideal incompressible MHD about a uniform
field `B₀` and density `ρ₀`, for perturbations `∝ exp(i(k·x − ωt))` with real `k` and `ω`:
complex velocity amplitude `δv`, magnetic amplitude `δb` and total-pressure amplitude `δp`.
Component by component,
* momentum: `−iωρ₀ δvᵢ = i(k·B₀) δbᵢ / μ₀ − i kᵢ δp`,
* induction: `−iω δbᵢ = i(k·B₀) δvᵢ`,
* incompressibility `k·δv = 0` and `div b = 0`, i.e. `k·δb = 0`. -/
def AlfvenMode (μ₀ ρ₀ ω : ℝ) (B₀ k : EuclideanSpace ℝ (Fin 3))
    (δv δb : Fin 3 → ℂ) (δp : ℂ) : Prop :=
  (∀ i, -(I * ω * ρ₀) * δv i =
      I * ((inner ℝ k B₀ / μ₀ : ℝ) : ℂ) * δb i - I * (k i : ℂ) * δp) ∧
  (∀ i, -(I * ω) * δb i = I * (inner ℝ k B₀ : ℂ) * δv i) ∧
  ∑ i, (k i : ℂ) * δv i = 0 ∧
  ∑ i, (k i : ℂ) * δb i = 0

/-- **Alfvén waves.** A plane wave with nonzero velocity or magnetic amplitude solves the
linearized ideal incompressible MHD amplitude equations exactly when `ω² = (k · v_A)²`. -/
theorem alfven_dispersion (μ₀ ρ₀ ω : ℝ) (B₀ k : EuclideanSpace ℝ (Fin 3))
    (hμ₀ : 0 < μ₀) (hρ₀ : 0 < ρ₀) :
    (∃ (δv δb : Fin 3 → ℂ) (δp : ℂ), (δv ≠ 0 ∨ δb ≠ 0) ∧ AlfvenMode μ₀ ρ₀ ω B₀ k δv δb δp) ↔
      ω ^ 2 = inner ℝ k (alfvenVelocity μ₀ ρ₀ B₀) ^ 2 := by
  sorry

/-- With `k ≠ 0`, every plane-wave solution has vanishing total-pressure perturbation. -/
theorem alfven_pressure_vanishes (μ₀ ρ₀ ω : ℝ) (B₀ k : EuclideanSpace ℝ (Fin 3))
    (δv δb : Fin 3 → ℂ) (δp : ℂ) (hk : k ≠ 0)
    (hMode : AlfvenMode μ₀ ρ₀ ω B₀ k δv δb δp) : δp = 0 := by
  sorry

/-- **Alfvén-wave polarization.** On the branch `ω = s (k · v_A)` with `s = ±1` and
`k · B₀ ≠ 0`, the total-pressure perturbation vanishes and `δb = −s √(μ₀ρ₀) δv`. -/
theorem alfven_polarization (μ₀ ρ₀ ω s : ℝ) (B₀ k : EuclideanSpace ℝ (Fin 3))
    (δv δb : Fin 3 → ℂ) (δp : ℂ) (hμ₀ : 0 < μ₀) (hρ₀ : 0 < ρ₀)
    (hs : s = 1 ∨ s = -1) (hkB : inner ℝ k B₀ ≠ 0)
    (hω : ω = s * inner ℝ k (alfvenVelocity μ₀ ρ₀ B₀))
    (hMode : AlfvenMode μ₀ ρ₀ ω B₀ k δv δb δp) :
    δp = 0 ∧ ∀ i, δb i = -((s * Real.sqrt (μ₀ * ρ₀) : ℝ) : ℂ) * δv i := by
  sorry

end Coelestis.Plasma
