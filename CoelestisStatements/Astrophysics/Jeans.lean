import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

/-!
# AC-02 · Jeans instability criterion for a self-gravitating gas

**Physical model.** An isothermal self-gravitating gas with sound speed `cs`
(pressure `p = cs² ρ`), gravitational constant `G`, density `ρ`, velocity `v` and
Newtonian potential `Φ` obeys continuity `∂ₜρ + ∇·(ρv) = 0`, Euler
`∂ₜv + (v·∇)v = −cs² ∇ρ/ρ − ∇Φ` and Poisson `∇²Φ = 4πGρ`.

**Jeans swindle (explicit modelling choice).** We linearize about a uniform static
state `ρ = ρ₀ > 0`, `v = 0`, with no background gravitational force (`∇Φ₀ = 0`).
Such a state is not a solution of Poisson's equation (`∇²Φ₀ = 0 ≠ 4πGρ₀`); as in Jeans'
treatment, the unperturbed potential is ignored and only the perturbation `Φ₁` is kept
in Poisson's equation. This is the stated model, not a derived fact. Writing
`ρ = ρ₀ + ρ₁`, `v = v₁`, `Φ = Φ₀ + Φ₁` and dropping products of perturbations gives the
**linearized equations**, taken here as the model (`LinearizedJeansPDE`):

* `∂ₜρ₁ + ρ₀ ∇·v₁ = 0`,
* `∂ₜv₁ + (cs²/ρ₀) ∇ρ₁ + ∇Φ₁ = 0`,
* `∇²Φ₁ = 4πG ρ₁`.

Fields are complex-valued on `ℝ × ℝ³`; derivatives are ordinary derivatives in time
and partial derivatives along the coordinate axes of `EuclideanSpace ℝ (Fin 3)`.
Since the coefficients are real, physical (real) solutions are the real parts; that
step is standard and not formalized.

**Plane waves.** For `ρ₁ = δ e^{i(k·x − ωt)}`, `v₁ = u e^{i(k·x − ωt)}`,
`Φ₁ = φ e^{i(k·x − ωt)}` (real wave vector `k`, complex frequency `ω`) the equations
reduce to the amplitude equations `IsJeansMode`:
`−iωδ + iρ₀ k·u = 0`, `−iωu + ik(cs²δ/ρ₀ + φ) = 0`, `−|k|²φ = 4πGδ`.

**Results.**
* AC-02.1 `jeans_dispersion_iff`: for `k ≠ 0`, a mode with a nonzero density
  amplitude exists iff `ω² = cs²|k|² − 4πGρ₀` (the Jeans dispersion relation).
* AC-02.2 `planeWave_linearizedJeansPDE_iff`: for `rho0 > 0`, plane waves solve the linearized PDEs iff
  their amplitudes solve the amplitude equations. AC-02.3 `jeans_dispersion_of_planeWave`:
  hence a plane-wave PDE solution with `δ ≠ 0` obeys the dispersion relation.
* AC-02.4 `jeans_oscillatory_iff`: with `k_J = √(4πGρ₀)/cs`, any root `ω` of the
  dispersion relation at wavenumber `k ≥ 0` is real iff `k ≥ k_J`.
* AC-02.5 `jeansDispersion_neg_iff`: `D(k) < 0` iff `k < k_J`; a mode has `ω² = D(k)`. AC-02.6 `jeans_growing_mode`: then
  the roots are exactly `ω = ±iγ`, `γ = √(4πGρ₀ − cs²k²) > 0`, and the mode with
  `ω = iγ` has modulus `|A| e^{γt}` (exponential growth).
* AC-02.7 `jeansLength_eq`: `λ_J = 2π/k_J = cs √(π/(Gρ₀))`.
* AC-02.8 `jeansMass_eq`: with the convention `M_J = (4π/3) ρ₀ (λ_J/2)³` (mass of a sphere
  of diameter `λ_J`), `M_J = π^{5/2} cs³ / (6 G^{3/2} ρ₀^{1/2})`. Other conventions
  (e.g. `ρ₀ λ_J³`, or radius `λ_J`) differ by numerical factors.

**Not covered.** Jeans' original spherical-nebula analysis, a background in
genuine equilibrium (no swindle), rotation, magnetic fields, non-isothermal
equations of state, expanding (cosmological) backgrounds, nonlinear evolution,
and general (non-plane-wave) solutions of the linearized PDEs.

Units: SI, `cs` in m/s, `ρ₀` in kg/m³, `G` in m³ kg⁻¹ s⁻², `k` in m⁻¹, `ω` in s⁻¹.
-/

namespace Coelestis.Astrophysics

open Complex
open scoped RealInnerProductSpace

/-- Dot product `k · u` of a real wave vector with a complex vector amplitude. -/
noncomputable def waveDot (k : EuclideanSpace ℝ (Fin 3)) (u : Fin 3 → ℂ) : ℂ :=
  ∑ j, (k j : ℂ) * u j

/-- Linearized Jeans equations for plane-wave amplitudes: density amplitude `δ`,
velocity amplitude `u`, potential amplitude `φ`, wave vector `k`, frequency `ω`
(the substitutions `∂ₜ ↦ −iω`, `∇ ↦ ik`). -/
def IsJeansMode (ρ₀ cs G : ℝ) (k : EuclideanSpace ℝ (Fin 3)) (ω δ φ : ℂ)
    (u : Fin 3 → ℂ) : Prop :=
  (-I * ω * δ + I * (ρ₀ : ℂ) * waveDot k u = 0) ∧
  (∀ j, -I * ω * u j + I * (k j : ℂ) * ((cs : ℂ) ^ 2 / ρ₀ * δ + φ) = 0) ∧
  (-((‖k‖ : ℂ) ^ 2) * φ = 4 * Real.pi * G * δ)

/-- Right-hand side of the Jeans dispersion relation, `cs² k² − 4πGρ₀`. -/
noncomputable def jeansDispersion (cs G ρ₀ k : ℝ) : ℝ :=
  cs ^ 2 * k ^ 2 - 4 * Real.pi * G * ρ₀

/-- Jeans wavenumber `k_J = √(4πGρ₀)/cs`. -/
noncomputable def jeansWavenumber (cs G ρ₀ : ℝ) : ℝ :=
  Real.sqrt (4 * Real.pi * G * ρ₀) / cs

/-- Jeans length `λ_J = 2π/k_J`. -/
noncomputable def jeansLength (cs G ρ₀ : ℝ) : ℝ :=
  2 * Real.pi / jeansWavenumber cs G ρ₀

/-- Jeans mass, convention: mass of a uniform sphere of diameter `λ_J`,
`M_J = (4π/3) ρ₀ (λ_J/2)³`. -/
noncomputable def jeansMass (cs G ρ₀ : ℝ) : ℝ :=
  4 * Real.pi / 3 * ρ₀ * (jeansLength cs G ρ₀ / 2) ^ 3

/-- Partial derivative along the `j`-th coordinate axis. -/
noncomputable def partialDeriv (j : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  deriv (fun s : ℝ => f (x + s • EuclideanSpace.single j (1 : ℝ))) 0

/-- Time derivative of a field on `ℝ × ℝ³`. -/
noncomputable def timeDeriv (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  deriv (fun s : ℝ => f s x) t

/-- The linearized isothermal self-gravitating gas equations about the uniform
static state `ρ₀` under the Jeans swindle: perturbations `ρ₁`, `v₁` (components
`v₁ j`) and `Φ₁`. -/
def LinearizedJeansPDE (ρ₀ cs G : ℝ) (ρ₁ Φ₁ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ)
    (v₁ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  ∀ t x,
    (timeDeriv ρ₁ t x + (ρ₀ : ℂ) * ∑ j, partialDeriv j (v₁ j t) x = 0) ∧
    (∀ j, timeDeriv (v₁ j) t x + (cs : ℂ) ^ 2 / ρ₀ * partialDeriv j (ρ₁ t) x
        + partialDeriv j (Φ₁ t) x = 0) ∧
    (∑ j, partialDeriv j (partialDeriv j (Φ₁ t)) x = 4 * Real.pi * G * ρ₁ t x)

/-- Plane wave `A e^{i(k·x − ωt)}`. -/
noncomputable def planeWave (k : EuclideanSpace ℝ (Fin 3)) (ω A : ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  A * Complex.exp (I * (((⟪k, x⟫ : ℝ) : ℂ) - ω * t))

/-- AC-02.1: Jeans dispersion relation from the linearized amplitude equations.
For a nonzero wave vector, a mode with nonzero density amplitude exists iff
`ω² = cs²|k|² − 4πGρ₀`. -/
theorem jeans_dispersion_iff {ρ₀ cs G : ℝ} (hρ₀ : 0 < ρ₀)
    {k : EuclideanSpace ℝ (Fin 3)} (hk : k ≠ 0) (ω : ℂ) :
    (∃ δ φ : ℂ, ∃ u : Fin 3 → ℂ, δ ≠ 0 ∧ IsJeansMode ρ₀ cs G k ω δ φ u) ↔
      ω ^ 2 = (jeansDispersion cs G ρ₀ ‖k‖ : ℂ) := by
  sorry

/-- AC-02.2: a plane wave solves the linearized PDEs iff its amplitudes solve the
amplitude equations. -/
theorem planeWave_linearizedJeansPDE_iff {ρ₀ cs G : ℝ} (hρ₀ : 0 < ρ₀)
    (k : EuclideanSpace ℝ (Fin 3)) (ω δ φ : ℂ) (u : Fin 3 → ℂ) :
    LinearizedJeansPDE ρ₀ cs G (planeWave k ω δ) (planeWave k ω φ)
        (fun j => planeWave k ω (u j)) ↔
      IsJeansMode ρ₀ cs G k ω δ φ u := by
  sorry

/-- AC-02.3: Jeans dispersion relation from the linearized PDEs: a plane-wave
solution with nonzero density amplitude obeys `ω² = cs²|k|² − 4πGρ₀`. -/
theorem jeans_dispersion_of_planeWave {ρ₀ cs G : ℝ} (hρ₀ : 0 < ρ₀)
    (k : EuclideanSpace ℝ (Fin 3)) (ω δ φ : ℂ) (u : Fin 3 → ℂ) (hδ : δ ≠ 0)
    (hpde : LinearizedJeansPDE ρ₀ cs G (planeWave k ω δ) (planeWave k ω φ)
        (fun j => planeWave k ω (u j))) :
    ω ^ 2 = (jeansDispersion cs G ρ₀ ‖k‖ : ℂ) := by
  sorry

/-- AC-02.4: a root of the dispersion relation at wavenumber `k ≥ 0` is real
(oscillatory mode) iff `k ≥ k_J`. -/
theorem jeans_oscillatory_iff {cs G ρ₀ k : ℝ} (hcs : 0 < cs) (hG : 0 < G) (hρ₀ : 0 < ρ₀)
    (hk : 0 ≤ k) {ω : ℂ} (hω : ω ^ 2 = (jeansDispersion cs G ρ₀ k : ℂ)) :
    ω.im = 0 ↔ jeansWavenumber cs G ρ₀ ≤ k := by
  sorry

/-- AC-02.5: `D(k) < 0` iff `k < k_J`; modes have `ω² = D(k)`. -/
theorem jeansDispersion_neg_iff {cs G ρ₀ k : ℝ} (hcs : 0 < cs) (hG : 0 < G)
    (hρ₀ : 0 < ρ₀) (hk : 0 ≤ k) :
    jeansDispersion cs G ρ₀ k < 0 ↔ k < jeansWavenumber cs G ρ₀ := by
  sorry

/-- AC-02.6: below the Jeans wavenumber the roots are exactly `±iγ` with
`γ = √(4πGρ₀ − cs²k²) > 0`, and the mode with `ω = iγ` grows like `e^{γt}`. -/
theorem jeans_growing_mode {cs G ρ₀ k : ℝ} (hcs : 0 < cs) (hG : 0 < G) (hρ₀ : 0 < ρ₀)
    (hk : 0 ≤ k) (hkJ : k < jeansWavenumber cs G ρ₀) :
    let γ := Real.sqrt (4 * Real.pi * G * ρ₀ - cs ^ 2 * k ^ 2)
    0 < γ ∧ (I * γ) ^ 2 = (jeansDispersion cs G ρ₀ k : ℂ) ∧
      (∀ ω : ℂ, ω ^ 2 = (jeansDispersion cs G ρ₀ k : ℂ) → ω = I * γ ∨ ω = -(I * γ)) ∧
      ∀ (kv : EuclideanSpace ℝ (Fin 3)) (A : ℂ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        ‖planeWave kv (I * γ) A t x‖ = ‖A‖ * Real.exp (γ * t) := by
  sorry

/-- AC-02.7: Jeans length `λ_J = 2π/k_J = cs √(π/(Gρ₀))`. -/
theorem jeansLength_eq {cs G ρ₀ : ℝ} (_hcs : 0 < cs) (hG : 0 < G) (hρ₀ : 0 < ρ₀) :
    jeansLength cs G ρ₀ = cs * Real.sqrt (Real.pi / (G * ρ₀)) := by
  sorry

/-- AC-02.8: Jeans mass with the convention `M_J = (4π/3) ρ₀ (λ_J/2)³`:
`M_J = π^{5/2} cs³ / (6 G^{3/2} ρ₀^{1/2})`. -/
theorem jeansMass_eq {cs G ρ₀ : ℝ} (hcs : 0 < cs) (hG : 0 < G) (hρ₀ : 0 < ρ₀) :
    jeansMass cs G ρ₀ =
      Real.pi ^ 2 * Real.sqrt Real.pi * cs ^ 3 /
        (6 * G * Real.sqrt G * Real.sqrt ρ₀) := by
  sorry

end Coelestis.Astrophysics
