import CoelestisShared.Physlib.Relativity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Homotopy.Lifting

/-!
# PP-08 · Higgs mechanism: gauge-boson mass in the abelian Higgs model (statement)

**Theory.** In the abelian Higgs model a complex scalar `φ` of charge `e` couples to a `U(1)` gauge
potential `A_μ` through the covariant derivative `D_μ φ = ∂_μ φ − i e A_μ φ`, with Lagrangian
`|D φ|² − V(φ)` and potential `V(φ) = λ (|φ|² − v²/2)²`. For `λ > 0` the potential is smallest on
the circle `|φ|² = v²/2` (the vacuum). Writing the field in unitary gauge as `φ = (v + h)/√2` with a
real Higgs fluctuation `h`, the kinetic term becomes
`|D φ|² = ½ (∂h)·(∂h) + ½ e² (v + h)² A·A`. Its part quadratic in `A` at `h = 0` is
`½ (e v)² A·A`, a mass term for the gauge boson with `m_A = e v` (for `e, v > 0`; in general
`m_A² = (e v)²`). The potential becomes `V = λ v² h² + λ v h³ + λ h⁴/4`, so the term quadratic in
`h` is `½ m_h² h²` with `m_h² = 2 λ v²`, the second derivative of `V` at `h = 0`.
(Englert–Brout 1964; Higgs 1964; Guralnik–Hagen–Kibble 1964.)

**Setting.** Pointwise algebra at a single space-time point, `ħ = c = 1`. Space-time indices are
`Fin 1 ⊕ Fin 3` and the metric is physlib's `minkowskiMatrix` `η = diag(1, −1, −1, −1)`; with
these Cartesian components `η^{μν} = η_{μν}` numerically, and `a·b = Σ_{μν} η^{μν} a_μ b_ν`. The
field value `φ : ℂ`, its derivatives `∂_μ φ : ℂ` and the gauge potential `A_μ : ℝ` at the point
are given numbers; `|D φ|² := Σ_{μν} η^{μν} conj(D_μ φ) D_ν φ`. Unitary gauge is the explicit
choice `φ = (v + h)/√2` and `∂_μ φ = ∂_μ h / √2` with real `v`, `h`, `∂_μ h` (the chain rule for a
constant `v` is assumed, not derived). The gauge-boson mass is the identification of the
coefficient of the term quadratic in `A` at `h = 0` (proved unique); the Higgs mass is the
coefficient of `h²`, equivalently the second derivative of `h ↦ V((v + h)/√2)` at `0`. The
abelian potential is defined here on `ℂ` with Mathlib's `Complex.normSq`; physlib's
`StandardModel.HiggsField.Potential` is for the SU(2) doublet field on space-time and does not fit
a single complex scalar.

**Field-level additions (appended block below).** On space-time `ℝ^{1,3}` (fields are functions,
derivatives are Fréchet derivatives along the coordinate axes): a nowhere-zero `C^n` (`n ≥ 1`)
complex field has a global `C^n` polar form `φ = e^{iθ} ρ/√2`, and the gauge transformation
`φ ↦ e^{−iθ}φ`, `A_μ ↦ A_μ − ∂_μθ/e` brings it to unitary gauge `φ' = (v + h)/√2`, `h = ρ − v`,
leaving `|D φ|²` unchanged. With the Maxwell term `−¼ F_{μν}F^{μν}` added, the partial derivatives
of the Lagrangian density are `∂L/∂(∂_μA_ν) = −F^{μν}` and, in unitary gauge,
`∂L/∂A_ν = e²(v + h)² A^ν`, so the Euler–Lagrange equation of `A` is
`∂_μF^{μν} + e²(v + h)² A^ν = 0`; about the vacuum `h = 0` it is the Proca equation
`∂_μF^{μν} + m_A² A^ν = 0`, `m_A = |e v|` (Higgs 1964, eq. (4), there in the variable
`B_μ = A_μ − (eφ₀)⁻¹∂_μ(Δφ₁)`, the linearized unitary-gauge potential).

**Not covered here.** The Goldstone mode `θ` being "eaten" as the longitudinal polarization of
`A_μ` (counting of degrees of freedom), the Lorenz condition `∂_νA^ν = 0` and the wave equation
`(□ + m_A²)A^ν = 0` that follow from the Proca equation, the field equation of `h`, the
non-abelian case and electroweak theory (PP-09), and quantization or radiative corrections.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ParticlePhysics/AbelianHiggs.lean` under the same names.
-/

namespace Coelestis.ParticlePhysics

open scoped minkowskiMatrix

/-- Minkowski product `a·b = Σ_{μν} η^{μν} a_μ b_ν` of two real covectors, `η = diag(1,−1,−1,−1)`. -/
noncomputable def minkowskiDot (a b : Fin 1 ⊕ Fin 3 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, η μ ν * a μ * b ν

/-- The covariant derivative `D_μ φ = ∂_μ φ − i e A_μ φ` at a point, from the field value `φ`,
its derivatives `dφ μ = ∂_μ φ` and the real gauge potential `A μ`. -/
def covDeriv (e : ℝ) (φ : ℂ) (dφ : Fin 1 ⊕ Fin 3 → ℂ) (A : Fin 1 ⊕ Fin 3 → ℝ)
    (μ : Fin 1 ⊕ Fin 3) : ℂ :=
  dφ μ - Complex.I * e * A μ * φ

/-- The gauge-covariant kinetic term `|D φ|² = Σ_{μν} η^{μν} conj(D_μ φ) D_ν φ`. -/
noncomputable def kineticTerm (e : ℝ) (φ : ℂ) (dφ : Fin 1 ⊕ Fin 3 → ℂ)
    (A : Fin 1 ⊕ Fin 3 → ℝ) : ℂ :=
  ∑ μ, ∑ ν, (η μ ν : ℂ) * star (covDeriv e φ dφ A μ) * covDeriv e φ dφ A ν

/-- The unitary-gauge field value `φ = (v + h)/√2` (real). -/
noncomputable def unitaryField (v h : ℝ) : ℂ :=
  ((v + h) / Real.sqrt 2 : ℝ)

/-- Its derivatives `∂_μ φ = ∂_μ h / √2` for constant `v`, from the given derivatives `dh μ = ∂_μ h`. -/
noncomputable def unitaryFieldDeriv (dh : Fin 1 ⊕ Fin 3 → ℝ) (μ : Fin 1 ⊕ Fin 3) : ℂ :=
  (dh μ / Real.sqrt 2 : ℝ)

/-- The abelian Higgs potential `V(φ) = λ (|φ|² − v²/2)²`. -/
noncomputable def higgsPotential (lam v : ℝ) (φ : ℂ) : ℝ :=
  lam * (Complex.normSq φ - v ^ 2 / 2) ^ 2

/-- The gauge-boson mass `m_A = |e v|` (equal to `e v` for `e, v ≥ 0`). -/
noncomputable def gaugeBosonMass (e v : ℝ) : ℝ :=
  |e * v|

/-- The squared Higgs mass `m_h² = 2 λ v²`. -/
def higgsMassSq (lam v : ℝ) : ℝ :=
  2 * lam * v ^ 2

/-- **Kinetic term in unitary gauge.** For `φ = (v + h)/√2`,
`|D φ|² = ½ (∂h)·(∂h) + ½ e² (v + h)² A·A`. -/
theorem kineticTerm_unitary (e v h : ℝ) (dh A : Fin 1 ⊕ Fin 3 → ℝ) :
    kineticTerm e (unitaryField v h) (unitaryFieldDeriv dh) A =
      ((1 / 2 * minkowskiDot dh dh + 1 / 2 * e ^ 2 * (v + h) ^ 2 * minkowskiDot A A : ℝ) : ℂ) := by
  sorry

/-- **Expansion with the gauge-boson mass term.** In unitary gauge
`|D φ|² = ½ (∂h)² + ½ m_A² A·A + e² v h A·A + ½ e² h² A·A` with `m_A = |e v|`: the term quadratic in
`A` and free of `h` is the mass term `½ m_A² A·A`, the others are `hAA` and `hhAA` couplings. -/
theorem kineticTerm_unitary_massTerm (e v h : ℝ) (dh A : Fin 1 ⊕ Fin 3 → ℝ) :
    kineticTerm e (unitaryField v h) (unitaryFieldDeriv dh) A =
      ((1 / 2 * minkowskiDot dh dh + 1 / 2 * gaugeBosonMass e v ^ 2 * minkowskiDot A A
        + e ^ 2 * v * h * minkowskiDot A A + 1 / 2 * e ^ 2 * h ^ 2 * minkowskiDot A A : ℝ) : ℂ) := by
  sorry

/-- **Identification of the gauge-boson mass.** At the vacuum (`h = 0`, `∂h = 0`) the kinetic term
is of the form `½ M² A·A` for every gauge potential `A` exactly when `M² = (e v)²`; so the
coefficient is unique and `m_A = |e v|` (`= e v` for `e, v ≥ 0`). -/
theorem gaugeBosonMass_sq_iff (e v M2 : ℝ) :
    (∀ A : Fin 1 ⊕ Fin 3 → ℝ,
        kineticTerm e (unitaryField v 0) (unitaryFieldDeriv 0) A =
          ((1 / 2 * M2 * minkowskiDot A A : ℝ) : ℂ)) ↔
      M2 = (e * v) ^ 2 := by
  sorry

/-- `m_A² = (e v)²`. -/
theorem gaugeBosonMass_sq (e v : ℝ) : gaugeBosonMass e v ^ 2 = (e * v) ^ 2 := by
  sorry

/-- For `e, v ≥ 0` the gauge-boson mass is `m_A = e v`. -/
theorem gaugeBosonMass_of_nonneg {e v : ℝ} (he : 0 ≤ e) (hv : 0 ≤ v) :
    gaugeBosonMass e v = e * v := by
  sorry

/-- **Potential in unitary gauge.** `V((v + h)/√2) = λ v² h² + λ v h³ + λ h⁴/4
= ½ m_h² h² + λ v h³ + λ h⁴/4` with `m_h² = 2 λ v²`. -/
theorem higgsPotential_unitary (lam v h : ℝ) :
    higgsPotential lam v (unitaryField v h) = lam * v ^ 2 * h ^ 2 + lam * v * h ^ 3 + lam * h ^ 4 / 4 ∧
      higgsPotential lam v (unitaryField v h) =
        1 / 2 * higgsMassSq lam v * h ^ 2 + lam * v * h ^ 3 + lam * h ^ 4 / 4 := by
  sorry

/-- **Vacuum.** For `λ > 0`, `φ` minimizes the potential over all field values exactly when
`|φ|² = v²/2`; the minimum value is `0`. -/
theorem higgsPotential_isMinOn_iff {lam : ℝ} (hLam : 0 < lam) (v : ℝ) (φ : ℂ) :
    IsMinOn (higgsPotential lam v) Set.univ φ ↔ Complex.normSq φ = v ^ 2 / 2 := by
  sorry

/-- The unitary-gauge vacuum `h = 0` lies on the vacuum circle: `|(v + 0)/√2|² = v²/2`. -/
theorem normSq_unitaryField_zero (v : ℝ) :
    Complex.normSq (unitaryField v 0) = v ^ 2 / 2 := by
  sorry

/-- **Higgs mass.** Along the unitary-gauge direction `h ↦ V((v + h)/√2)` the first derivative
vanishes at `h = 0` and the second derivative there is `m_h² = 2 λ v²`. -/
theorem higgsPotential_deriv_at_vacuum (lam v : ℝ) :
    deriv (fun h => higgsPotential lam v (unitaryField v h)) 0 = 0 ∧
      deriv (deriv (fun h => higgsPotential lam v (unitaryField v h))) 0 = higgsMassSq lam v := by
  sorry

-- ==== appended: R-PP08 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- Partial derivative `∂_μ f (x)` of a differentiable field on space-time `ℝ^{1,3}` (Cartesian
coordinates `x^μ`, components indexed by `Fin 1 ⊕ Fin 3`). -/
noncomputable def spacetimePartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin 1 ⊕ Fin 3 → ℝ) → F) (x : Fin 1 ⊕ Fin 3 → ℝ) (μ : Fin 1 ⊕ Fin 3) : F :=
  fderiv ℝ f x (Pi.single μ 1)

/-- Field strength `F_{μν} = ∂_μ A_ν − ∂_ν A_μ` from the derivatives `dA μ ν = ∂_μ A_ν`. -/
def fieldStrength (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  dA μ ν - dA ν μ

/-- Field strength with raised indices `F^{μν} = η^{μα} η^{νβ} F_{αβ}`. -/
noncomputable def raisedFieldStrength (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  ∑ α, ∑ β, η μ α * η ν β * fieldStrength dA α β

/-- Gauge potential with raised index `A^ν = η^{νβ} A_β`. -/
noncomputable def raiseIndex (A : Fin 1 ⊕ Fin 3 → ℝ) (ν : Fin 1 ⊕ Fin 3) : ℝ :=
  ∑ β, η ν β * A β

/-- The Maxwell term `−¼ F_{μν} F^{μν}`. -/
noncomputable def maxwellTerm (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) : ℝ :=
  -(1 / 4) * ∑ μ, ∑ ν, fieldStrength dA μ ν * raisedFieldStrength dA μ ν

/-- The abelian Higgs Lagrangian density `−¼ F_{μν}F^{μν} + |D φ|² − V(φ)` as a function of the
values of `φ`, `∂_μ φ`, `A_μ` and `∂_μ A_ν` at a point. -/
noncomputable def abelianHiggsLagrangian (e lam v : ℝ) (φ : ℂ) (dφ : Fin 1 ⊕ Fin 3 → ℂ)
    (A : Fin 1 ⊕ Fin 3 → ℝ) (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) : ℝ :=
  maxwellTerm dA + (kineticTerm e φ dφ A).re - higgsPotential lam v φ

/-- `∂L/∂A_ν`: partial derivative of the Lagrangian density in the value `A_ν`. -/
noncomputable def lagrangianPartialA (e lam v : ℝ) (φ : ℂ) (dφ : Fin 1 ⊕ Fin 3 → ℂ)
    (A : Fin 1 ⊕ Fin 3 → ℝ) (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) (ν : Fin 1 ⊕ Fin 3) : ℝ :=
  deriv (fun s => abelianHiggsLagrangian e lam v φ dφ (Function.update A ν s) dA) (A ν)

/-- `∂L/∂(∂_μ A_ν)`: partial derivative of the Lagrangian density in the value `∂_μ A_ν`. -/
noncomputable def lagrangianPartialDA (e lam v : ℝ) (φ : ℂ) (dφ : Fin 1 ⊕ Fin 3 → ℂ)
    (A : Fin 1 ⊕ Fin 3 → ℝ) (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  deriv (fun s => abelianHiggsLagrangian e lam v φ dφ A
    (Function.update dA μ (Function.update (dA μ) ν s))) (dA μ ν)

/-- The space-time derivative field `x ↦ (∂_μ A_ν)(x)` of a gauge potential. -/
noncomputable def gaugeGradient (A : (Fin 1 ⊕ Fin 3 → ℝ) → Fin 1 ⊕ Fin 3 → ℝ)
    (x : Fin 1 ⊕ Fin 3 → ℝ) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  spacetimePartial (fun y => A y ν) x μ

/-- The Euler–Lagrange equation for `A_ν` of the abelian Higgs model in unitary gauge,
`∂_μ (∂L/∂(∂_μ A_ν)) = ∂L/∂A_ν`, for a real Higgs field `h` (`φ = (v + h)/√2`) and a gauge
potential `A` on space-time. -/
def gaugeFieldEulerLagrange (e lam v : ℝ) (h : (Fin 1 ⊕ Fin 3 → ℝ) → ℝ)
    (A : (Fin 1 ⊕ Fin 3 → ℝ) → Fin 1 ⊕ Fin 3 → ℝ) : Prop :=
  ∀ x ν, ∑ μ, spacetimePartial (fun y => lagrangianPartialDA e lam v (unitaryField v (h y))
      (unitaryFieldDeriv (spacetimePartial h y)) (A y) (gaugeGradient A y) μ ν) x μ =
    lagrangianPartialA e lam v (unitaryField v (h x)) (unitaryFieldDeriv (spacetimePartial h x))
      (A x) (gaugeGradient A x) ν

/-- The Proca equation `∂_μ F^{μν} + m² A^ν = 0` for a vector field of mass `m`. -/
def procaEquation (m : ℝ) (A : (Fin 1 ⊕ Fin 3 → ℝ) → Fin 1 ⊕ Fin 3 → ℝ) : Prop :=
  ∀ x ν, ∑ μ, spacetimePartial (fun y => raisedFieldStrength (gaugeGradient A y) μ ν) x μ +
    m ^ 2 * raiseIndex (A x) ν = 0

/-! ### Gauge covariance and the unitary gauge -/

/-- **Gauge covariance of `|D φ|²`.** Under `φ = e^{iθ} ψ` (so `∂_μ φ = e^{iθ}(∂_μ ψ + i ∂_μθ ψ)`)
the kinetic term of `φ` with potential `A` equals that of `ψ` with `A_μ − ∂_μ θ / e`. -/
theorem kineticTerm_gauge {e : ℝ} (he : e ≠ 0) (θ : ℝ) (dθ : Fin 1 ⊕ Fin 3 → ℝ) (ψ : ℂ)
    (dψ : Fin 1 ⊕ Fin 3 → ℂ) (A : Fin 1 ⊕ Fin 3 → ℝ) :
    kineticTerm e (Complex.exp (θ * Complex.I) * ψ)
        (fun μ => Complex.exp (θ * Complex.I) * (dψ μ + Complex.I * dθ μ * ψ)) A =
      kineticTerm e ψ dψ (fun μ => A μ - dθ μ / e) := by
  sorry

/-- **Existence of the unitary gauge.** A nowhere-zero `C^n` (`n ≥ 1`) complex field on space-time
has a global smooth polar form `φ = e^{iθ} ρ/√2` with `C^n` real `ρ > 0` and `θ`. The gauge
transformation `φ ↦ e^{−iθ} φ`, `A_μ ↦ A_μ − ∂_μθ/e` brings it to unitary gauge
`φ' = (v + h)/√2` with `h = ρ − v`, and leaves `|D φ|²` unchanged. -/
theorem exists_unitaryGauge {n : WithTop ℕ∞} (hn : n ≠ 0) {e : ℝ} (he : e ≠ 0) (v : ℝ)
    {φ : (Fin 1 ⊕ Fin 3 → ℝ) → ℂ} (hφ : ContDiff ℝ n φ) (hφ0 : ∀ x, φ x ≠ 0)
    (A : (Fin 1 ⊕ Fin 3 → ℝ) → Fin 1 ⊕ Fin 3 → ℝ) :
    ∃ ρ θ : (Fin 1 ⊕ Fin 3 → ℝ) → ℝ, ContDiff ℝ n ρ ∧ ContDiff ℝ n θ ∧ (∀ x, 0 < ρ x) ∧
      (∀ x, φ x = Complex.exp (θ x * Complex.I) * unitaryField v (ρ x - v)) ∧
      ∀ x, kineticTerm e (φ x) (spacetimePartial φ x) (A x) =
        kineticTerm e (unitaryField v (ρ x - v)) (unitaryFieldDeriv (spacetimePartial ρ x))
          (fun μ => A x μ - spacetimePartial θ x μ / e) := by
  sorry

/-- **Kinetic term of a nowhere-zero field in unitary gauge.** With `ρ`, `θ` from
`exists_unitaryGauge`, `h = ρ − v` and `A'_μ = A_μ − ∂_μθ/e`,
`|D φ|² = ½ (∂h)·(∂h) + ½ e² (v + h)² A'·A'`. -/
theorem kineticTerm_eq_unitary_of_ne_zero {n : WithTop ℕ∞} (hn : n ≠ 0) {e : ℝ} (he : e ≠ 0)
    (v : ℝ) {φ : (Fin 1 ⊕ Fin 3 → ℝ) → ℂ} (hφ : ContDiff ℝ n φ) (hφ0 : ∀ x, φ x ≠ 0)
    (A : (Fin 1 ⊕ Fin 3 → ℝ) → Fin 1 ⊕ Fin 3 → ℝ) :
    ∃ h θ : (Fin 1 ⊕ Fin 3 → ℝ) → ℝ, ContDiff ℝ n h ∧ ContDiff ℝ n θ ∧
      (∀ x, φ x = Complex.exp (θ x * Complex.I) * unitaryField v (h x)) ∧
      ∀ x, kineticTerm e (φ x) (spacetimePartial φ x) (A x) =
        ((1 / 2 * minkowskiDot (spacetimePartial h x) (spacetimePartial h x) +
          1 / 2 * e ^ 2 * (v + h x) ^ 2 * minkowskiDot (fun μ => A x μ - spacetimePartial θ x μ / e)
            (fun μ => A x μ - spacetimePartial θ x μ / e) : ℝ) : ℂ) := by
  sorry

/-! ### The gauge-field equation and the Proca equation -/

/-- **Canonical momentum of the gauge field.** `∂L/∂(∂_μ A_ν) = −F^{μν}` (only the Maxwell term
depends on `∂A`). -/
theorem lagrangianPartialDA_eq (e lam v : ℝ) (φ : ℂ) (dφ : Fin 1 ⊕ Fin 3 → ℂ)
    (A : Fin 1 ⊕ Fin 3 → ℝ) (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) (μ ν : Fin 1 ⊕ Fin 3) :
    lagrangianPartialDA e lam v φ dφ A dA μ ν = -raisedFieldStrength dA μ ν := by
  sorry

/-- **Current of the Higgs field in unitary gauge.** `∂L/∂A_ν = e² (v + h)² A^ν`; at the vacuum
`h = 0` this is `m_A² A^ν` with `m_A = |e v|`. -/
theorem lagrangianPartialA_unitary (e lam v h : ℝ) (dh A : Fin 1 ⊕ Fin 3 → ℝ)
    (dA : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) (ν : Fin 1 ⊕ Fin 3) :
    lagrangianPartialA e lam v (unitaryField v h) (unitaryFieldDeriv dh) A dA ν =
      e ^ 2 * (v + h) ^ 2 * raiseIndex A ν := by
  sorry

/-- **Field equation of the gauge field.** In unitary gauge the Euler–Lagrange equation for `A_ν`
is `∂_μ F^{μν} + e² (v + h)² A^ν = 0`. -/
theorem gaugeFieldEulerLagrange_iff (e lam v : ℝ) (h : (Fin 1 ⊕ Fin 3 → ℝ) → ℝ)
    (A : (Fin 1 ⊕ Fin 3 → ℝ) → Fin 1 ⊕ Fin 3 → ℝ) :
    gaugeFieldEulerLagrange e lam v h A ↔
      ∀ x ν, ∑ μ, spacetimePartial (fun y => raisedFieldStrength (gaugeGradient A y) μ ν) x μ +
        e ^ 2 * (v + h x) ^ 2 * raiseIndex (A x) ν = 0 := by
  sorry

/-- **Proca equation at the vacuum.** About the vacuum `h = 0` the gauge-field equation of the
abelian Higgs model is the Proca equation `∂_μ F^{μν} + m_A² A^ν = 0` with `m_A = |e v|`. -/
theorem gaugeFieldEulerLagrange_vacuum_iff_proca (e lam v : ℝ)
    (A : (Fin 1 ⊕ Fin 3 → ℝ) → Fin 1 ⊕ Fin 3 → ℝ) :
    gaugeFieldEulerLagrange e lam v (fun _ => 0) A ↔ procaEquation (gaugeBosonMass e v) A := by
  sorry

end Coelestis.ParticlePhysics
