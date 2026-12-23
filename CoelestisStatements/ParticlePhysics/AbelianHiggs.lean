import CoelestisShared.Physlib.Relativity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Complex.Basic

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

**Not covered here.** The gauge transformation that brings a general `φ = ρ e^{iθ}/√2` to
unitary gauge (and the existence of that gauge where `φ ≠ 0`), the Goldstone mode `θ` being
"eaten" as the longitudinal polarization of `A_μ`, the Maxwell term and the field equations,
fields as functions on space-time (derivatives are given numbers), the non-abelian case and
electroweak theory (PP-09), and quantization or radiative corrections.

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

end Coelestis.ParticlePhysics
