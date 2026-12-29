import CoelestisStatements.ParticlePhysics.AxialAnomalyFujikawa
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# PP-10 · Local Abelian descent of the four-dimensional anomaly density

For a real `C²` Abelian potential in coordinates on `ℝ⁴`, the field
strength is its antisymmetric first derivative. Symmetry of the second
derivative gives the Abelian Bianchi identity. Taking the divergence of
the coordinate current from `A ∧ dA` then gives twice
`F₀₁F₂₃ − F₀₂F₁₃ + F₀₃F₁₂`. With the orientation and coefficient already
used by `wardDensityFour`, this identifies the classical background
density at each point, including nonconstant fields. It constructs a
Chern–Simons current, whose role is distinct from the quantum axial
current. The Fujikawa identity and local heat-kernel expansion remain
separate analytic inputs.
-/

set_option autoImplicit false
open scoped BigOperators Matrix

namespace Coelestis.ParticlePhysics

local notation "Point₄" => (Fin 4 → ℝ)

/-- Coordinate derivative along the indicated basis vector. -/
noncomputable def abjPartial (μ : Fin 4) (f : Point₄ → ℝ) (x : Point₄) : ℝ :=
  fderiv ℝ f x (Pi.single μ 1)

/-- The Abelian field strength of a smooth real potential. -/
noncomputable def abjAbelianField (A : Fin 4 → Point₄ → ℝ) (μ ν : Fin 4) (x : Point₄) : ℝ :=
  abjPartial μ (A ν) x - abjPartial ν (A μ) x

/-- The coordinate current dual to `A ∧ dA`, with positive coordinate orientation. -/
noncomputable def abjChernSimonsCurrent (A : Fin 4 → Point₄ → ℝ) (μ : Fin 4) (x : Point₄) : ℝ :=
  let F (i j : Fin 4) := abjAbelianField A i j x
  ![A 1 x * F 2 3 - A 2 x * F 1 3 + A 3 x * F 1 2,
    A 2 x * F 0 3 - A 0 x * F 2 3 - A 3 x * F 0 2,
    A 0 x * F 1 3 - A 1 x * F 0 3 + A 3 x * F 0 1,
    A 1 x * F 0 2 - A 0 x * F 1 2 - A 2 x * F 0 1] μ

/-- The Abelian Bianchi identity for the curl of a `C²` potential. -/
theorem abj_abelian_bianchi (A : Fin 4 → Point₄ → ℝ) (x : Point₄)
    (hSmooth : ∀ i, ContDiffAt ℝ 2 (A i) x) (μ ν ρ : Fin 4) :
    abjPartial μ (abjAbelianField A ν ρ) x - abjPartial ν (abjAbelianField A μ ρ) x +
      abjPartial ρ (abjAbelianField A μ ν) x = 0 := by
  sorry

/-- The classical divergence is the background term of the four-dimensional Ward density. -/
theorem abj_abelian_chern_simons_divergence (e : ℝ) (A : Fin 4 → Point₄ → ℝ) (x : Point₄)
    (hSmooth : ∀ i, ContDiffAt ℝ 2 (A i) x) :
    ((-(e ^ 2 / (4 * Real.pi ^ 2)) * ∑ μ, abjPartial μ (abjChernSimonsCurrent A μ) x : ℝ) : ℂ) =
      wardDensityFour e (fun μ ν => (abjAbelianField A μ ν x : ℂ)) := by
  sorry

end Coelestis.ParticlePhysics
