import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.UnitaryGroup
import Physlib.Mathematics.Groups.SO3.Basic
import CoelestisStatements.VibrationRotation.EckartConditions

/- Narrow Physlib dependency: no existing CoelestisShared.Physlib wrapper exports Physlib.Mathematics.Groups.SO3.Basic. -/
/-!
# Rigid-body axes: Euler's rotation axis, principal axes and the parallel-axis theorem

Three kinematic facts about rigid bodies in three-dimensional Euclidean space, each stated for
real `3 × 3` matrices and column vectors `Fin 3 → ℝ`.

1. **Euler's rotation theorem (axis part).** Every proper rotation `R ∈ SO(3)` (Mathlib's
   `Matrix.specialOrthogonalGroup (Fin 3) ℝ`) fixes a unit vector `v`, and it maps the plane
   orthogonal to `v` into itself. The fixed vector is taken from the vendored physlib lemma
   `GroupTheory.SO3.exists_stationary_vec` (physlib 7d983883, Apache-2.0), reached through the
   bridge `⟨R, det R = 1, R Rᵀ = 1⟩ : GroupTheory.SO3`.
2. **Principal axes.** A symmetric real matrix, in particular any inertia tensor, has an
   orthonormal eigenbasis with real eigenvalues (Mathlib's spectral theorem
   `Matrix.IsHermitian.eigenvectorBasis`). For the inertia tensor of finitely many point masses
   with nonnegative masses the principal moments are nonnegative.
3. **Parallel-axis theorem (Huygens–Steiner), finite point masses.** For masses `m α` at
   positions `r α` with total mass `M = Σ m α ≠ 0`, the inertia tensor about a point `p`,
   `I_p = Σ m α (|r α − p|² 𝟙 − (r α − p)(r α − p)ᵀ)`, satisfies
   `I_p = I_cm + M (|c|² 𝟙 − c cᵀ)` with `c = R_cm − p`. The centre of mass and the vanishing
   mass-weighted first moment `Σ m α (r α − R_cm) = 0` are reused from VR-02
   (`Coelestis.VibrationRotation.centreOfMass`, `sum_mass_smul_sub_centreOfMass`).

Setting and assumptions: finite-dimensional, real, three spatial dimensions; `N` point masses.
Masses may be any reals for the tensor identities; the parallel-axis theorem needs `M ≠ 0`
(hypothesis `hMass`), and nonnegative principal moments need `0 ≤ m α` (hypothesis `hNonneg`).
Rotations are hypotheses `R ∈ SO(3)`.

Version: point-mass (discrete) inertia tensor. The continuum version for a body given as a
linear functional on smooth functions is proved upstream in physlib
`Physlib/ClassicalMechanics/RigidBody/Basic.lean` (not vendored here).

Proof sketch.
* Axis: physlib proves `det (A − 1) = 0` for `A ∈ SO(3)` and normalises a `1`-eigenvector; the
  bridge reads its `EuclideanSpace` statement back as `R *ᵥ v = v` and `v ⬝ᵥ v = 1`.
  Plane invariance: `(R w) ⬝ v = (R w) ⬝ (R v) = w ⬝ (Rᵀ R v) = w ⬝ v`.
* Principal axes: symmetric real ⇒ Hermitian, then the spectral theorem. Nonnegativity:
  `vᵀ I v = Σ m α (|d α|² |v|² − (d α ⬝ v)²) ≥ 0` by Cauchy–Schwarz in `ℝ³`, evaluated on a
  unit eigenvector.
* Parallel axis: write `r α − p = (r α − R_cm) + c`; entrywise, the cross terms are linear in
  `m α (r α − R_cm)` and their sum over `α` vanishes.

Not covered: uniqueness of the axis (the fixed space of `R ≠ 1` is one-dimensional), the
rotation angle and the Rodrigues form of `R`; positivity (rather than nonnegativity) of the
moments, the triangle inequalities between principal moments and degenerate (collinear) bodies;
continuous mass distributions; the dynamics of CM-02 itself.

Catalogue id: CM-64 (extension of CM-02). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix

/-! ### Euler's rotation axis -/

/-- **Euler's rotation theorem (existence of the axis).** Every proper rotation of `ℝ³` fixes a
unit vector. -/
theorem rotation_exists_unit_axis (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hRot : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ R *ᵥ v = v := by
  sorry

/-- A rotation maps the plane orthogonal to a fixed vector into itself. -/
theorem rotation_preserves_axis_plane (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hRot : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v w : Fin 3 → ℝ)
    (hFix : R *ᵥ v = v) (hPerp : w ⬝ᵥ v = 0) : (R *ᵥ w) ⬝ᵥ v = 0 := by
  sorry

/-! ### Principal axes -/

/-- **Principal axes.** A symmetric real `3 × 3` matrix has an orthonormal basis of
eigenvectors with real eigenvalues (the principal moments). -/
theorem inertia_principal_axes (I : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : I.IsSymm) :
    ∃ (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (μ : Fin 3 → ℝ),
      ∀ i, I *ᵥ ⇑(b i) = μ i • ⇑(b i) := by
  sorry

/-- Inertia tensor about the point `p` of point masses `m α` at positions `r α`:
`I_p = Σ_α m_α (|r_α − p|² 𝟙 − (r_α − p)(r_α − p)ᵀ)`. -/
noncomputable def inertiaAbout {N : ℕ} (m : Fin N → ℝ) (r : Fin N → Fin 3 → ℝ)
    (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ α, m α • (((r α - p) ⬝ᵥ (r α - p)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    - vecMulVec (r α - p) (r α - p))

/-- The point-mass inertia tensor is symmetric. -/
theorem inertiaAbout_isSymm {N : ℕ} (m : Fin N → ℝ) (r : Fin N → Fin 3 → ℝ) (p : Fin 3 → ℝ) :
    (inertiaAbout m r p).IsSymm := by
  sorry

/-- Quadratic form of the point-mass inertia tensor:
`vᵀ I_p v = Σ_α m_α (|r_α − p|² |v|² − ((r_α − p) ⬝ v)²)`. -/
theorem inertiaAbout_quadratic {N : ℕ} (m : Fin N → ℝ) (r : Fin N → Fin 3 → ℝ)
    (p v : Fin 3 → ℝ) :
    v ⬝ᵥ (inertiaAbout m r p *ᵥ v) =
      ∑ α, m α * (((r α - p) ⬝ᵥ (r α - p)) * (v ⬝ᵥ v) - ((r α - p) ⬝ᵥ v) ^ 2) := by
  sorry

/-- With nonnegative masses the inertia tensor is positive semidefinite as a quadratic form. -/
theorem inertiaAbout_quadratic_nonneg {N : ℕ} (m : Fin N → ℝ) (r : Fin N → Fin 3 → ℝ)
    (p : Fin 3 → ℝ) (hNonneg : ∀ α, 0 ≤ m α) (v : Fin 3 → ℝ) :
    0 ≤ v ⬝ᵥ (inertiaAbout m r p *ᵥ v) := by
  sorry

/-- **Principal axes of a body of point masses.** With nonnegative masses the inertia tensor
about any point has an orthonormal eigenbasis whose principal moments are nonnegative. -/
theorem pointMass_principal_axes {N : ℕ} (m : Fin N → ℝ) (r : Fin N → Fin 3 → ℝ)
    (p : Fin 3 → ℝ) (hNonneg : ∀ α, 0 ≤ m α) :
    ∃ (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (μ : Fin 3 → ℝ),
      (∀ i, inertiaAbout m r p *ᵥ ⇑(b i) = μ i • ⇑(b i)) ∧ ∀ i, 0 ≤ μ i := by
  sorry

/-! ### Parallel-axis theorem -/

/-- **Parallel-axis theorem (Huygens–Steiner) for point masses.** The inertia tensor about `p`
is the inertia tensor about the centre of mass plus that of the total mass placed at the centre
of mass: `I_p = I_cm + M (|c|² 𝟙 − c cᵀ)` with `c = R_cm − p`. -/
theorem parallel_axis {N : ℕ} (m : Fin N → ℝ) (r : Fin N → Fin 3 → ℝ) (p : Fin 3 → ℝ)
    (hMass : ∑ α, m α ≠ 0) :
    inertiaAbout m r p = inertiaAbout m r (VibrationRotation.centreOfMass m r)
      + (∑ α, m α) •
        (((VibrationRotation.centreOfMass m r - p) ⬝ᵥ (VibrationRotation.centreOfMass m r - p))
            • (1 : Matrix (Fin 3) (Fin 3) ℝ)
          - vecMulVec (VibrationRotation.centreOfMass m r - p)
              (VibrationRotation.centreOfMass m r - p)) := by
  sorry

end Coelestis.ClassicalMechanics
