import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Physlib.Mathematics.Groups.SO3.Basic
import Coelestis.VibrationRotation.EckartConditions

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

/-- A unit vector of `EuclideanSpace ℝ (Fin 3)` has unit dot product with itself. -/
private lemma dotProduct_self_eq_one_of_norm {v : EuclideanSpace ℝ (Fin 3)} (hNorm : ‖v‖ = 1) :
    ⇑v ⬝ᵥ ⇑v = 1 := by
  have h := real_inner_self_eq_norm_sq v
  rw [EuclideanSpace.inner_eq_star_dotProduct, hNorm] at h
  simpa using h

/-- **Euler's rotation theorem (existence of the axis).** Every proper rotation of `ℝ³` fixes a
unit vector. -/
theorem rotation_exists_unit_axis (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hRot : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ R *ᵥ v = v := by
  have hRot' := mem_specialOrthogonalGroup_iff.1 hRot
  let A : GroupTheory.SO3 := ⟨R, hRot'.2, (mem_orthogonalGroup_iff (Fin 3) ℝ).1 hRot'.1⟩
  obtain ⟨v, hOrth, hFix⟩ := GroupTheory.SO3.exists_stationary_vec A
  have hNorm : ‖v‖ = 1 := hOrth.1 ⟨0, Set.mem_singleton 0⟩
  refine ⟨⇑v, dotProduct_self_eq_one_of_norm hNorm, ?_⟩
  have h := congrArg WithLp.ofLp hFix
  first
  | exact h
  | simpa [GroupTheory.SO3.toEnd_apply, EuclideanSpace.basisFun_toBasis,
      ← Matrix.toLpLin_eq_toLin] using h

/-- A rotation maps the plane orthogonal to a fixed vector into itself. -/
theorem rotation_preserves_axis_plane (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hRot : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v w : Fin 3 → ℝ)
    (hFix : R *ᵥ v = v) (hPerp : w ⬝ᵥ v = 0) : (R *ᵥ w) ⬝ᵥ v = 0 := by
  have hTR : Rᵀ * R = 1 :=
    (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1 hRot).1
  calc (R *ᵥ w) ⬝ᵥ v = (R *ᵥ w) ⬝ᵥ (R *ᵥ v) := by rw [hFix]
    _ = w ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hTR, vecMul_one]
    _ = 0 := hPerp

/-! ### Principal axes -/

/-- **Principal axes.** A symmetric real `3 × 3` matrix has an orthonormal basis of
eigenvectors with real eigenvalues (the principal moments). -/
theorem inertia_principal_axes (I : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : I.IsSymm) :
    ∃ (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (μ : Fin 3 → ℝ),
      ∀ i, I *ᵥ ⇑(b i) = μ i • ⇑(b i) := by
  have hHerm : I.IsHermitian := isHermitian_iff_isSymm.mpr hSymm
  exact ⟨hHerm.eigenvectorBasis, hHerm.eigenvalues, hHerm.mulVec_eigenvectorBasis⟩

/-- Inertia tensor about the point `p` of point masses `m α` at positions `r α`:
`I_p = Σ_α m_α (|r_α − p|² 𝟙 − (r_α − p)(r_α − p)ᵀ)`. -/
noncomputable def inertiaAbout {N : ℕ} (m : Fin N → ℝ) (r : Fin N → Fin 3 → ℝ)
    (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ α, m α • (((r α - p) ⬝ᵥ (r α - p)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    - vecMulVec (r α - p) (r α - p))

/-- The point-mass inertia tensor is symmetric. -/
theorem inertiaAbout_isSymm {N : ℕ} (m : Fin N → ℝ) (r : Fin N → Fin 3 → ℝ) (p : Fin 3 → ℝ) :
    (inertiaAbout m r p).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [inertiaAbout, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases hij : i = j
  · subst hij; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij)]; ring

/-- Quadratic form of the point-mass inertia tensor:
`vᵀ I_p v = Σ_α m_α (|r_α − p|² |v|² − ((r_α − p) ⬝ v)²)`. -/
theorem inertiaAbout_quadratic {N : ℕ} (m : Fin N → ℝ) (r : Fin N → Fin 3 → ℝ)
    (p v : Fin 3 → ℝ) :
    v ⬝ᵥ (inertiaAbout m r p *ᵥ v) =
      ∑ α, m α * (((r α - p) ⬝ᵥ (r α - p)) * (v ⬝ᵥ v) - ((r α - p) ⬝ᵥ v) ^ 2) := by
  rw [inertiaAbout, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [smul_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_smul, dotProduct_sub, smul_eq_mul]
  try rw [dotProduct_comm v (r α - p)]
  have hDot : v ⬝ᵥ r α - v ⬝ᵥ p = (r α - p) ⬝ᵥ v := by
    rw [← dotProduct_sub]
    exact dotProduct_comm _ _
  linear_combination (-(m α) * ((r α - p) ⬝ᵥ v)) * hDot

/-- Cauchy–Schwarz in `ℝ³` for the dot product. -/
private lemma sq_dotProduct_le (d v : Fin 3 → ℝ) : (d ⬝ᵥ v) ^ 2 ≤ (d ⬝ᵥ d) * (v ⬝ᵥ v) := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (d 0 * v 1 - d 1 * v 0), sq_nonneg (d 0 * v 2 - d 2 * v 0),
    sq_nonneg (d 1 * v 2 - d 2 * v 1)]

/-- With nonnegative masses the inertia tensor is positive semidefinite as a quadratic form. -/
theorem inertiaAbout_quadratic_nonneg {N : ℕ} (m : Fin N → ℝ) (r : Fin N → Fin 3 → ℝ)
    (p : Fin 3 → ℝ) (hNonneg : ∀ α, 0 ≤ m α) (v : Fin 3 → ℝ) :
    0 ≤ v ⬝ᵥ (inertiaAbout m r p *ᵥ v) := by
  rw [inertiaAbout_quadratic]
  refine Finset.sum_nonneg fun α _ => mul_nonneg (hNonneg α) ?_
  have hCS := sq_dotProduct_le (r α - p) v
  linarith

/-- **Principal axes of a body of point masses.** With nonnegative masses the inertia tensor
about any point has an orthonormal eigenbasis whose principal moments are nonnegative. -/
theorem pointMass_principal_axes {N : ℕ} (m : Fin N → ℝ) (r : Fin N → Fin 3 → ℝ)
    (p : Fin 3 → ℝ) (hNonneg : ∀ α, 0 ≤ m α) :
    ∃ (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (μ : Fin 3 → ℝ),
      (∀ i, inertiaAbout m r p *ᵥ ⇑(b i) = μ i • ⇑(b i)) ∧ ∀ i, 0 ≤ μ i := by
  obtain ⟨b, μ, hEig⟩ := inertia_principal_axes _ (inertiaAbout_isSymm m r p)
  refine ⟨b, μ, hEig, fun i => ?_⟩
  have hUnit : ⇑(b i) ⬝ᵥ ⇑(b i) = 1 := dotProduct_self_eq_one_of_norm (b.orthonormal.1 i)
  have hQuad := inertiaAbout_quadratic_nonneg m r p hNonneg ⇑(b i)
  rw [hEig i, dotProduct_smul, hUnit, smul_eq_mul, mul_one] at hQuad
  exact hQuad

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
  have hk : ∀ k, ∑ α, m α * (r α k - VibrationRotation.centreOfMass m r k) = 0 := by
    intro k
    have h := congrFun (VibrationRotation.sum_mass_smul_sub_centreOfMass m r hMass) k
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
      using h
  set R := VibrationRotation.centreOfMass m r with hR
  ext i j
  simp only [inertiaAbout, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.sum_apply, Matrix.one_apply, vecMulVec_apply, dotProduct, Fin.sum_univ_three,
    Pi.sub_apply, smul_eq_mul]
  have hX : ∑ α, ((if i = j then (1 : ℝ) else 0) *
        (2 * ((R 0 - p 0) * (m α * (r α 0 - R 0)) + (R 1 - p 1) * (m α * (r α 1 - R 1))
          + (R 2 - p 2) * (m α * (r α 2 - R 2))))
      - (R j - p j) * (m α * (r α i - R i)) - (R i - p i) * (m α * (r α j - R j))) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hk, mul_zero,
      add_zero, sub_zero]
  rw [← sub_eq_zero, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun α _ => ?_).trans hX
  ring

end Coelestis.ClassicalMechanics
