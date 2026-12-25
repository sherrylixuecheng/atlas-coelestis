import CoelestisStatements.ParticlePhysics.YangMillsSectorNormalForm
import CoelestisStatements.RateTheory.InstantonRateLaplace

set_option autoImplicit false

/-!
# PP-13: rotation-invariant sector heat trace, finite Gaussian integrals and the forced running coupling

Sixth step of the PP-13 derivation chain. It replaces three remaining inputs by theorems.

* **Rotation as a statement about the whole heat trace.** The heat-trace density of one abelian
  sector (`sectorHeatTrace`) is defined from the rotation invariants `-½ tr F²` and `½ tr F⁴` of
  the field alone. It is unchanged by every orthogonal rotation `F ↦ QᵀFQ`, for every proper time
  `s` (`sectorHeatTrace_rotation`), not only in its `a₂` coefficient. For the block form it is the
  product of the two Landau plane factors (`sectorHeatTrace_block`), so by the orthogonal normal
  form every sector's heat trace is, for every `s`, that of a two-plane field
  (`sectorHeatTrace_eq_normalForm`, `sectorHeatTrace_eq_twoPlane`).
* **Gaussian integral = product of mode weights, for every finite truncation.** For a
  positive-definite real symmetric `N × N` operator `A`, Mathlib's Gaussian integral and the
  spectral theorem give `-log (∫ e^{-⟨x,Ax⟩/2} dx / (2π)^{N/2}) = Σᵢ ½ log λᵢ`
  (`gaussian_neg_log_eq_sum_eigenvalues`, diagonal case `gaussian_diagonal_neg_log`). Removing the
  proper-time cut-offs, the per-mode weights `w(λᵢ) - w(1)` sum to exactly this
  (`truncated_modeWeights_gaussian`, `truncated_modeWeights_gaussian_posDef`), in particular for
  any finite set of positive torus modes (`torus_truncation_gaussian`). The regularised action is
  the limit of the truncated weighted mode sums over finite mode sets
  (`modeAction_truncation_limit`).
* **The matching condition forces the running coupling.** The explicit coupling
  `g(μ) = (1/g₀² + (b₀/8π²) log(μ/Λ))^{-1/2}` satisfies `g(Λ) = g₀` and solves
  `μ dg/dμ = -b₀ g³/(16π²)` wherever the bracket is positive (`oneLoopRunning_solves`); two
  positive solutions on `μ > a` that agree at `Λ` coincide (`beta_solution_unique`).

Setting: flat Euclidean space, constant abelian sectors, natural units; Gaussian integrals over
`ℝ^N` with Lebesgue measure. Not covered: unitary equivalence of the continuum operators `-D²` for
`F` and `QᵀFQ` (the statement here is equality of the heat traces for all `s`); Gaussian
truncations need positive eigenvalues, so Nielsen–Olesen modes (`e > b`) are excluded; the
infinite-dimensional Gaussian integral is defined as the limit over truncations; the explicit
solution exists only below the Landau pole (for `b₀ > 0`, above `Λ_QCD`).
-/

namespace Coelestis.ParticlePhysics

open Matrix Filter Topology

/-! ## (1) Heat trace of a sector as a rotation-invariant function of `F` -/

/-- `b² + c² = -½ tr F²` for a constant abelian field `F`. -/
noncomputable def fieldInvariantP (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := -trace (M * M) / 2

/-- `b⁴ + c⁴ = ½ tr F⁴`. -/
noncomputable def fieldInvariantQ (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := trace (M * M * (M * M)) / 2

/-- Larger of `b², c²`, from the invariants. -/
noncomputable def fieldPlaneSqHi (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (fieldInvariantP M + Real.sqrt (2 * fieldInvariantQ M - fieldInvariantP M ^ 2)) / 2

/-- Smaller of `b², c²`, from the invariants. -/
noncomputable def fieldPlaneSqLo (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (fieldInvariantP M - Real.sqrt (2 * fieldInvariantQ M - fieldInvariantP M ^ 2)) / 2

/-- Heat-trace density of one abelian sector with constant field `F` and spin coupling `e`,
  defined from the rotation invariants of `F`: `Π_planes (s bᵢ / sinh s bᵢ) e^{se} / (4πs)²`. -/
noncomputable def sectorHeatTrace (M : Matrix (Fin 4) (Fin 4) ℝ) (e s : ℝ) : ℝ :=
  planeFactor (Real.sqrt (fieldPlaneSqHi M)) s * planeFactor (Real.sqrt (fieldPlaneSqLo M)) s /
    (4 * Real.pi * s) ^ 2 * Real.exp (s * e)

/-- **Rotation invariance of the sector heat trace**: for every orthogonal `Q` and every `s`, the
  rotated field `QᵀFQ` has the same heat trace as `F`. -/
theorem sectorHeatTrace_rotation (M Q : Matrix (Fin 4) (Fin 4) ℝ) (hQQ : Qᵀ * Q = 1) (e s : ℝ) :
    sectorHeatTrace (Qᵀ * M * Q) e s = sectorHeatTrace M e s := by
  sorry

/-- For the block form the invariant heat trace is the product of the two plane factors. -/
theorem sectorHeatTrace_block (b c e s : ℝ) :
    sectorHeatTrace (twoPlaneBlock b c) e s =
      planeFactor b s * planeFactor c s / (4 * Real.pi * s) ^ 2 * Real.exp (s * e) := by
  sorry

/-- **Every sector's heat trace is the two-plane heat trace of its normal form, for every `s`.** -/
theorem sectorHeatTrace_eq_normalForm (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) (e : ℝ) :
    ∃ b c : ℝ, ∀ s, sectorHeatTrace M e s =
      planeFactor b s * planeFactor c s / (4 * Real.pi * s) ^ 2 * Real.exp (s * e) := by
  sorry

/-- The invariant sector heat trace is the `k = 1` two-plane heat trace of the normal form. -/
theorem sectorHeatTrace_eq_twoPlane (b c e s : ℝ) :
    sectorHeatTrace (twoPlaneBlock b c) e s =
      twoPlaneHeatTrace (fun _ : Fin 1 => b) (fun _ => c) (fun _ => e) s := by
  sorry

/-! ## (2) Finite Gaussian integrals as products of per-mode weights -/

/-- `-log` of the normalised Gaussian integral of a positive-definite operator is `Σ ½ log λᵢ`
  over its eigenvalues. -/
theorem gaussian_neg_log_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    -Real.log ((∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card ι)) =
      ∑ i, 1 / 2 * Real.log (hA.1.eigenvalues i) := by
  sorry

/-- The same for an explicitly diagonal operator with positive eigenvalues `λᵢ`. -/
theorem gaussian_diagonal_neg_log {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℝ)
    (hPos : ∀ i, 0 < lam i) :
    -Real.log ((∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (diagonal lam *ᵥ x)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card ι)) = ∑ i, 1 / 2 * Real.log (lam i) := by
  sorry

/-- **Finite truncation: Gaussian integral = product of mode weights.** For finitely many positive
  modes, the sum of the proper-time weights (relative to the reference eigenvalue `1`) tends, as
  the cut-offs are removed, to `-log` of the normalised Gaussian integral of the diagonal operator. -/
theorem truncated_modeWeights_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℝ)
    (hPos : ∀ i, 0 < lam i) :
    Tendsto (fun p : ℝ × ℝ => ∑ i, (modeWeight (lam i) p.1 p.2 - modeWeight 1 p.1 p.2))
      ((𝓝[>] 0) ×ˢ atTop)
      (𝓝 (-Real.log ((∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (diagonal lam *ᵥ x)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card ι)))) := by
  sorry

/-- The same for a general positive-definite operator, through its eigenvalues. -/
theorem truncated_modeWeights_gaussian_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    Tendsto (fun p : ℝ × ℝ =>
        ∑ i, (modeWeight (hA.1.eigenvalues i) p.1 p.2 - modeWeight 1 p.1 p.2))
      ((𝓝[>] 0) ×ˢ atTop)
      (𝓝 (-Real.log ((∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card ι)))) := by
  sorry

/-- **Torus truncations.** For any finite set `S` of torus modes of one sector with positive
  eigenvalues, the truncated weight sum is `-log` of the normalised Gaussian integral over those
  modes once the cut-offs are removed. -/
theorem torus_truncation_gaussian (b e L : ℝ) (S : Finset (ℕ × ℤ × ℤ))
    (hPos : ∀ x ∈ S, 0 < torusEigenvalue b e L x) :
    Tendsto (fun p : ℝ × ℝ => ∑ x : S,
        (modeWeight (torusEigenvalue b e L x) p.1 p.2 - modeWeight 1 p.1 p.2))
      ((𝓝[>] 0) ×ˢ atTop)
      (𝓝 (-Real.log ((∫ y : S → ℝ, Real.exp (-(y ⬝ᵥ
          (diagonal (fun x : S => torusEigenvalue b e L x) *ᵥ y)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card S)))) := by
  sorry

/-- The regularised torus action is the limit of its truncated weighted mode sums over finite sets
  of modes. -/
theorem modeAction_truncation_limit {k : ℕ} (b e : Fin k → ℝ) (hb : ∀ j, 0 < b j) {L Λ μ : ℝ}
    (hL : 0 < L) (hΛ : 0 < Λ) (hμ : 0 < μ) :
    Tendsto (fun S : Finset (ℕ × ℤ × ℤ) => ∑ x ∈ S, ∑ j, b j / (2 * Real.pi * L ^ 2) *
        modeWeight (torusEigenvalue (b j) (e j) L x) (1 / Λ ^ 2) (1 / μ ^ 2))
      atTop (𝓝 (modeAction b e L Λ μ)) := by
  sorry

/-! ## (3) The matching condition is the unique solution of the β-function equation -/

/-- Explicit one-loop running coupling `(1/g₀² + (b₀/(8π²)) log(μ/Λ))^{-1/2}`. -/
noncomputable def oneLoopRunning (g₀ Λ b₀ μ : ℝ) : ℝ :=
  (1 / g₀ ^ 2 + b₀ / (8 * Real.pi ^ 2) * Real.log (μ / Λ)) ^ (-(1 / 2 : ℝ))

/-- Existence: where `1/g₀² + (b₀/(8π²)) log(μ/Λ) > 0`, the explicit coupling solves
  `μ dg/dμ = -b₀ g³/(16π²)`, and `g(Λ) = g₀`. -/
theorem oneLoopRunning_solves (g₀ Λ b₀ : ℝ) (hg₀ : 0 < g₀) (hΛ : 0 < Λ) :
    oneLoopRunning g₀ Λ b₀ Λ = g₀ ∧
    ∀ μ, 0 < μ → 0 < 1 / g₀ ^ 2 + b₀ / (8 * Real.pi ^ 2) * Real.log (μ / Λ) →
      HasDerivAt (oneLoopRunning g₀ Λ b₀)
        (-b₀ * oneLoopRunning g₀ Λ b₀ μ ^ 3 / (16 * Real.pi ^ 2) / μ) μ := by
  sorry

/-- Uniqueness: two positive differentiable solutions of `μ dg/dμ = -b₀ g³/(16π²)` on `μ > a`
  (with `0 ≤ a < Λ`) that agree at `Λ` agree everywhere on `μ > a`. -/
theorem beta_solution_unique (g₁ g₂ g₁' g₂' : ℝ → ℝ) (Λ b₀ a : ℝ) (ha : 0 ≤ a) (haΛ : a < Λ)
    (hPos₁ : ∀ μ, a < μ → 0 < g₁ μ) (hPos₂ : ∀ μ, a < μ → 0 < g₂ μ)
    (hD₁ : ∀ μ, a < μ → HasDerivAt g₁ (g₁' μ) μ) (hD₂ : ∀ μ, a < μ → HasDerivAt g₂ (g₂' μ) μ)
    (hB₁ : ∀ μ, a < μ → μ * g₁' μ = -b₀ * g₁ μ ^ 3 / (16 * Real.pi ^ 2))
    (hB₂ : ∀ μ, a < μ → μ * g₂' μ = -b₀ * g₂ μ ^ 3 / (16 * Real.pi ^ 2))
    (hInit : g₁ Λ = g₂ Λ) : ∀ μ, a < μ → g₁ μ = g₂ μ := by
  sorry

end Coelestis.ParticlePhysics
