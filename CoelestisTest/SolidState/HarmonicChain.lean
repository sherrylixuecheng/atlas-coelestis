import Coelestis.SolidState.HarmonicChain

/-!
# Tests for SS-30 · Harmonic lattice dynamics of the monatomic and diatomic chain

1. **The hypotheses can hold together** (the statements are not vacuous): unit spring constant,
   masses `M₁ = 2`, `M₂ = 1` (so `M₂ < M₁`), spacing `a = 1`, `N = 4` cells; for the sum rule the
   zero matrix is symmetric and positive semidefinite, and the two-site spring matrix
   `[[1, -1], [-1, 1]]` has zero row sums.
2. **Known answers**:
   * the Bloch wave is `1` at cell `0`, and at phase `0` everywhere;
   * monatomic chain: `ω²(0) = 0`, and at the zone boundary `k = π/a` it is `4C/M`;
   * diatomic chain with `C = 1`, `M₁ = 2`, `M₂ = 1`: `Δ(0) = (1/2 + 1)² = 9/4`, so
     `ω²_ac(0) = 0`, `ω²_opt(0) = 2 (1/2 + 1) = 3`; at `q = π`, `ω²_ac = 1` and `ω²_opt = 2`;
   * the two-site spring matrix annihilates the uniform translation.
-/

namespace Coelestis.SolidState.Test

open Coelestis.SolidState Matrix

/-- The Bloch wave equals `1` at cell `0`. -/
example (q : ℝ) : chainBlochWave q 0 = 1 := by
  simp [chainBlochWave]

/-- At phase `0` the Bloch wave is the uniform translation. -/
example (n : ℤ) : chainBlochWave 0 n = 1 := by
  simp [chainBlochWave]

/-- Witness: the monatomic eigen-equation with `C = M = a = 1`. -/
example (k : ℝ) (n : ℤ) :
    monatomicForce 1 (chainBlochWave (k * 1)) n =
      -((1 : ℝ) : ℂ) * (monatomicOmegaSq 1 1 k 1 : ℂ) * chainBlochWave (k * 1) n :=
  monatomic_bloch_eigen 1 1 k 1 one_ne_zero n

/-- Witness: four-cell periodicity of the `j = 1` Bloch wave on a unit-spacing chain. -/
example (n : ℤ) :
    chainBlochWave (2 * Real.pi * (1 : ℤ) / ((4 : ℕ) * 1) * 1) (n + (4 : ℕ)) =
      chainBlochWave (2 * Real.pi * (1 : ℤ) / ((4 : ℕ) * 1) * 1) n :=
  chainBlochWave_periodic 4 1 1 one_ne_zero (by norm_num) n

/-- Known answer: the monatomic dispersion vanishes at the zone centre. -/
example : monatomicOmegaSq 1 1 0 1 = 0 := by
  simp [monatomicOmegaSq]

/-- Known answer: at the zone boundary `k = π / a` the monatomic `ω²` is `4C/M`. -/
example : monatomicOmegaSq 3 2 (Real.pi / 1) 1 = 6 := by
  rw [monatomicOmegaSq_zone_boundary 3 2 1 one_ne_zero]
  norm_num

/-- Known answer: the diatomic discriminant at `q = 0` with `M₁ = 2`, `M₂ = 1` is `9/4`. -/
example : diatomicDiscriminant 2 1 0 = 9 / 4 := by
  norm_num [diatomicDiscriminant]

/-- Known answer: zone-centre branches for `C = 1`, `M₁ = 2`, `M₂ = 1`. -/
example : acousticOmegaSq 1 2 1 0 = 0 ∧ opticalOmegaSq 1 2 1 0 = 3 := by
  obtain ⟨hAc, hOpt⟩ := diatomic_zone_centre 1 2 1 two_pos one_pos
  refine ⟨hAc, ?_⟩
  rw [hOpt]
  norm_num

/-- Known answer: zone-boundary branches for `C = 1`, `M₁ = 2`, `M₂ = 1`. -/
example : acousticOmegaSq 1 2 1 Real.pi = 1 ∧ opticalOmegaSq 1 2 1 Real.pi = 2 := by
  obtain ⟨hAc, hOpt⟩ := diatomic_zone_boundary 1 2 1 one_pos one_lt_two
  rw [hAc, hOpt]
  norm_num

/-- Witness: the gap hypotheses hold together for `C = 1`, `M₁ = 2`, `M₂ = 1`. -/
example (q : ℝ) :
    acousticOmegaSq 1 2 1 q ≤ 2 * 1 / 2 ∧ 2 * 1 / 2 < 2 * (1 : ℝ) / 1 ∧
      2 * 1 / 1 ≤ opticalOmegaSq 1 2 1 q :=
  diatomic_gap 1 2 1 one_pos one_pos one_lt_two q

/-- Witness: both branches are eigenvalues for positive masses. -/
example (q : ℝ) :
    (∃ x : Fin 2 → ℂ, x ≠ 0 ∧
        diatomicDynMatrix 1 2 1 q *ᵥ x = (acousticOmegaSq 1 2 1 q : ℂ) • x) ∧
      (∃ x : Fin 2 → ℂ, x ≠ 0 ∧
        diatomicDynMatrix 1 2 1 q *ᵥ x = (opticalOmegaSq 1 2 1 q : ℂ) • x) :=
  diatomic_branches_are_eigenvalues 1 2 1 q two_pos one_pos

/-- Two-site spring matrix `[[1, -1], [-1, 1]]`. -/
private noncomputable def twoSiteSpring : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]

/-- Known answer: the two-site spring matrix has zero row sums, so the uniform translation is a
zero mode. -/
example : twoSiteSpring *ᵥ uniformTranslation (Fin 2) = 0 :=
  acoustic_sum_rule_zero_mode twoSiteSpring (by
    intro i
    fin_cases i <;> simp [twoSiteSpring, Fin.sum_univ_two])

/-- Witness: the zero matrix is symmetric and positive semidefinite. -/
example : ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ uniformTranslation (Fin 2) = 0) ↔
    ∑ i, ∑ j, (0 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 :=
  posSemidef_zero_mode_iff 0 Matrix.PosSemidef.zero

example : (∀ (u : Fin 2 → ℝ) (c : ℝ),
      harmonicEnergy (0 : Matrix (Fin 2) (Fin 2) ℝ) (u + c • uniformTranslation (Fin 2)) =
        harmonicEnergy 0 u) ↔ ∀ i, ∑ j, (0 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 :=
  translation_invariant_energy_iff 0 (Matrix.transpose_zero)

end Coelestis.SolidState.Test
