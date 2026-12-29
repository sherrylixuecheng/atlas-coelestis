import Mathlib.Analysis.CStarAlgebra.Matrix
import CoelestisShared.SimpleEigenpairBranchComplex
import CoelestisStatements.DFT.GorlingLevyBranch

/-!
# DF-19 · Existence of the Görling–Levy eigenpair branch for a simple reference level (statement)

**Theory.** DF-19.4–.6 derive the Görling–Levy coefficient equations, the first-order energy and
the GL2 correlation coefficient from a twice-differentiable, intermediate-normalized eigenpair
branch of `H(λ) = diag e + λ(W − U) − λ²C` through the reference (Görling and Levy 1993, 1994).
DF-19.9 states that such a branch exists whenever the reference level `e_g` is simple; DF-19.10
combines it with DF-19.6.

**Setting.** A finite orthonormal Kohn–Sham eigenbasis `ι`, real energies `e`, reference `g`,
arbitrary complex matrices `W`, `U`, `C` (DF-19.10 adds `W − U` Hermitian, as DF-19.6 does).

**Assumptions (explicit hypotheses).** DF-19.9: `hSimple`, the reference level is simple.
DF-19.10: `hGround` (reference strictly lowest) and `hHerm`.

**Not covered.** Existence of the density-preserving potentials `U`, `C` (v-representability)
and their additive-constant gauge; degenerate reference levels; local uniqueness of the branch;
higher orders; the continuum problem.

Catalogue id: DF-19 (proposed propositions DF-19.9 and DF-19.10).
-/

set_option autoImplicit false

namespace Coelestis.DFT

open Filter FQChem.StatePrep.PerturbationTheory Coelestis.Shared
open scoped Topology InnerProductSpace ContDiff ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **DF-19.9 · The Görling–Levy eigenpair branch exists for a simple reference level.** If
`e_g` is a simple level of `diag e`, the family `diag e + λ(W − U) − λ²C` has an
intermediate-normalized eigenpair branch through `(e_g, e_g)` that is twice differentiable at
`λ = 0`: all branch hypotheses of DF-19.4–.6 hold, with `E₁ = deriv Eb` and
`E₂ = deriv (deriv Eb) 0`. -/
theorem gorlingLevy_branch_exists_of_simple (e : ι → ℝ) (W U C : Matrix ι ι ℂ) (g : ι)
    (hSimple : ∀ i, i ≠ g → e i ≠ e g) :
    ∃ (ψ ψ₁ : ℝ → ι → ℂ) (ψ₂ : ι → ℂ) (Eb : ℝ → ℂ),
      (∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i, (e i : ℂ) * ψ μ i +
        (μ : ℂ) * (∑ j, (W - U) i j * ψ μ j) - (μ : ℂ) ^ 2 * (∑ j, C i j * ψ μ j) =
          Eb μ * ψ μ i) ∧
      (∀ᶠ μ in 𝓝 (0 : ℝ), ψ μ g = 1) ∧
      (∀ i, ψ 0 i = if i = g then 1 else 0) ∧ Eb 0 = e g ∧
      (∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i, HasDerivAt (fun ν => ψ ν i) (ψ₁ μ i) μ) ∧
      (∀ᶠ μ in 𝓝 (0 : ℝ), HasDerivAt Eb (deriv Eb μ) μ) ∧
      (∀ i, HasDerivAt (fun ν => ψ₁ ν i) (ψ₂ i) 0) ∧
      HasDerivAt (deriv Eb) (deriv (deriv Eb) 0) 0 := by
  sorry

/-- **DF-19.10 · GL2 for a simple ground reference, with the branch constructed.** For a
reference strictly below all other levels and Hermitian `W − U`, there is an
intermediate-normalized eigenpair branch of `diag e + λ(W − U) − λ²C` through the reference,
twice differentiable at `0`, whose energy satisfies
`Re E''(0)/2 + Re C_gg = quadraticShift e (W − U) g`. -/
theorem gorlingLevy_gl2_of_simple_level (e : ι → ℝ) (W U C : Matrix ι ι ℂ) (g : ι)
    (hGround : ∀ i, i ≠ g → e g < e i) (hHerm : (W - U).IsHermitian) :
    ∃ (ψ : ℝ → ι → ℂ) (Eb : ℝ → ℂ),
      (∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i, (e i : ℂ) * ψ μ i +
        (μ : ℂ) * (∑ j, (W - U) i j * ψ μ j) - (μ : ℂ) ^ 2 * (∑ j, C i j * ψ μ j) =
          Eb μ * ψ μ i) ∧
      (∀ᶠ μ in 𝓝 (0 : ℝ), ψ μ g = 1) ∧
      (∀ i, ψ 0 i = if i = g then 1 else 0) ∧ Eb 0 = e g ∧
      (∀ᶠ μ in 𝓝 (0 : ℝ), HasDerivAt Eb (deriv Eb μ) μ) ∧
      HasDerivAt (deriv Eb) (deriv (deriv Eb) 0) 0 ∧
      (deriv (deriv Eb) 0 / 2).re + (C g g).re = quadraticShift e (W - U) g := by
  sorry

end Coelestis.DFT
