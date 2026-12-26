import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv
import CoelestisStatements.DFT.GorlingLevy

/-!
# DF-19 · Görling–Levy coefficient equations from a twice-differentiable eigenpair branch (statement)

**Theory.** Görling–Levy perturbation theory (Görling and Levy 1993, 1994) expands the energy along
the fixed-density adiabatic connection `H(λ) = H₀ + λ(W − U) − λ²C + ⋯` in powers of `λ`.
DF-19.1–.3 assumed the Rayleigh–Schrödinger coefficient equations of this expansion
(`GLCoefficientEquations`). Here they are derived as the Taylor coefficients of an eigenpair
branch, so DF-19.1–.3 hold for the branch's derivatives.

**Setting.** As in DF-19: a finite orthonormal Kohn–Sham eigenbasis `ι` with energies `e`, the
reference `g`, and complex matrices `W`, `U`, `C`. The Hamiltonian is truncated at second order,
`H(λ) = diag e + λ(W − U) − λ²C`; higher-order potential terms do not enter the coefficients
up to `λ²`.

**Assumptions (explicit hypotheses).**
* `hbranch`: for `λ` near `0`, `ψ(λ)` and `E(λ)` solve `H(λ) ψ(λ) = E(λ) ψ(λ)`, written row by row.
* `hnorm`: intermediate normalization `ψ(λ)_g = 1` near `0`.
* `hψ₀`, `hE₀`: the branch starts at the reference, `ψ(0) = e_g` and `E(0) = e_g`.
* `hψ`, `hE`: `ψ` and `E` are differentiable near `0` with derivatives `ψ₁`, `E₁`;
  `hψ₁`, `hE₁`: these derivatives are differentiable at `0` with derivatives `ψ₂`, `E₂`.
The coefficients are `a = ψ₁(0)`, `b = ψ₂/2`, `E⁽¹⁾ = E₁(0)`, `E⁽²⁾ = E₂/2`.

**Version.** Finite basis, second order, given branch. The density condition enters DF-19.3
only, as before.

**Proof sketch.** Each row `f_i(λ) = e_i ψ_i + λ((W − U)ψ)_i − λ²(Cψ)_i − Eψ_i` vanishes near
`0`, so its derivative vanishes near `0`; that derivative vanishes near `0`, so its own derivative
at `0` vanishes. At `λ = 0` with `ψ(0) = e_g`, the first gives the linear equation and the second,
divided by two, the quadratic one. Intermediate normalization gives `a_g = 0` and `b_g = 0`.

**Not covered (the remaining gap of DF-19).** Existence of the branch: a density-preserving
potential (`U`, `C` along the connection, i.e. v-representability) and a twice-differentiable
nondegenerate eigenpair branch (the draft shared lemma `Coelestis.Shared.exists_simple_eigenpair_branch`
covers real symmetric families only, not complex Hermitian ones); third and higher orders; the
continuum problem.

Catalogue id: DF-19 (new propositions DF-19.4 to DF-19.6). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open Filter FQChem.StatePrep.PerturbationTheory
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **DF-19.4 · Görling–Levy coefficient equations from an eigenpair branch.** The first and half
the second derivatives at `λ = 0` of an intermediate-normalized, twice-differentiable eigenpair
branch of `diag e + λ(W − U) − λ²C` through the reference satisfy `GLCoefficientEquations`. -/
theorem glCoefficientEquations_of_branch (e : ι → ℝ) (W U C : Matrix ι ι ℂ) (g : ι)
    (ψ ψ₁ : ℝ → ι → ℂ) (ψ₂ : ι → ℂ) (Eb E₁ : ℝ → ℂ) (E₂ : ℂ)
    (hbranch : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i, (e i : ℂ) * ψ μ i +
      (μ : ℂ) * (∑ j, (W - U) i j * ψ μ j) - (μ : ℂ) ^ 2 * (∑ j, C i j * ψ μ j) =
        Eb μ * ψ μ i)
    (hnorm : ∀ᶠ μ in 𝓝 (0 : ℝ), ψ μ g = 1)
    (hψ₀ : ∀ i, ψ 0 i = if i = g then 1 else 0) (hE₀ : Eb 0 = e g)
    (hψ : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i, HasDerivAt (fun ν => ψ ν i) (ψ₁ μ i) μ)
    (hE : ∀ᶠ μ in 𝓝 (0 : ℝ), HasDerivAt Eb (E₁ μ) μ)
    (hψ₁ : ∀ i, HasDerivAt (fun ν => ψ₁ ν i) (ψ₂ i) 0)
    (hE₁ : HasDerivAt E₁ E₂ 0) :
    GLCoefficientEquations e W U C g (ψ₁ 0) (fun i => ψ₂ i / 2) (E₁ 0) (E₂ / 2) := by
  sorry

/-- **DF-19.5 · First-order Görling–Levy coefficient from an eigenpair branch.**
`Re E'(0) + Re U_gg = Re W_gg`. -/
theorem gorlingLevy_exchange_of_branch (e : ι → ℝ) (W U C : Matrix ι ι ℂ) (g : ι)
    (ψ ψ₁ : ℝ → ι → ℂ) (ψ₂ : ι → ℂ) (Eb E₁ : ℝ → ℂ) (E₂ : ℂ)
    (hbranch : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i, (e i : ℂ) * ψ μ i +
      (μ : ℂ) * (∑ j, (W - U) i j * ψ μ j) - (μ : ℂ) ^ 2 * (∑ j, C i j * ψ μ j) =
        Eb μ * ψ μ i)
    (hnorm : ∀ᶠ μ in 𝓝 (0 : ℝ), ψ μ g = 1)
    (hψ₀ : ∀ i, ψ 0 i = if i = g then 1 else 0) (hE₀ : Eb 0 = e g)
    (hψ : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i, HasDerivAt (fun ν => ψ ν i) (ψ₁ μ i) μ)
    (hE : ∀ᶠ μ in 𝓝 (0 : ℝ), HasDerivAt Eb (E₁ μ) μ)
    (hψ₁ : ∀ i, HasDerivAt (fun ν => ψ₁ ν i) (ψ₂ i) 0)
    (hE₁ : HasDerivAt E₁ E₂ 0) :
    (E₁ 0).re + (U g g).re = (W g g).re := by
  sorry

/-- **DF-19.6 · Second-order Görling–Levy correlation coefficient from an eigenpair branch.**
For a reference strictly below all other levels and Hermitian `W − U`,
`Re E''(0)/2 + Re C_gg` is the nondegenerate sum over excited states `quadraticShift e (W − U) g`. -/
theorem gorlingLevy_gl2_of_branch (e : ι → ℝ) (W U C : Matrix ι ι ℂ) (g : ι)
    (hGround : ∀ i, i ≠ g → e g < e i) (hHerm : (W - U).IsHermitian)
    (ψ ψ₁ : ℝ → ι → ℂ) (ψ₂ : ι → ℂ) (Eb E₁ : ℝ → ℂ) (E₂ : ℂ)
    (hbranch : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i, (e i : ℂ) * ψ μ i +
      (μ : ℂ) * (∑ j, (W - U) i j * ψ μ j) - (μ : ℂ) ^ 2 * (∑ j, C i j * ψ μ j) =
        Eb μ * ψ μ i)
    (hnorm : ∀ᶠ μ in 𝓝 (0 : ℝ), ψ μ g = 1)
    (hψ₀ : ∀ i, ψ 0 i = if i = g then 1 else 0) (hE₀ : Eb 0 = e g)
    (hψ : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i, HasDerivAt (fun ν => ψ ν i) (ψ₁ μ i) μ)
    (hE : ∀ᶠ μ in 𝓝 (0 : ℝ), HasDerivAt Eb (E₁ μ) μ)
    (hψ₁ : ∀ i, HasDerivAt (fun ν => ψ₁ ν i) (ψ₂ i) 0)
    (hE₁ : HasDerivAt E₁ E₂ 0) :
    (E₂ / 2).re + (C g g).re = quadraticShift e (W - U) g := by
  sorry

end Coelestis.DFT
