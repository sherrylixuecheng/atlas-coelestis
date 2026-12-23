import FQChem.StatePrep.PerturbationTheory.RayleighSchrodinger

/-!
# DF-19 · Görling–Levy perturbation coefficients

Work in a finite orthonormal eigenbasis of the Kohn–Sham reference Hamiltonian.
The reference determinant has index `g` and lies strictly below all other levels.
The interacting Hamiltonian has first and second coefficients `W - U` and `-C`,
where `W` is the electron interaction, `U` is the local Hartree–exchange potential,
and `C` is the second-order local correlation potential. The local operators act
as density observables, so their expectations along a fixed-density path equal
their reference diagonal elements.

The model assumes the perturbation coefficient equations for a fixed-density
branch. The sum-over-states formula follows by eliminating the second-order
potential at the reference row and applying nondegenerate perturbation theory.
The first-order density condition also yields the equivalent interaction-response
formula. The existence of a density-preserving potential, branch regularity,
and the continuum problem are outside this coefficient model.

See Görling and Levy, [Phys. Rev. B 47, 13105 (1993)](https://doi.org/10.1103/PhysRevB.47.13105)
and [Phys. Rev. A 50, 196 (1994)](https://doi.org/10.1103/PhysRevA.50.196).
-/

namespace Coelestis.DFT

open FQChem.StatePrep.PerturbationTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Formal coefficients in intermediate normalization for
`H₀ + λ(W - U) - λ²C + ⋯`. Here `a` and `b` are the linear and quadratic
state coefficients and `E₁` and `E₂` the corresponding eigenvalue coefficients. -/
structure GLCoefficientEquations (e : ι → ℝ) (W U C : Matrix ι ι ℂ) (g : ι)
    (a b : ι → ℂ) (E₁ E₂ : ℂ) : Prop where
  first_reference : a g = 0
  second_reference : b g = 0
  linear (i) : e i * a i + (W - U) i g = e g * a i + E₁ * (if i = g then 1 else 0)
  quadratic (i) : e i * b i + (W - U).mulVec a i - C i g =
    e g * b i + E₁ * a i + E₂ * (if i = g then 1 else 0)

/-- DF-19.1. The first-order Görling–Levy energy coefficient is the reference
expectation of the perturbation, `Re E₁ = Re (W - U)_gg`; adding back the local
potential's reference expectation leaves `Re W_gg`. The real argument `hartree`
is free and cancels from both sides. Identifying the result with the exchange
energy `E_x = ⟨Φ|W|Φ⟩ - E_H` is an interpretation that is not formalized. -/
theorem gorlingLevy_exchange (e : ι → ℝ) (W U C : Matrix ι ι ℂ) (g : ι)
    {a b : ι → ℂ} {E₁ E₂ : ℂ} (hartree : ℝ)
    (hCoeff : GLCoefficientEquations e W U C g a b E₁ E₂) :
    E₁.re + (U g g).re - hartree = (W g g).re - hartree := by
  have hLinear : W g g - U g g = E₁ := by
    simpa [hCoeff.first_reference] using hCoeff.linear g
  have hReal := congrArg Complex.re hLinear
  change (W g g).re - (U g g).re = E₁.re at hReal
  linarith

/-- DF-19.2. Adding back the second-order local potential at fixed density
gives the correlation coefficient as the nondegenerate sum over excited states
with the Hartree–exchange-corrected interaction. -/
theorem gorlingLevy_gl2 (e : ι → ℝ) (W U C : Matrix ι ι ℂ) (g : ι)
    {a b : ι → ℂ} {E₁ E₂ : ℂ} (hGround : ∀ i, i ≠ g → e g < e i)
    (hHerm : (W - U).IsHermitian)
    (hCoeff : GLCoefficientEquations e W U C g a b E₁ E₂) :
    E₂.re + (C g g).re = quadraticShift e (W - U) g := by
  have hSimple : Nondegenerate e g := fun i hi => (hGround i hi).ne'
  obtain ⟨b₀, hRS⟩ := (nondegenerateExpansion e (W - U) g hSimple hHerm).1
  have hResponse : a = firstResponse e (W - U) g := by
    funext i
    by_cases hi : i = g
    · subst i
      exact hCoeff.first_reference.trans hRS.first_reference.symm
    · have hLin := hCoeff.linear i
      have hRS₁ := hRS.linear i
      simp only [hi, ite_false, mul_zero, add_zero] at hLin hRS₁
      have hGap : (e i : ℂ) - (e g : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr (hSimple i hi)
      have hDiff : ((e i : ℂ) - e g) * (a i - firstResponse e (W - U) g i) = 0 := by
        linear_combination hLin - hRS₁
      exact sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left hGap)
  have hTarget : (W - U).mulVec a g - C g g = E₂ := by
    simpa [hCoeff.first_reference, hCoeff.second_reference] using hCoeff.quadratic g
  have hShift : (W - U).mulVec (firstResponse e (W - U) g) g =
      (quadraticShift e (W - U) g : ℂ) := by
    simpa [Matrix.mulVec, dotProduct, hRS.first_reference, hRS.second_reference] using
      hRS.quadratic g
  rw [hResponse, hShift] at hTarget
  have hReal := congrArg Complex.re hTarget
  simp only [Complex.sub_re, Complex.ofReal_re] at hReal
  linarith

/-- DF-19.3. The first-order density condition makes the real overlap of the
response with the Hartree–exchange potential vanish. Consequently GL2 is also
the real interaction overlap with the first-order state correction. -/
theorem gorlingLevy_gl2_eq_interaction_response (e : ι → ℝ) (W U C : Matrix ι ι ℂ) (g : ι)
    {a b : ι → ℂ} {E₁ E₂ : ℂ} (hGround : ∀ i, i ≠ g → e g < e i)
    (hHerm : (W - U).IsHermitian)
    (hCoeff : GLCoefficientEquations e W U C g a b E₁ E₂) (hDensity : (U.mulVec a g).re = 0) :
    quadraticShift e (W - U) g = (W.mulVec a g).re := by
  have hTarget : (W - U).mulVec a g - C g g = E₂ := by
    simpa [hCoeff.first_reference, hCoeff.second_reference] using hCoeff.quadratic g
  have hReal := congrArg Complex.re hTarget
  simp only [Matrix.sub_mulVec, Pi.sub_apply, Complex.sub_re, hDensity, sub_zero] at hReal
  rw [← gorlingLevy_gl2 e W U C g hGround hHerm hCoeff]
  linarith

end Coelestis.DFT
