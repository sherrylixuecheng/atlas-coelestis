import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv
import Coelestis.DFT.GorlingLevy

/-!
# DF-19 · Görling–Levy coefficient equations from a twice-differentiable eigenpair branch (proof)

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
  have hL : ∀ μ : ℝ, HasDerivAt (fun ν : ℝ => (ν : ℂ)) 1 μ := fun μ => by
    simpa using (hasDerivAt_id μ).ofReal_comp
  -- first derivative of each row, near `0`
  have hG : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i, (e i : ℂ) * ψ₁ μ i +
      ((∑ j, (W - U) i j * ψ μ j) + (μ : ℂ) * (∑ j, (W - U) i j * ψ₁ μ j)) -
      (2 * (μ : ℂ) * (∑ j, C i j * ψ μ j) + (μ : ℂ) * (μ : ℂ) * (∑ j, C i j * ψ₁ μ j)) -
      (E₁ μ * ψ μ i + Eb μ * ψ₁ μ i) = 0 := by
    filter_upwards [hbranch.eventually_nhds, hψ, hE] with μ hbμ hψμ hEμ
    intro i
    have hd := ((((hψμ i).const_mul (e i : ℂ)).add ((hL μ).mul
      (HasDerivAt.sum (u := Finset.univ) fun j _ => (hψμ j).const_mul ((W - U) i j)))).sub
      (((hL μ).mul (hL μ)).mul
        (HasDerivAt.sum (u := Finset.univ) fun j _ => (hψμ j).const_mul (C i j)))).sub
      (hEμ.mul (hψμ i))
    have h := hd.unique ((hasDerivAt_const μ (0 : ℂ)).congr_of_eventuallyEq
      (hbμ.mono fun ν hν => by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply]
        linear_combination hν i))
    simp only [Pi.mul_apply, Finset.sum_apply] at h
    linear_combination h
  have hψ0 := hψ.self_of_nhds
  have hE0 := hE.self_of_nhds
  have hsum : ∀ (M : Matrix ι ι ℂ) i, ∑ j, M i j * ψ 0 j = M i g := fun M i => by
    simp [hψ₀]
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_⟩
  · -- `a_g = 0`
    exact (hψ0 g).unique ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq
      (hnorm.mono fun ν hν => hν))
  · -- `b_g = 0`
    have hzero : ∀ᶠ μ in 𝓝 (0 : ℝ), ψ₁ μ g = 0 := by
      filter_upwards [hnorm.eventually_nhds, hψ] with μ hn hd
      exact (hd g).unique ((hasDerivAt_const μ (1 : ℂ)).congr_of_eventuallyEq
        (hn.mono fun ν hν => hν))
    have h2 : ψ₂ g = 0 := (hψ₁ g).unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
      (hzero.mono fun ν hν => hν))
    show ψ₂ g / 2 = 0
    rw [h2, zero_div]
  · -- linear equation: the first derivative at `0`
    have h := hG.self_of_nhds i
    simp only [Complex.ofReal_zero] at h
    rw [hsum (W - U) i, hψ₀ i, hE₀] at h
    linear_combination h
  · -- quadratic equation: the second derivative at `0`
    have hd2 := ((((hψ₁ i).const_mul (e i : ℂ)).add
      ((HasDerivAt.sum (u := Finset.univ) fun j _ => (hψ0 j).const_mul ((W - U) i j)).add
        ((hL 0).mul (HasDerivAt.sum (u := Finset.univ) fun j _ =>
          (hψ₁ j).const_mul ((W - U) i j))))).sub
      ((((hL 0).const_mul (2 : ℂ)).mul (HasDerivAt.sum (u := Finset.univ) fun j _ =>
          (hψ0 j).const_mul (C i j))).add
        (((hL 0).mul (hL 0)).mul (HasDerivAt.sum (u := Finset.univ) fun j _ =>
          (hψ₁ j).const_mul (C i j))))).sub
      ((hE₁.mul (hψ0 i)).add (hE0.mul (hψ₁ i)))
    have h := hd2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
      (hG.mono fun ν hν => by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply]
        linear_combination hν i))
    simp only [Pi.mul_apply, Finset.sum_apply, Complex.ofReal_zero] at h
    rw [hsum C i, hψ₀ i, hE₀] at h
    show (e i : ℂ) * (ψ₂ i / 2) + (∑ j, (W - U) i j * ψ₁ 0 j) - C i g =
      (e g : ℂ) * (ψ₂ i / 2) + E₁ 0 * ψ₁ 0 i + E₂ / 2 * (if i = g then 1 else 0)
    linear_combination h / 2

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
  have h := gorlingLevy_exchange e W U C g 0
    (glCoefficientEquations_of_branch e W U C g ψ ψ₁ ψ₂ Eb E₁ E₂ hbranch hnorm hψ₀ hE₀ hψ hE
      hψ₁ hE₁)
  linarith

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
    (E₂ / 2).re + (C g g).re = quadraticShift e (W - U) g :=
  gorlingLevy_gl2 e W U C g hGround hHerm
    (glCoefficientEquations_of_branch e W U C g ψ ψ₁ ψ₂ Eb E₁ E₂ hbranch hnorm hψ₀ hE₀ hψ hE
      hψ₁ hE₁)

end Coelestis.DFT
