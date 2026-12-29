import Mathlib.Analysis.Calculus.Deriv.Star
import Coelestis.DFT.GorlingLevyBranch

/-!
# DF-19 · The first-order density condition from a fixed-density eigenstate branch (proof)

**Theory.** Along the Görling–Levy adiabatic connection the ground-state density is held at its
Kohn–Sham value for every coupling strength `λ` (Görling and Levy 1993, 1994). DF-19.3 assumed
the first-order consequence of this constraint as the coefficient hypothesis
`hDensity : Re (U a)_g = 0`. Here that hypothesis is derived from the constraint itself: the
Hartree–exchange potential `U` is local, i.e. a real combination `U = ∑_r u_r N_r` of Hermitian
density observables `N_r`, and the normalized expectation of every `N_r` along the eigenstate
branch `ψ(λ)` stays at its `λ = 0` value.

**Setting.** As in DF-19: a finite orthonormal Kohn–Sham eigenbasis `ι`, the reference `g`, and a
state branch `ψ : ℝ → ι → ℂ` through `ψ(0) = e_g` in intermediate normalization. Density
observables are indexed by a finite type `κ` (for example the points of a real-space grid, with
`N_r` the density operator at `r` and `u_r` the potential value there).

**Assumptions (explicit hypotheses).**
* `hU`, `hNHerm`: `U = ∑_r u_r N_r` with real `u_r` and Hermitian `N_r` (locality of `U`).
* `hnorm`, `hψ₀`, `hψ`: intermediate normalization near `0`, `ψ(0) = e_g`, and differentiability
  of `ψ` at `0` with derivative `a`.
* `hFixed`: fixed density, `⟨ψ(λ)|N_r|ψ(λ)⟩ / ⟨ψ(λ)|ψ(λ)⟩ = ⟨ψ(0)|N_r|ψ(0)⟩ / ⟨ψ(0)|ψ(0)⟩` for
  `λ` near `0` and every `r`.

**Proof sketch.** Intermediate normalization gives `a_g = 0` and `⟨ψ|ψ⟩ ≥ |ψ_g|² = 1`, so the
fixed-density condition reads `⟨ψ|N_r ψ⟩ = c_r ⟨ψ|ψ⟩` near `0`. Differentiating at `0` gives
`conj (N_r a)_g + (N_r a)_g = c_r (conj a_g + a_g) = 0` (Hermiticity of `N_r`), i.e.
`Re (N_r a)_g = 0`; summing with the real weights `u_r` gives `Re (U a)_g = 0`.

**Not covered.** Existence of the density-preserving potential (v-representability), existence and
regularity of the eigenpair branch, the gauge (additive constant) of the potential, higher orders
and the continuum problem.

Catalogue id: DF-19 (proposed propositions DF-19.7 and DF-19.8). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open Filter FQChem.StatePrep.PerturbationTheory
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **DF-19.7 · First-order density condition from a fixed-density branch.** If the
Hartree–exchange potential is a real combination of Hermitian density observables whose normalized
expectations are constant along an intermediate-normalized state branch through the reference,
then the real first-order overlap with the potential vanishes: `Re (U a)_g = 0`. -/
theorem gorlingLevy_density_response_of_branch {κ : Type*} [Fintype κ] (g : ι)
    (N : κ → Matrix ι ι ℂ) (u : κ → ℝ) (U : Matrix ι ι ℂ)
    (hU : U = ∑ r, (u r : ℂ) • N r) (hNHerm : ∀ r, (N r).IsHermitian)
    (ψ : ℝ → ι → ℂ) (a : ι → ℂ)
    (hnorm : ∀ᶠ μ in 𝓝 (0 : ℝ), ψ μ g = 1)
    (hψ₀ : ∀ i, ψ 0 i = if i = g then 1 else 0)
    (hψ : ∀ i, HasDerivAt (fun ν => ψ ν i) (a i) 0)
    (hFixed : ∀ r, ∀ᶠ μ in 𝓝 (0 : ℝ),
      (star (ψ μ) ⬝ᵥ (N r).mulVec (ψ μ)) / (star (ψ μ) ⬝ᵥ ψ μ) =
        (star (ψ 0) ⬝ᵥ (N r).mulVec (ψ 0)) / (star (ψ 0) ⬝ᵥ ψ 0)) :
    (U.mulVec a g).re = 0 := by
  -- intermediate normalization: `a_g = 0`
  have hag : a g = 0 := (hψ g).unique ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq
    (hnorm.mono fun ν hν => hν))
  -- the norm is at least one where `ψ_g = 1`
  have hGne : ∀ μ, ψ μ g = 1 → star (ψ μ) ⬝ᵥ ψ μ ≠ 0 := by
    intro μ hμ hzero
    have hcast : star (ψ μ) ⬝ᵥ ψ μ = ((∑ i, Complex.normSq (ψ μ i) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.normSq_eq_conj_mul_self]
      rfl
    have hge : Complex.normSq (ψ μ g) ≤ ∑ i, Complex.normSq (ψ μ i) :=
      Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ g)
    rw [hμ, Complex.normSq_one] at hge
    rw [hcast] at hzero
    have := Complex.ofReal_eq_zero.mp hzero
    linarith
  -- derivative of `μ ↦ ∑ i, conj ψ_i (M ψ)_i` at `0`
  have hderiv : ∀ M : Matrix ι ι ℂ, HasDerivAt (fun μ => star (ψ μ) ⬝ᵥ M.mulVec (ψ μ))
      (∑ i, (star (a i) * M i g + star (ψ 0 i) * ∑ j, M i j * a j)) 0 := by
    intro M
    have h := HasDerivAt.sum (u := Finset.univ) fun i _ =>
      ((hψ i).star).mul (HasDerivAt.sum (u := Finset.univ) fun j _ => (hψ j).const_mul (M i j))
    refine HasDerivAt.congr_of_eventuallyEq (h.congr_deriv ?_) (Eventually.of_forall fun μ => ?_)
    · simp [hψ₀]
    · simp [dotProduct, Matrix.mulVec, Finset.sum_apply]
  have hr : ∀ r, ((N r).mulVec a g).re = 0 := by
    intro r
    set c := (star (ψ 0) ⬝ᵥ (N r).mulVec (ψ 0)) / (star (ψ 0) ⬝ᵥ ψ 0)
    have hFG : ∀ᶠ μ in 𝓝 (0 : ℝ),
        star (ψ μ) ⬝ᵥ (N r).mulVec (ψ μ) = c * (star (ψ μ) ⬝ᵥ (1 : Matrix ι ι ℂ).mulVec (ψ μ)) := by
      filter_upwards [hFixed r, hnorm] with μ hfix hn
      rw [Matrix.one_mulVec, show c = (star (ψ μ) ⬝ᵥ (N r).mulVec (ψ μ)) / (star (ψ μ) ⬝ᵥ ψ μ)
        from hfix.symm, div_mul_cancel₀ _ (hGne μ hn)]
    have hEq := (hderiv (N r)).unique (((hderiv 1).const_mul c).congr_of_eventuallyEq hFG)
    have hG0 : ∑ i, (star (a i) * (1 : Matrix ι ι ℂ) i g +
        star (ψ 0 i) * ∑ j, (1 : Matrix ι ι ℂ) i j * a j) = 0 := by
      simp [Matrix.one_apply, hψ₀]
      simp [Finset.sum_add_distrib, hag]
    rw [hG0, mul_zero] at hEq
    have hF0 : ∑ i, (star (a i) * N r i g + star (ψ 0 i) * ∑ j, N r i j * a j) =
        star ((N r).mulVec a g) + (N r).mulVec a g := by
      rw [Finset.sum_add_distrib]
      congr 1
      · simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hNHerm r).apply i g, mul_comm]
      · simp [hψ₀, Matrix.mulVec, dotProduct]
    rw [hF0] at hEq
    have hre := congrArg Complex.re hEq
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
    linarith
  subst hU
  have hexp : (∑ r, (u r : ℂ) • N r).mulVec a g = ∑ r, (u r : ℂ) * (N r).mulVec a g := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hexp, Complex.re_sum]
  exact Finset.sum_eq_zero fun r _ => by rw [Complex.re_ofReal_mul, hr r, mul_zero]

/-- **DF-19.8 · Second-order correlation from the interaction response along a fixed-density
branch.** For a twice-differentiable intermediate-normalized eigenpair branch of
`diag e + λ(W − U) − λ²C` through the reference, with `U` local and the density held fixed along
the branch, the GL2 sum over excited states equals the real interaction overlap with the
first-order state, `quadraticShift e (W − U) g = Re (W ψ'(0))_g`. This is DF-19.3 without its
coefficient hypotheses `hCoeff` and `hDensity`. -/
theorem gorlingLevy_gl2_eq_interaction_response_of_branch {κ : Type*} [Fintype κ]
    (e : ι → ℝ) (W U C : Matrix ι ι ℂ) (g : ι)
    (hGround : ∀ i, i ≠ g → e g < e i) (hHerm : (W - U).IsHermitian)
    (N : κ → Matrix ι ι ℂ) (u : κ → ℝ)
    (hU : U = ∑ r, (u r : ℂ) • N r) (hNHerm : ∀ r, (N r).IsHermitian)
    (ψ ψ₁ : ℝ → ι → ℂ) (ψ₂ : ι → ℂ) (Eb E₁ : ℝ → ℂ) (E₂ : ℂ)
    (hbranch : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i, (e i : ℂ) * ψ μ i +
      (μ : ℂ) * (∑ j, (W - U) i j * ψ μ j) - (μ : ℂ) ^ 2 * (∑ j, C i j * ψ μ j) =
        Eb μ * ψ μ i)
    (hnorm : ∀ᶠ μ in 𝓝 (0 : ℝ), ψ μ g = 1)
    (hψ₀ : ∀ i, ψ 0 i = if i = g then 1 else 0) (hE₀ : Eb 0 = e g)
    (hψ : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i, HasDerivAt (fun ν => ψ ν i) (ψ₁ μ i) μ)
    (hE : ∀ᶠ μ in 𝓝 (0 : ℝ), HasDerivAt Eb (E₁ μ) μ)
    (hψ₁ : ∀ i, HasDerivAt (fun ν => ψ₁ ν i) (ψ₂ i) 0)
    (hE₁ : HasDerivAt E₁ E₂ 0)
    (hFixed : ∀ r, ∀ᶠ μ in 𝓝 (0 : ℝ),
      (star (ψ μ) ⬝ᵥ (N r).mulVec (ψ μ)) / (star (ψ μ) ⬝ᵥ ψ μ) =
        (star (ψ 0) ⬝ᵥ (N r).mulVec (ψ 0)) / (star (ψ 0) ⬝ᵥ ψ 0)) :
    quadraticShift e (W - U) g = (W.mulVec (ψ₁ 0) g).re :=
  gorlingLevy_gl2_eq_interaction_response e W U C g hGround hHerm
    (glCoefficientEquations_of_branch e W U C g ψ ψ₁ ψ₂ Eb E₁ E₂ hbranch hnorm hψ₀ hE₀ hψ hE
      hψ₁ hE₁)
    (gorlingLevy_density_response_of_branch g N u U hU hNHerm ψ (ψ₁ 0) hnorm hψ₀
      hψ.self_of_nhds hFixed)

end Coelestis.DFT
