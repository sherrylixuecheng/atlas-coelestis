import Mathlib.Analysis.CStarAlgebra.Matrix
import CoelestisShared.SimpleEigenpairBranchComplex
import Coelestis.DFT.GorlingLevyBranch

/-!
# DF-19 · Existence of the Görling–Levy eigenpair branch for a simple reference level (proof)

**Theory.** DF-19.4–.6 derive the Görling–Levy coefficient equations, the first-order energy and
the GL2 correlation coefficient from a twice-differentiable, intermediate-normalized eigenpair
branch of `H(λ) = diag e + λ(W − U) − λ²C` through the reference (Görling and Levy 1993, 1994).
Here the branch is shown to exist whenever the reference level `e_g` is simple, so the branch
hypotheses `hbranch`, `hnorm`, `hψ₀`, `hE₀`, `hψ`, `hE`, `hψ₁`, `hE₁` of DF-19.4–.6 are
discharged by the simplicity of `e_g` alone.

**Setting.** As in DF-19: a finite orthonormal Kohn–Sham eigenbasis `ι`, real energies `e`, the
reference `g`, and arbitrary complex matrices `W`, `U`, `C` (no Hermiticity is needed for the
branch: `H(0) = diag e` is Hermitian, and that is the only point where it is used).

**Assumptions (explicit hypotheses).** `hSimple : e i ≠ e g` for `i ≠ g` (DF-19.9); for the
GL2 corollary (DF-19.10), the hypotheses of DF-19.6: `hGround` (reference strictly lowest) and
`hHerm` (`W − U` Hermitian).

**Proof sketch.** Realify `H(λ)` as a polynomial family of real-linear operators on
`EuclideanSpace ℂ ι` and apply `Coelestis.Shared.exists_simple_eigenpair_branch_complex` with
`n = 2`, base point `λ = 0`, eigenvector `e_g`, and the coordinate functional at `g` as the
complex gauge (intermediate normalization `ψ_g = 1` fixes scale and phase). The eigen equation
gives `hbranch` row by row; `C²` regularity gives the first derivatives on a neighbourhood
(`contDiffAt_succ_iff_hasFDerivAt`) and second derivatives at `0`. The energy derivatives are
taken as `deriv Eb` and `deriv (deriv Eb) 0`.

**Not covered.** Existence of the density-preserving potentials `U`, `C` along the connection
(v-representability) and their additive-constant gauge; degenerate reference levels; uniqueness
of the branch (true locally by the implicit function theorem but not stated); higher orders; the
continuum problem.

Catalogue id: DF-19 (proposed propositions DF-19.9 and DF-19.10). Written by Claude Opus 5.5
medium.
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
  -- coordinates of the matrix action on `ℂ^ι`, as a real-linear operator
  have hAapply : ∀ (M : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) (i : ι),
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) M).restrictScalars ℝ x) i = ∑ j, M i j * x j := by
    intro M x i
    rfl
  have hsmul : ∀ (c : ℝ) (v : EuclideanSpace ℂ ι) (k : ι), (c • v) k = (c : ℂ) * v k := by
    intro c v k
    rfl
  -- the realified family `H(μ) = diag e + μ (W − U) − μ² C`
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ → (EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι),
      H = fun μ =>
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun i => (e i : ℂ))).restrictScalars ℝ +
          μ • (Matrix.toEuclideanCLM (𝕜 := ℂ) (W - U)).restrictScalars ℝ -
          μ ^ 2 • (Matrix.toEuclideanCLM (𝕜 := ℂ) C).restrictScalars ℝ :=
    ⟨_, rfl⟩
  have hHapply : ∀ (μ : ℝ) (x : EuclideanSpace ℂ ι) (i : ι), (H μ x) i =
      (e i : ℂ) * x i + (μ : ℂ) * (∑ j, (W - U) i j * x j) - (μ : ℂ) ^ 2 * (∑ j, C i j * x j) := by
    intro μ x i
    subst hHdef
    simp only [sub_apply, add_apply, smul_apply, PiLp.sub_apply, PiLp.add_apply, hsmul, hAapply,
      Complex.ofReal_pow]
    simp [Matrix.diagonal_apply]
  have hHc : ContDiffAt ℝ 2 H 0 := by
    subst hHdef
    fun_prop
  have hH0 : ∀ (x : EuclideanSpace ℂ ι) (i : ι), (H 0 x) i = (e i : ℂ) * x i := by
    intro x i
    rw [hHapply]
    simp
  -- hypotheses of the shared branch theorem at `λ = 0`
  set v₀ : EuclideanSpace ℂ ι := EuclideanSpace.single g (1 : ℂ) with hv₀def
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℂ ι => v g) h
    simp [hv₀def] at h1
  have hHerm : ∀ x y, ⟪H 0 x, y⟫_ℂ = ⟪x, H 0 y⟫_ℂ := by
    intro x y
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hH0, hH0]
    rw [RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_ofReal]; ring
  have hEig : H 0 v₀ = ((e g : ℝ) : ℂ) • v₀ := by
    ext i
    rw [hH0, PiLp.smul_apply, smul_eq_mul]
    by_cases hi : i = g
    · rw [hi]
    · simp [hv₀def, hi]
  have hSimple0 : ∀ w, H 0 w = ((e g : ℝ) : ℂ) • w → ∃ c : ℂ, w = c • v₀ := by
    intro w hw
    refine ⟨w g, ?_⟩
    ext i
    have hwi := congrArg (fun v : EuclideanSpace ℂ ι => v i) hw
    simp only [hH0, PiLp.smul_apply, smul_eq_mul] at hwi
    by_cases hi : i = g
    · rw [hi]
      simp [hv₀def]
    · have hne : (e i : ℂ) - e g ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hSimple i hi)
      have hw0 : w i = 0 :=
        (mul_eq_zero.mp (by linear_combination hwi : ((e i : ℂ) - e g) * w i = 0)).resolve_left
          hne
      simp [hv₀def, hw0, hi]
  have hℓ : (EuclideanSpace.proj g : EuclideanSpace ℂ ι →L[ℂ] ℂ) v₀ ≠ 0 := by
    simp [hv₀def]
  obtain ⟨Ψ, Eb, hΨ0, hEb0, hΨc, hEbc, hev⟩ :=
    exists_simple_eigenpair_branch_complex two_ne_zero hHc hv₀ hHerm hEig hSimple0
      (EuclideanSpace.proj g : EuclideanSpace ℂ ι →L[ℂ] ℂ) hℓ
  -- first derivatives on a neighbourhood, `C¹` at `0`
  obtain ⟨Ψ', ⟨s, hs, hΨ'⟩, hΨ'c⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp (hΨc.of_le (by norm_num))
  obtain ⟨Eb', ⟨sE, hsE, hEb'⟩, hEb'c⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp (hEbc.of_le (by norm_num))
  have hg : ContDiffAt ℝ ((1 : ℕ) : ℕ∞ω) (fun ν => Ψ' ν 1) 0 :=
    hΨ'c.clm_apply contDiffAt_const
  have hk : ContDiffAt ℝ ((1 : ℕ) : ℕ∞ω) (fun ν => Eb' ν 1) 0 :=
    hEb'c.clm_apply contDiffAt_const
  have heq : deriv Eb =ᶠ[𝓝 0] fun ν => Eb' ν 1 := by
    filter_upwards [hsE] with ν hν
    exact (hEb' ν hν).hasDerivAt.deriv
  refine ⟨fun μ i => Ψ μ i, fun μ i => Ψ' μ 1 i, fun i => deriv (fun ν => Ψ' ν 1) 0 i, Eb,
    ?_, ?_, ?_, hEb0, ?_, ?_, ?_, ?_⟩
  · -- `hbranch`: the eigen equation, row by row
    filter_upwards [hev] with μ hμ
    intro i
    have h := congrArg (fun v : EuclideanSpace ℂ ι => v i) hμ.1
    simp only [hHapply, PiLp.smul_apply, smul_eq_mul] at h
    exact h
  · -- `hnorm`: intermediate normalization from the complex gauge
    filter_upwards [hev] with μ hμ
    simpa [hv₀def] using hμ.2
  · -- `hψ₀`
    intro i
    show Ψ 0 i = if i = g then 1 else 0
    rw [hΨ0]
    simp [hv₀def]
  · -- `hψ`
    filter_upwards [hs] with μ hμ
    intro i
    exact hasDerivAt_euclideanSpace_apply (hΨ' μ hμ).hasDerivAt i
  · -- `hE`
    filter_upwards [hsE] with μ hμ
    exact (hEb' μ hμ).hasDerivAt.differentiableAt.hasDerivAt
  · -- `hψ₁`
    intro i
    exact hasDerivAt_euclideanSpace_apply ((hg.differentiableAt (by norm_num)).hasDerivAt) i
  · -- `hE₁`
    exact (((hk.differentiableAt (by norm_num)).hasDerivAt).congr_of_eventuallyEq
      heq).differentiableAt.hasDerivAt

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
  obtain ⟨ψ, ψ₁, ψ₂, Eb, hb, hn, hψ0, hE0, hψ, hE, hψ₁, hE₁⟩ :=
    gorlingLevy_branch_exists_of_simple e W U C g fun i hi => (hGround i hi).ne'
  exact ⟨ψ, Eb, hb, hn, hψ0, hE0, hE, hE₁,
    gorlingLevy_gl2_of_branch e W U C g hGround hHerm ψ ψ₁ ψ₂ Eb (deriv Eb) (deriv (deriv Eb) 0)
      hb hn hψ0 hE0 hψ hE hψ₁ hE₁⟩

end Coelestis.DFT
