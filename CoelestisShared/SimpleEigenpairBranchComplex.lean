import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import CoelestisShared.SimpleEigenpairBranch

/-!
# Smooth eigenpair branch through a simple eigenvalue of a complex Hermitian operator

`exists_simple_eigenpair_branch_complex`: let `E` be a finite-dimensional complex inner-product
space, `P` a real Banach space and `H : P → (E →L[ℝ] E)` a `C^n` family (`n ≠ 0`) of real-linear
operators on `E`. Suppose that at `p₀` the operator `H p₀` is Hermitian for the complex inner
product, `v₀ ≠ 0` is an eigenvector with real eigenvalue `e₀`, and every solution of
`H p₀ w = e₀ w` is a complex multiple of `v₀` (a simple eigenvalue). Fix a complex-linear
functional `ℓ` with `ℓ v₀ ≠ 0` as gauge. Then there are `C^n` maps `ψ : P → E` and `e : P → ℂ`
with `ψ p₀ = v₀`, `e p₀ = e₀` and, for `p` near `p₀`, `H p (ψ p) = e p • ψ p` and
`ℓ (ψ p) = ℓ v₀`.

**Why over `ℝ`.** The parameter of a physical family (a coupling `λ`) is real, and a family of
Hermitian matrices such as `diag e + λ V` with `V` Hermitian is not complex-analytic in a way
that keeps it Hermitian, so the implicit function theorem is applied over `ℝ` to the
realification: `E`, `ℂ` and `E →L[ℝ] E` are real Banach spaces (`NormedSpace.complexToReal`)
and `E × ℂ` is finite-dimensional over `ℝ`. Operators need only be real-linear; complex
linearity of `H p₀` follows from its Hermiticity and is never used for `p ≠ p₀`.

**Phase gauge.** Eigenvectors of a complex operator are fixed only up to a nonzero complex
factor, a scale and a phase. A real condition such as `‖ψ p‖ = 1` leaves the `U(1)` phase free,
and the linearized system is then singular. The complex condition `ℓ (ψ p) = ℓ v₀` is two real
equations, matching the two real unknowns of the complex eigenvalue `e p`, and fixes scale and
phase together. Intermediate normalization (`ψ_g = 1` in a basis) is the case
`ℓ = coordinate g`.

Assumptions are all explicit hypotheses: smoothness of `H` at `p₀`, the eigen equation,
Hermiticity at `p₀` only, simplicity of `e₀`, and the gauge condition `ℓ v₀ ≠ 0`. The eigenvalue
branch `e` is complex-valued; it is real wherever `H p` is Hermitian, which is not needed here.

Not covered: degenerate eigenvalues, non-normal operators at `p₀`, and infinite dimension.

Proof sketch: apply `ContDiffAt.implicitFunction` over `ℝ` to
`F (p, v, λ) = (H p v - λ • v, ℓ v - ℓ v₀)` on `P × (E × ℂ)`. Its partial derivative in `(v, λ)`
at `(p₀, v₀, e₀)` is `(w, μ) ↦ (H p₀ w - e₀ • w - μ • v₀, ℓ w)`. Pairing the first component
with `v₀` and using Hermiticity and the reality of `e₀` gives `μ ⟪v₀, v₀⟫ = 0`, so `μ = 0`;
then `w` is an `e₀`-eigenvector, `w = c • v₀` by simplicity, and `ℓ w = 0` gives `c = 0`.
An injective endomorphism of the finite-dimensional real space `E × ℂ` is invertible
(`isInvertible_of_injective_finiteDimensional`, from the real-symmetric module).

`hasDerivAt_euclideanSpace_apply` reads off coordinate derivatives of a curve in `ℂ^ι`.

Shared helper for the DF-19 Görling–Levy branch (complex Hermitian case). Namespace
`Coelestis.Shared`. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology InnerProductSpace ContDiff ComplexConjugate

namespace Coelestis.Shared

section Branch

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Simple eigenpair branch, complex Hermitian case.** A `C^n` family of real-linear operators
on a finite-dimensional complex inner-product space that is Hermitian at `p₀` with a simple real
eigenvalue `e₀` (eigenvector `v₀`) has a `C^n` eigenpair branch `(ψ p, e p)` through `(v₀, e₀)`,
gauged in scale and phase by the complex condition `ℓ (ψ p) = ℓ v₀`. -/
theorem exists_simple_eigenpair_branch_complex {n : ℕ∞ω} (hn : n ≠ 0) {H : P → E →L[ℝ] E}
    {p₀ : P} (hH : ContDiffAt ℝ n H p₀) {v₀ : E} {e₀ : ℝ} (hv₀ : v₀ ≠ 0)
    (hHerm : ∀ x y, ⟪H p₀ x, y⟫_ℂ = ⟪x, H p₀ y⟫_ℂ) (hEig : H p₀ v₀ = (e₀ : ℂ) • v₀)
    (hSimple : ∀ w, H p₀ w = (e₀ : ℂ) • w → ∃ c : ℂ, w = c • v₀)
    (ℓ : E →L[ℂ] ℂ) (hℓ : ℓ v₀ ≠ 0) :
    ∃ ψ : P → E, ∃ e : P → ℂ, ψ p₀ = v₀ ∧ e p₀ = e₀ ∧
      ContDiffAt ℝ n ψ p₀ ∧ ContDiffAt ℝ n e p₀ ∧
      ∀ᶠ p in 𝓝 p₀, H p (ψ p) = e p • ψ p ∧ ℓ (ψ p) = ℓ v₀ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  set u : P × (E × ℂ) := (p₀, (v₀, (e₀ : ℂ))) with hu
  set F : P × (E × ℂ) → E × ℂ :=
    fun q => (H q.1 q.2.1 - q.2.2 • q.2.1,
      ℓ.restrictScalars ℝ q.2.1 - ℓ.restrictScalars ℝ v₀) with hFdef
  -- smoothness of the implicit equation (over `ℝ`)
  have hpr : ContDiffAt ℝ n (fun q : P × (E × ℂ) => H q.1) u := hH.comp u contDiffAt_fst
  have hvr : ContDiffAt ℝ n (fun q : P × (E × ℂ) => q.2.1) u :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hlr : ContDiffAt ℝ n (fun q : P × (E × ℂ) => q.2.2) u :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hFc : ContDiffAt ℝ n F u :=
    ((hpr.clm_apply hvr).sub (hlr.smul hvr)).prodMk
      (((ℓ.restrictScalars ℝ).contDiff.contDiffAt.comp u hvr).sub contDiffAt_const)
  -- its derivative
  have hc : HasFDerivAt (fun q : P × (E × ℂ) => H q.1)
      ((fderiv ℝ H p₀).comp (ContinuousLinearMap.fst ℝ P (E × ℂ))) u :=
    (hH.differentiableAt hn).hasFDerivAt.comp u hasFDerivAt_fst
  have hw : HasFDerivAt (fun q : P × (E × ℂ) => q.2.1)
      ((ContinuousLinearMap.fst ℝ E ℂ).comp (ContinuousLinearMap.snd ℝ P (E × ℂ))) u :=
    hasFDerivAt_snd.fst
  have hs : HasFDerivAt (fun q : P × (E × ℂ) => q.2.2)
      ((ContinuousLinearMap.snd ℝ E ℂ).comp (ContinuousLinearMap.snd ℝ P (E × ℂ))) u :=
    hasFDerivAt_snd.snd
  have hF : HasFDerivAt F _ u :=
    ((hc.clm_apply hw).sub (hs.smul hw)).prodMk
      (((ℓ.restrictScalars ℝ).hasFDerivAt.comp u hw).sub_const (ℓ.restrictScalars ℝ v₀))
  have hD : ∀ (w : E) (μ : ℂ),
      (fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ P (E × ℂ)) (w, μ) =
        (H p₀ w - ((e₀ : ℂ) • w + μ • v₀), ℓ w) := by
    intro w μ
    rw [hF.fderiv]
    refine Prod.ext ?_ ?_ <;> simp [hu]
  -- the partial derivative in `(v, λ)` is injective, hence invertible
  have hInj : Function.Injective
      (fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ P (E × ℂ)) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨w, μ⟩ h0
    rw [hD] at h0
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp h0
    have hpair : ⟪v₀, H p₀ w⟫_ℂ = (e₀ : ℂ) * ⟪v₀, w⟫_ℂ := by
      rw [← hHerm, hEig, inner_smul_left, Complex.conj_ofReal]
    have h3 := congrArg (fun z => ⟪v₀, z⟫_ℂ) h1
    simp only [inner_sub_right, inner_add_right, inner_smul_right, inner_zero_right] at h3
    have hinner : μ * ⟪v₀, v₀⟫_ℂ = 0 := by linear_combination hpair - h3
    have hμ : μ = 0 :=
      (mul_eq_zero.mp hinner).resolve_right (inner_self_ne_zero.mpr hv₀)
    subst hμ
    have hw' : H p₀ w = (e₀ : ℂ) • w := by
      rw [zero_smul, add_zero, sub_eq_zero] at h1
      exact h1
    obtain ⟨c, rfl⟩ := hSimple w hw'
    rw [map_smul, smul_eq_mul] at h2
    have hc0 : c = 0 := (mul_eq_zero.mp h2).resolve_right hℓ
    simp [hc0]
  have hInv := isInvertible_of_injective_finiteDimensional _ hInj
  have hFu : F u = 0 := by
    simp [hFdef, hu, hEig]
  have hφ0 : hFc.implicitFunction hn hInv p₀ = (v₀, (e₀ : ℂ)) :=
    hFc.implicitFunction_apply_self hn hInv
  have hφc : ContDiffAt ℝ n (hFc.implicitFunction hn hInv) p₀ :=
    hFc.contDiffAt_implicitFunction hn hInv
  refine ⟨fun p => (hFc.implicitFunction hn hInv p).1,
    fun p => (hFc.implicitFunction hn hInv p).2, ?_, ?_, hφc.fst, hφc.snd, ?_⟩
  · show (hFc.implicitFunction hn hInv p₀).1 = v₀
    rw [hφ0]
  · show (hFc.implicitFunction hn hInv p₀).2 = (e₀ : ℂ)
    rw [hφ0]
  · filter_upwards [hFc.eventually_apply_implicitFunction hn hInv] with p hp
    rw [hFu] at hp
    simp only [hFdef, Prod.mk_eq_zero, sub_eq_zero, ContinuousLinearMap.coe_restrictScalars']
      at hp
    exact hp

end Branch

/-- Coordinates of a differentiable curve in `ℂ^ι` (the Euclidean space `EuclideanSpace ℂ ι`,
viewed over `ℝ`) are differentiable, with the coordinates of the derivative as derivatives. -/
theorem hasDerivAt_euclideanSpace_apply {ι : Type*} [Fintype ι] {f : ℝ → EuclideanSpace ℂ ι}
    {f' : EuclideanSpace ℂ ι} {x : ℝ} (hf : HasDerivAt f f' x) (i : ι) :
    HasDerivAt (fun t => f t i) (f' i) x := by
  exact ((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    x hf

end Coelestis.Shared
