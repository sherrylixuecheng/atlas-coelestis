import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth eigenpair branch through a simple eigenvalue of a real symmetric operator

`exists_simple_eigenpair_branch`: let `H : P → (E →L[ℝ] E)` be a `C^n` family (`n ≠ 0`) of
operators on a finite-dimensional real inner-product space `E`, over a Banach parameter space
`P`. Suppose that at `p₀` the operator `H p₀` is symmetric, `v₀ ≠ 0` is an eigenvector with
eigenvalue `e₀`, and the `e₀`-eigenspace is the line spanned by `v₀` (a simple eigenvalue). Fix
any continuous linear functional `ℓ` with `ℓ v₀ ≠ 0` as gauge. Then there are `C^n` maps
`ψ : P → E` and `e : P → ℝ` with `ψ p₀ = v₀`, `e p₀ = e₀`, and, for `p` near `p₀`,
`H p (ψ p) = e p • ψ p` and `ℓ (ψ p) = ℓ v₀`.

Only symmetry at `p₀` is assumed. Symmetry for nearby `p` is not needed for the branch, so the
result also covers families that are symmetric only at the reference point.

Setting: finite dimension for `E` (so an injective endomorphism is invertible); `P` any real
Banach space. Assumptions are all explicit hypotheses: smoothness of `H` at `p₀`, the eigen
equation, symmetry at `p₀`, simplicity of `e₀`, and the gauge condition `ℓ v₀ ≠ 0`.

Not covered: complex Hermitian or non-normal operators (Floquet monodromies), degenerate
eigenvalues, and normalization by `‖ψ p‖ = 1` (normalize afterwards with `‖ψ p‖⁻¹ • ψ p`,
which is smooth near `p₀` since `ψ p₀ ≠ 0`).

Proof sketch: apply the implicit function theorem (`ContDiffAt.implicitFunction`) to
`F (p, v, λ) = (H p v - λ • v, ℓ v - ℓ v₀)`. Its partial derivative in `(v, λ)` at
`(p₀, v₀, e₀)` is `(w, μ) ↦ (H p₀ w - e₀ • w - μ • v₀, ℓ w)`. Pairing the first component with
`v₀` and using symmetry kills `H p₀ w - e₀ • w`, so `μ ⟪v₀, v₀⟫ = 0`, hence `μ = 0`; then `w` is
an `e₀`-eigenvector, so `w = c • v₀` by simplicity, and `ℓ w = 0` gives `c = 0`. An injective
endomorphism of the finite-dimensional space `E × ℝ` is a continuous linear equivalence.

Shared helper drafted for CB-15 (`Bonding.ElectrostaticForce`) and for later use by RS-10 and
DF-19 style eigenbranch hypotheses. Namespace `Coelestis.Shared`.
-/

set_option autoImplicit false

open Filter
open scoped Topology InnerProductSpace ContDiff

namespace Coelestis.Shared

/-- An injective continuous endomorphism of a finite-dimensional real normed space is
invertible as a continuous linear map. -/
theorem isInvertible_of_injective_finiteDimensional {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (T : V →L[ℝ] V)
    (hT : Function.Injective T) : T.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (T : V →ₗ[ℝ] V) hT).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Simple eigenpair branch.** A `C^n` family of operators that is symmetric at `p₀` with a
simple eigenvalue `e₀` (eigenvector `v₀`) has a `C^n` eigenpair branch `(ψ p, e p)` through
`(v₀, e₀)`, gauged by `ℓ (ψ p) = ℓ v₀`. -/
theorem exists_simple_eigenpair_branch {n : ℕ∞ω} (hn : n ≠ 0) {H : P → E →L[ℝ] E}
    {p₀ : P} (hH : ContDiffAt ℝ n H p₀) {v₀ : E} {e₀ : ℝ} (hv₀ : v₀ ≠ 0)
    (hSymm : ∀ x y, ⟪H p₀ x, y⟫_ℝ = ⟪x, H p₀ y⟫_ℝ) (hEig : H p₀ v₀ = e₀ • v₀)
    (hSimple : ∀ w, H p₀ w = e₀ • w → ∃ c : ℝ, w = c • v₀)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ v₀ ≠ 0) :
    ∃ ψ : P → E, ∃ e : P → ℝ, ψ p₀ = v₀ ∧ e p₀ = e₀ ∧
      ContDiffAt ℝ n ψ p₀ ∧ ContDiffAt ℝ n e p₀ ∧
      ∀ᶠ p in 𝓝 p₀, H p (ψ p) = e p • ψ p ∧ ℓ (ψ p) = ℓ v₀ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set u : P × (E × ℝ) := (p₀, (v₀, e₀)) with hu
  set F : P × (E × ℝ) → E × ℝ :=
    fun q => (H q.1 q.2.1 - q.2.2 • q.2.1, ℓ q.2.1 - ℓ v₀) with hFdef
  -- smoothness of the implicit equation
  have hpr : ContDiffAt ℝ n (fun q : P × (E × ℝ) => H q.1) u := hH.comp u contDiffAt_fst
  have hvr : ContDiffAt ℝ n (fun q : P × (E × ℝ) => q.2.1) u :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hlr : ContDiffAt ℝ n (fun q : P × (E × ℝ) => q.2.2) u :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hFc : ContDiffAt ℝ n F u :=
    ((hpr.clm_apply hvr).sub (hlr.smul hvr)).prodMk
      ((ℓ.contDiff.contDiffAt.comp u hvr).sub contDiffAt_const)
  -- its derivative
  have hc : HasFDerivAt (fun q : P × (E × ℝ) => H q.1)
      ((fderiv ℝ H p₀).comp (ContinuousLinearMap.fst ℝ P (E × ℝ))) u :=
    (hH.differentiableAt hn).hasFDerivAt.comp u hasFDerivAt_fst
  have hw : HasFDerivAt (fun q : P × (E × ℝ) => q.2.1)
      ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ P (E × ℝ))) u :=
    hasFDerivAt_snd.fst
  have hs : HasFDerivAt (fun q : P × (E × ℝ) => q.2.2)
      ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ P (E × ℝ))) u :=
    hasFDerivAt_snd.snd
  have hF : HasFDerivAt F _ u :=
    ((hc.clm_apply hw).sub (hs.smul hw)).prodMk
      ((ℓ.hasFDerivAt.comp u hw).sub_const (ℓ v₀))
  have hD : ∀ (w : E) (μ : ℝ),
      (fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ P (E × ℝ)) (w, μ) =
        (H p₀ w - (e₀ • w + μ • v₀), ℓ w) := by
    intro w μ
    rw [hF.fderiv]
    refine Prod.ext ?_ ?_ <;> simp [hu]
  -- the partial derivative in `(v, λ)` is injective, hence invertible
  have hInj : Function.Injective
      (fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ P (E × ℝ)) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨w, μ⟩ h0
    rw [hD] at h0
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp h0
    have hpair : ⟪v₀, H p₀ w⟫_ℝ = e₀ * ⟪v₀, w⟫_ℝ := by
      rw [← hSymm, hEig, real_inner_smul_left]
    have hinner : μ * ⟪v₀, v₀⟫_ℝ = 0 := by
      have h3 := congrArg (fun z => ⟪v₀, z⟫_ℝ) h1
      simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
        inner_zero_right] at h3
      linarith
    have hμ : μ = 0 :=
      (mul_eq_zero.mp hinner).resolve_right (inner_self_ne_zero.mpr hv₀)
    subst hμ
    have hw' : H p₀ w = e₀ • w := by
      rw [zero_smul, add_zero, sub_eq_zero] at h1
      exact h1
    obtain ⟨c, rfl⟩ := hSimple w hw'
    rw [map_smul, smul_eq_mul] at h2
    have hc0 : c = 0 := (mul_eq_zero.mp h2).resolve_right hℓ
    simp [hc0]
  have hInv := isInvertible_of_injective_finiteDimensional _ hInj
  have hFu : F u = 0 := by
    simp [hFdef, hu, hEig]
  have hφ0 : hFc.implicitFunction hn hInv p₀ = (v₀, e₀) :=
    hFc.implicitFunction_apply_self hn hInv
  have hφc : ContDiffAt ℝ n (hFc.implicitFunction hn hInv) p₀ :=
    hFc.contDiffAt_implicitFunction hn hInv
  refine ⟨fun p => (hFc.implicitFunction hn hInv p).1,
    fun p => (hFc.implicitFunction hn hInv p).2, ?_, ?_, hφc.fst, hφc.snd, ?_⟩
  · show (hFc.implicitFunction hn hInv p₀).1 = v₀
    rw [hφ0]
  · show (hFc.implicitFunction hn hInv p₀).2 = e₀
    rw [hφ0]
  · filter_upwards [hFc.eventually_apply_implicitFunction hn hInv] with p hp
    rw [hFu] at hp
    simp only [hFdef, Prod.mk_eq_zero, sub_eq_zero] at hp
    exact hp

/-- Normalized version: under the same hypotheses with `‖v₀‖ = 1`, there is a `C^n` branch of
unit eigenvectors through `v₀`. -/
theorem exists_simple_unit_eigenpair_branch {n : ℕ∞ω} (hn : n ≠ 0) {H : P → E →L[ℝ] E}
    {p₀ : P} (hH : ContDiffAt ℝ n H p₀) {v₀ : E} {e₀ : ℝ} (hv₀ : ‖v₀‖ = 1)
    (hSymm : ∀ x y, ⟪H p₀ x, y⟫_ℝ = ⟪x, H p₀ y⟫_ℝ) (hEig : H p₀ v₀ = e₀ • v₀)
    (hSimple : ∀ w, H p₀ w = e₀ • w → ∃ c : ℝ, w = c • v₀) :
    ∃ ψ : P → E, ∃ e : P → ℝ, ψ p₀ = v₀ ∧ e p₀ = e₀ ∧
      ContDiffAt ℝ n ψ p₀ ∧ ContDiffAt ℝ n e p₀ ∧
      ∀ᶠ p in 𝓝 p₀, H p (ψ p) = e p • ψ p ∧ ‖ψ p‖ = 1 := by
  have hv₀ne : v₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hv₀; exact zero_ne_one hv₀
  have hℓ : innerSL ℝ v₀ v₀ ≠ 0 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hv₀]; norm_num
  obtain ⟨φ, e, hφ0, he0, hφc, hec, hev⟩ :=
    exists_simple_eigenpair_branch hn hH hv₀ne hSymm hEig hSimple (innerSL ℝ v₀) hℓ
  have hφne : ∀ᶠ p in 𝓝 p₀, φ p ≠ 0 :=
    hφc.continuousAt.eventually_ne (by simpa [hφ0] using hv₀ne)
  have hnc : ContDiffAt ℝ n (fun p => ‖φ p‖) p₀ := hφc.norm ℝ (by simpa [hφ0] using hv₀ne)
  have hninv : ContDiffAt ℝ n (fun p => ‖φ p‖⁻¹) p₀ :=
    hnc.inv (by simp [hφ0, hv₀])
  refine ⟨fun p => ‖φ p‖⁻¹ • φ p, e, ?_, he0, hninv.smul hφc, hec, ?_⟩
  · show ‖φ p₀‖⁻¹ • φ p₀ = v₀
    rw [hφ0, hv₀, inv_one, one_smul]
  · filter_upwards [hev, hφne] with p hp hne
    refine ⟨?_, ?_⟩
    · rw [map_smul, hp.1, smul_comm]
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

end Coelestis.Shared
