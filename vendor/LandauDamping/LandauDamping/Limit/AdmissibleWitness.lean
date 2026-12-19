import LandauDamping.Limit.Admissible
import LandauDamping.Volterra.Resolvent.Perturbative.Witness
import LandauDamping.Base.FieldTrace.PullbackField.ChainRule

/-!
# The two admissibility classes are inhabited — degenerately, and nondegenerately

`run_acceleration.md` §7 and §8.4: a class without an inhabitation theorem closes nothing, and the
check belongs in the pass that *designs* the abstraction — this one — not in the first pass that
needs a real instance. This file does both halves.

## The degenerate half, which exists to be a warning

`equilibriumClass_zero` and `initialClass_zero` show that **both classes are satisfied by the
all-zero datum**. So any headline theorem quantifying over `Limit.EquilibriumClass` and
`Limit.InitialClass` proves nothing by itself: *the nondegeneracy conjunct is the headline's
obligation, not the class's.* That sentence is the point of the two theorems, and it is the same
finding that `run_acceleration.md` §7 records for `Nonlinear.MainData` (satisfied by the all-zero
datum twice) and for `Limit.ScatteringData` (`scatteringData_zero`).

## The nondegenerate half

`equilibriumClass_gaussian` exhibits a genuine equilibrium: the Gaussian velocity profile
`f̂⁰(η) = e^{-‖η‖²/2}` of `Volterra.Resolvent.witnessGaussian`, with the potential
`Ŵ(k) = ¼|k|^{-2}` of `Volterra.Resolvent.witnessPotential`, at `γ_W = 1`, `λ₀ = 1`,
`C_{f⁰} = e^{1/2}`, `C_W = ¼`. Four of the class's hypotheses are free from the landed
`Volterra.Resolvent.perturbative_hypotheses_nonvacuous` and its two component lemmas
(`measurable_witnessGaussian`, `norm_witnessGaussian_le`); the three that are new here are:

* **the moment family.** `ass:P07-f0`'s `IsVelocityMomentFamily` is a *naming* identity
  `∂^α_ζ â_0 = i^{|α|}â_α`, so the higher moments are forced: `f0 α k := 1_{k=0}·(−i)^{|α|}∂^α f̂⁰`
  (`gaussianMomentFamily`). Writing the mode cutoff as a **real scalar multiple** rather than an
  `if` is what makes `hf0vel` one application of `iteratedCoordDerivX_const_smul`, uniformly in `k`,
  with no case split and no `∂^α 0 = 0` lemma.
* **the derivative.** `gradf0hat` is `−e^{-‖ζ‖²/2}⟪ζ, ·⟫` as a real-linear functional into `ℂ`
  (`gaussianGrad`), from Mathlib's `hasStrictFDerivAt_norm_sq` through `Real.hasDerivAt_exp` and
  `Complex.ofRealCLM`.
* **the Gevrey/moment budget `hG0bd`.** `sup_ζ e^{λ₁⟨ζ⟩^{s★}}(‖f̂⁰‖ + ⟨ζ⟩‖∇f̂⁰‖) < ∞` is finite
  because `P.hsstar : s★ ≤ 1` makes the Gevrey factor sub-Gaussian. The bound taken here is
  explicit and elementary — `G₀ := 3e^{λ₁}e^{(λ₁+2)²/2}` — and needs no poly-times-exponential sup
  lemma: `⟨ζ⟩^{s★} ≤ ⟨ζ⟩ ≤ 1 + ‖ζ‖`, the bracket is `e^{-r²/2}(1 + r + r²)` with `r = ‖ζ‖`,
  `1 + r + r² ≤ 3e^{2r}` from three applications of `Real.add_one_le_exp`, and
  `(λ₁+2)r − r²/2 ≤ (λ₁+2)²/2` is `(r − (λ₁+2))² ≥ 0`.

## Disclosure — what the nondegenerate witness is and is not

**Still a hypothesis-set witness, not a physical Maxwellian.** Nothing here claims that
`e^{-‖η‖²/2}` is the velocity Fourier transform of a Vlasov equilibrium in this repository's own
sense, nor that `¼|k|^{-2}` is the Coulomb potential at this normalization;
`Perturbative/Witness.lean`'s module docstring says so, and
`_formalization/deferrals.yaml#MATH-P07-maxwellian` stays open. What *does* change is that entry's
scope: it records `GevreyScalarInequalities.exp_neg_sq_le_exp_neg_linear` as discharging the
`(P0-analytic)` half only, "and the Gevrey/moment half (`ass:P07-f0`) is untouched". The moment
family and the `hG0bd` budget above **are** that half, so the entry is restated, not closed.

## Interval and regime

No time variable and no `ε` anywhere; both statements are about a single equilibrium and a single
initial datum. `equilibriumClass_gaussian` holds in every dimension `d`, including `d = 0` — unlike
`perturbative_hypotheses_nonvacuous`, whose kernel-nondegeneracy conjunct needs `0 < d` to have a
nonzero mode. The nondegeneracy asserted here is of the *equilibrium*, `f⁰ ≢ 0`, which is visible
at `η = 0` in every dimension.

## Source

Inhabitation; no source label of its own. The hypothesis lists it inhabits are `ass:P07-f0`,
`ass:P10a-analytic`, `eq:P10a-star` and P13 H27–H31.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

variable {d : ℕ}

/-! ## The zero datum -/

/-- The all-zero moment family is a velocity-moment family: both sides of the naming identity
vanish. -/
theorem isVelocityMomentFamily_zero :
    IsVelocityMomentFamily (fun (_ : Fin d → ℕ) (_ : LatticeVec d)
      (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)) := by
  intro α k
  rw [iteratedCoordDerivX_zero_fun α]
  funext ζ
  simp

/-! ## Item C13 — the degenerate inhabitation, which exists to be a warning -/

/-- **`Limit.EquilibriumClass` is inhabited at the all-zero equilibrium.**

⚠ **This is a warning, not a result.** Together with `initialClass_zero` it says that *both* classes
the headline quantifies over are satisfied by the all-zero datum, so a headline of the form "for
every admissible equilibrium and every admissible initial datum, …" proves nothing by itself: the
nondegeneracy conjunct is the headline's obligation, not the class's. `run_acceleration.md` §8.4
requires this check in the pass that designs the abstraction, which is this one; landing it here is
what stops a later packet discovering it expensively. The nondegenerate inhabitation is
`equilibriumClass_gaussian`.

Faithfulness: exact (inhabitation; no source label). -/
noncomputable def equilibriumClass_zero (P : LDParameters d) (W : LatticeVec d → ℂ) {C_W : ℝ} :
    EquilibriumClass P W C_W
      (fun (_ : Fin d → ℕ) (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)) where
  f0hat := fun _ => 0
  gradf0hat := fun _ => 0
  G0 := 0
  C_f0 := 0
  lam0 := 1
  hf0hat := fun _ => rfl
  hf0vel := isVelocityMomentFamily_zero
  hf0hom := fun _ _ _ _ => rfl
  hgrad := fun _ => hasFDerivAt_const _ _
  hG0bd := by
    intro ζ
    simp
  hf0meas := measurable_const
  hC_f0 := le_rfl
  hlam0 := one_pos
  hf0dec := by
    intro η
    simp
  hstar := by
    have h : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    simpa using by nlinarith [h]

/-- **`Limit.InitialClassAt` is inhabited at the all-zero datum, at every admissible radius.**
Same warning as `equilibriumClass_zero`: read the two together.

Interval and regime: every `lam'` with `λ†(0) ≤ lam' ≤ λ₁`, which is `InitialClassAt`'s own
admissible radius window; `lam' = λ₁` is `Limit.initialClass_zero`.

Faithfulness: exact (inhabitation; no source label). -/
theorem initialClassAt_zero (P : LDParameters d) {lam' : ℝ}
    (hlo : lam P 0 ≤ lam') (hhi : lam' ≤ P.lam1) :
    InitialClassAt P lam'
      (fun (_ : Fin d → ℕ) (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)) where
  hlamlo := hlo
  hlamhi := hhi
  hvelin := isVelocityMomentFamily_zero
  hregin := by
    intro k
    have hfun : (fun ζ : X d =>
          ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k (xToEuclidean ζ) : ℝ) : ℂ)
            * (0 : ℂ))
        = fun _ : X d => (0 : ℂ) := by
      funext ζ
      ring
    rw [hfun]
    refine ⟨contDiff_const, ?_, ?_⟩
    · intro β _
      rw [iteratedCoordDerivX_zero_fun β]
      simp
    · intro β _
      rw [iteratedCoordDerivX_zero_fun β]
      simp
  hL2in := by
    intro k α _
    have hfun : (fun ξ : EuclideanSpace ℝ (Fin d) =>
          (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖(0 : ℂ)‖) ^ 2)
        = fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ) := by
      funext ξ
      simp
    rw [hfun]
    exact integrable_zero _ _ _
  hsmin := fun _ => contDiff_const
  hbddin := by
    intro k
    have hfun : (fun ξ : EuclideanSpace ℝ (Fin d) =>
          sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖(0 : ℂ)‖)
        = fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ) := by
      funext ξ
      simp
    rw [hfun, Set.range_const]
    exact bddAbove_singleton

/-- **`Limit.InitialClass` is inhabited at the all-zero datum**, at the source's own radius `λ₁`.

Faithfulness: exact (inhabitation; no source label). -/
theorem initialClass_zero (P : LDParameters d) :
    InitialClass P
      (fun (_ : Fin d → ℕ) (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)) :=
  initialClassAt_zero P (lam_zero_lt_lam1 P).le le_rfl

/-! ## Item C14 — the Gaussian equilibrium

### The moment family -/

/-- The mode cutoff of a spatially homogeneous equilibrium, as a **real scalar** rather than an
`if` on ℂ. Writing it this way is what lets `iteratedCoordDerivX_const_smul` handle both cases of
`hf0vel` at once. -/
noncomputable def zeroModeIndicator (k : LatticeVec d) : ℝ := if k = 0 then 1 else 0

@[simp] theorem zeroModeIndicator_zero : zeroModeIndicator (0 : LatticeVec d) = 1 := by
  rw [zeroModeIndicator, if_pos rfl]

theorem zeroModeIndicator_of_ne {k : LatticeVec d} (hk : k ≠ 0) : zeroModeIndicator k = 0 := by
  rw [zeroModeIndicator, if_neg hk]

/-- The Gaussian velocity profile, pulled back to the `X d` chart. -/
noncomputable def witnessGaussianX (d : ℕ) : X d → ℂ :=
  fun ζ => Volterra.Resolvent.witnessGaussian d (xToEuclidean ζ)

/-- **The velocity-moment family of the Gaussian equilibrium.**

`f0 α k := 1_{k=0}·(−i)^{|α|}·∂^α_ζ f̂⁰`, the unique family satisfying `ass:P07-f0`'s naming
identity `∂^α f̂⁰_0 = i^{|α|}f̂⁰_α` with the given zeroth moment (`i·(−i) = 1`). -/
noncomputable def gaussianMomentFamily (d : ℕ) : (Fin d → ℕ) → MixedCoeffField d d :=
  fun α k => zeroModeIndicator k •
    fun η : EuclideanSpace ℝ (Fin d) =>
      (-Complex.I) ^ (∑ i, α i) * iteratedCoordDerivX α (witnessGaussianX d) (euclideanToX η)

theorem gaussianMomentFamily_apply (α : Fin d → ℕ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    gaussianMomentFamily d α k η
      = zeroModeIndicator k •
          ((-Complex.I) ^ (∑ i, α i)
            * iteratedCoordDerivX α (witnessGaussianX d) (euclideanToX η)) := rfl

/-! ### Smoothness of the profile -/

/-- The Gaussian velocity profile is smooth on the velocity fibre: `‖·‖²` is smooth on an
inner-product space (`contDiff_norm_sq`, no differentiability issue at the origin because the norm
is squared), `Real.exp` is smooth, and `Complex.ofRealCLM` is linear. -/
theorem contDiff_witnessGaussian (d : ℕ) :
    ContDiff ℝ ∞ (Volterra.Resolvent.witnessGaussian d) := by
  have hsq : ContDiff ℝ ∞ (fun η : EuclideanSpace ℝ (Fin d) => ‖η‖ ^ 2) :=
    contDiff_norm_sq (𝕜 := ℝ)
  have harg : ContDiff ℝ ∞ (fun η : EuclideanSpace ℝ (Fin d) => -(‖η‖ ^ 2 / 2)) :=
    (hsq.div_const 2).neg
  have hexp : ContDiff ℝ ∞
      (fun η : EuclideanSpace ℝ (Fin d) => Real.exp (-(‖η‖ ^ 2 / 2))) :=
    Real.contDiff_exp.comp harg
  have hC : ContDiff ℝ ∞
      (fun η : EuclideanSpace ℝ (Fin d) => ((Real.exp (-(‖η‖ ^ 2 / 2)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hexp
  exact hC

/-- The same, in the `X d` chart: composition with the re-norming continuous linear equivalence. -/
theorem contDiff_witnessGaussianX (d : ℕ) : ContDiff ℝ ∞ (witnessGaussianX d) :=
  (contDiff_witnessGaussian d).comp (piLpCLE d).symm.contDiff

/-! ### `ass:P07-f0`'s naming identity -/

/-- The zeroth moment of `gaussianMomentFamily` at the zero mode **is** the Gaussian profile. -/
theorem gaussianMomentFamily_zero_zero (η : EuclideanSpace ℝ (Fin d)) :
    gaussianMomentFamily d 0 0 η = Volterra.Resolvent.witnessGaussian d η := by
  have hz : iteratedCoordDerivX (0 : Fin d → ℕ) (witnessGaussianX d) = witnessGaussianX d :=
    iteratedCoordDerivX_zero _
  rw [gaussianMomentFamily_apply]
  simp only [zeroModeIndicator_zero]
  have hsum : (∑ i : Fin d, (0 : Fin d → ℕ) i) = 0 := by simp
  rw [hsum, pow_zero, one_mul, hz, witnessGaussianX, xToEuclidean_euclideanToX]
  simp

/-- **`ass:P07-f0` for the Gaussian equilibrium.**

At every mode, `∂^α_ζ(f0 0 k) = i^{|α|}(f0 α k)`. The mode cutoff is a real scalar, so it passes
through the derivative by `iteratedCoordDerivX_const_smul` — one application, no case split — and
what remains is `i^{|α|}(−i)^{|α|} = 1`. -/
theorem isVelocityMomentFamily_gaussian :
    IsVelocityMomentFamily (gaussianMomentFamily d) := by
  intro α k
  have hz : iteratedCoordDerivX (0 : Fin d → ℕ) (witnessGaussianX d) = witnessGaussianX d :=
    iteratedCoordDerivX_zero _
  have hfun : (fun ζ : X d => gaussianMomentFamily d 0 k (xToEuclidean ζ))
      = zeroModeIndicator k • witnessGaussianX d := by
    funext ζ
    rw [gaussianMomentFamily_apply]
    have hsum : (∑ i : Fin d, (0 : Fin d → ℕ) i) = 0 := by simp
    rw [hsum, pow_zero, one_mul, hz, euclideanToX_xToEuclidean]
    rfl
  rw [hfun]
  refine (iteratedCoordDerivX_const_smul α (zeroModeIndicator k)
    (contDiff_witnessGaussianX d)).trans ?_
  funext ζ
  rw [gaussianMomentFamily_apply, euclideanToX_xToEuclidean]
  have hIunit : (Complex.I ^ (∑ i, α i)) * ((-Complex.I) ^ (∑ i, α i)) = 1 := by
    rw [← mul_pow]
    have : Complex.I * -Complex.I = 1 := by
      rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [this, one_pow]
  simp only [Pi.smul_apply, Complex.real_smul]
  calc ((zeroModeIndicator k : ℝ) : ℂ) * iteratedCoordDerivX α (witnessGaussianX d) ζ
      = ((Complex.I ^ (∑ i, α i)) * ((-Complex.I) ^ (∑ i, α i)))
          * (((zeroModeIndicator k : ℝ) : ℂ)
              * iteratedCoordDerivX α (witnessGaussianX d) ζ) := by
        rw [hIunit, one_mul]
    _ = Complex.I ^ (∑ i, α i)
          * (((zeroModeIndicator k : ℝ) : ℂ)
              * ((-Complex.I) ^ (∑ i, α i)
                  * iteratedCoordDerivX α (witnessGaussianX d) ζ)) := by ring

/-! ### The derivative of the Gaussian profile -/

/-- **The Fréchet derivative of `f̂⁰(η) = e^{-‖η‖²/2}`**, as a real-linear functional into `ℂ`:

`∇f̂⁰(ζ)·h = −e^{-‖ζ‖²/2}⟪ζ, h⟫` . -/
noncomputable def gaussianGrad (d : ℕ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  fun ζ => Complex.ofRealCLM.comp ((-Real.exp (-(‖ζ‖ ^ 2 / 2))) • innerSL ℝ ζ)

theorem hasFDerivAt_witnessGaussian (d : ℕ) (ζ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (Volterra.Resolvent.witnessGaussian d) (gaussianGrad d ζ) ζ := by
  have hsq : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin d) => ‖η‖ ^ 2)
      (2 • innerSL ℝ ζ) ζ := (hasStrictFDerivAt_norm_sq ζ).hasFDerivAt
  have harg : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin d) => -(‖η‖ ^ 2 / 2))
      (-innerSL ℝ ζ) ζ := by
    have h1 : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin d) => ‖η‖ ^ 2 / 2)
        ((2 : ℝ)⁻¹ • (2 • innerSL ℝ ζ)) ζ := by
      have := hsq.const_smul ((2 : ℝ)⁻¹)
      simpa [div_eq_inv_mul, Pi.smul_def] using this
    have h2 := h1.neg
    refine h2.congr_fderiv ?_
    ext y
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hcomp : HasFDerivAt
      (fun η : EuclideanSpace ℝ (Fin d) => Real.exp (-(‖η‖ ^ 2 / 2)))
      (Real.exp (-(‖ζ‖ ^ 2 / 2)) • (-innerSL ℝ ζ)) ζ := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (-(‖ζ‖ ^ 2 / 2))).comp_hasFDerivAt ζ harg
  have hC : HasFDerivAt
      (fun η : EuclideanSpace ℝ (Fin d) => ((Real.exp (-(‖η‖ ^ 2 / 2)) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (Real.exp (-(‖ζ‖ ^ 2 / 2)) • (-innerSL ℝ ζ))) ζ :=
    Complex.ofRealCLM.hasFDerivAt.comp ζ hcomp
  refine hC.congr_fderiv ?_
  ext y
  simp only [gaussianGrad, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  congr 1
  ring

/-- `‖f̂⁰(ζ)‖ = e^{-‖ζ‖²/2}`. -/
theorem norm_witnessGaussian (d : ℕ) (η : EuclideanSpace ℝ (Fin d)) :
    ‖Volterra.Resolvent.witnessGaussian d η‖ = Real.exp (-(‖η‖ ^ 2 / 2)) := by
  rw [Volterra.Resolvent.witnessGaussian_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos _).le]

/-- `‖∇f̂⁰(ζ)‖ ≤ e^{-‖ζ‖²/2}‖ζ‖`, by Cauchy–Schwarz on the inner-product functional. -/
theorem norm_gaussianGrad_le (d : ℕ) (ζ : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianGrad d ζ‖ ≤ Real.exp (-(‖ζ‖ ^ 2 / 2)) * ‖ζ‖ := by
  rw [gaussianGrad]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have h1 : ‖(Complex.ofRealCLM.comp ((-Real.exp (-(‖ζ‖ ^ 2 / 2))) • innerSL ℝ ζ)) y‖
      = Real.exp (-(‖ζ‖ ^ 2 / 2)) * |(innerSL ℝ ζ) y| := by
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.ofRealCLM_apply, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_neg]
    rw [abs_of_nonneg (Real.exp_pos _).le]
  have h2 : |(innerSL ℝ ζ) y| ≤ ‖ζ‖ * ‖y‖ := by
    simpa using abs_real_inner_le_norm ζ y
  rw [h1]
  calc Real.exp (-(‖ζ‖ ^ 2 / 2)) * |(innerSL ℝ ζ) y|
      ≤ Real.exp (-(‖ζ‖ ^ 2 / 2)) * (‖ζ‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp (-(‖ζ‖ ^ 2 / 2)) * ‖ζ‖ * ‖y‖ := by ring

/-! ### The Gevrey/moment budget -/

/-- The explicit budget of `equilibriumClass_gaussian`. -/
noncomputable def gaussianG0 (P : LDParameters d) : ℝ :=
  3 * Real.exp P.lam1 * Real.exp ((P.lam1 + 2) ^ 2 / 2)

/-- `1 + r + r² ≤ 3e^{2r}` for `r ≥ 0` — three applications of `Real.add_one_le_exp`, no
poly-times-exponential sup lemma. -/
theorem poly_le_three_exp {r : ℝ} (hr : 0 ≤ r) : 1 + r + r ^ 2 ≤ 3 * Real.exp (2 * r) := by
  have hexp2 : Real.exp (2 * r) = Real.exp r * Real.exp r := by
    rw [← Real.exp_add]; ring_nf
  have her : r + 1 ≤ Real.exp r := Real.add_one_le_exp r
  have hpos : (0 : ℝ) < Real.exp r := Real.exp_pos r
  rw [hexp2]
  nlinarith [her, hpos, sq_nonneg r]

/-- **P13 H9 / `ass:P07-f0`'s Gevrey budget for the Gaussian equilibrium.**

`e^{λ₁⟨ζ⟩^{s★}}(‖f̂⁰‖ + ⟨ζ⟩‖∇f̂⁰‖) ≤ 3e^{λ₁}e^{(λ₁+2)²/2}`, uniformly in `ζ`.

The chain: `⟨ζ⟩^{s★} ≤ ⟨ζ⟩` (from `P.hsstar : s★ ≤ 1` and `1 ≤ ⟨ζ⟩`), `⟨ζ⟩ ≤ 1 + r`, the bracket is
at most `e^{-r²/2}(1 + r + r²)`, `1 + r + r² ≤ 3e^{2r}`, and
`(λ₁+2)r − r²/2 ≤ (λ₁+2)²/2` because `(r − (λ₁+2))² ≥ 0`. -/
theorem gaussian_hG0bd (P : LDParameters d) (ζ : EuclideanSpace ℝ (Fin d)) :
    Real.exp (P.lam1 * jbr ζ ^ P.sstar)
        * (‖Volterra.Resolvent.witnessGaussian d ζ‖ + jbr ζ * ‖gaussianGrad d ζ‖)
      ≤ gaussianG0 P := by
  have hr0 : (0 : ℝ) ≤ ‖ζ‖ := norm_nonneg ζ
  have hlam1 : (0 : ℝ) ≤ P.lam1 := zero_le_lam1 P
  have hb1 : (1 : ℝ) ≤ jbr ζ := one_le_jbr ζ
  have hexpneg : (0 : ℝ) < Real.exp (-(‖ζ‖ ^ 2 / 2)) := Real.exp_pos _
  -- the bracket `⟨ζ⟩ ≤ 1 + ‖ζ‖`
  have hbr : jbr ζ ≤ 1 + ‖ζ‖ := by
    have hsq : (1 : ℝ) + ‖ζ‖ ^ 2 ≤ (1 + ‖ζ‖) ^ 2 := by nlinarith
    calc jbr ζ = Real.sqrt (1 + ‖ζ‖ ^ 2) := rfl
      _ ≤ Real.sqrt ((1 + ‖ζ‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 + ‖ζ‖ := Real.sqrt_sq (by linarith)
  -- the Gevrey factor
  have hrpow : jbr ζ ^ P.sstar ≤ jbr ζ := by
    have h := Real.rpow_le_rpow_of_exponent_le hb1 P.hsstar
    rwa [Real.rpow_one] at h
  have hgev : Real.exp (P.lam1 * jbr ζ ^ P.sstar) ≤ Real.exp (P.lam1 * (1 + ‖ζ‖)) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlam1)
    linarith
  -- the bracket
  have hbracket : ‖Volterra.Resolvent.witnessGaussian d ζ‖ + jbr ζ * ‖gaussianGrad d ζ‖
      ≤ Real.exp (-(‖ζ‖ ^ 2 / 2)) * (1 + ‖ζ‖ + ‖ζ‖ ^ 2) := by
    have h1 : ‖Volterra.Resolvent.witnessGaussian d ζ‖ = Real.exp (-(‖ζ‖ ^ 2 / 2)) :=
      norm_witnessGaussian d ζ
    have h2 : jbr ζ * ‖gaussianGrad d ζ‖
        ≤ (1 + ‖ζ‖) * (Real.exp (-(‖ζ‖ ^ 2 / 2)) * ‖ζ‖) := by
      refine mul_le_mul hbr (norm_gaussianGrad_le d ζ) (norm_nonneg _) (by linarith)
    rw [h1]
    nlinarith [h2, hexpneg]
  -- assemble
  have hbrnn : (0 : ℝ) ≤ Real.exp (-(‖ζ‖ ^ 2 / 2)) * (1 + ‖ζ‖ + ‖ζ‖ ^ 2) := by positivity
  have hstep : Real.exp (P.lam1 * jbr ζ ^ P.sstar)
        * (‖Volterra.Resolvent.witnessGaussian d ζ‖ + jbr ζ * ‖gaussianGrad d ζ‖)
      ≤ Real.exp (P.lam1 * (1 + ‖ζ‖))
          * (Real.exp (-(‖ζ‖ ^ 2 / 2)) * (1 + ‖ζ‖ + ‖ζ‖ ^ 2)) := by
    refine mul_le_mul hgev hbracket ?_ (Real.exp_pos _).le
    have := norm_nonneg (Volterra.Resolvent.witnessGaussian d ζ)
    have h2 : (0 : ℝ) ≤ jbr ζ * ‖gaussianGrad d ζ‖ :=
      mul_nonneg (jbr_pos ζ).le (norm_nonneg _)
    linarith
  refine le_trans hstep ?_
  -- the poly-times-exponential step, done by hand
  have hpoly := poly_le_three_exp hr0
  have hmid : Real.exp (P.lam1 * (1 + ‖ζ‖))
        * (Real.exp (-(‖ζ‖ ^ 2 / 2)) * (1 + ‖ζ‖ + ‖ζ‖ ^ 2))
      ≤ Real.exp (P.lam1 * (1 + ‖ζ‖))
          * (Real.exp (-(‖ζ‖ ^ 2 / 2)) * (3 * Real.exp (2 * ‖ζ‖))) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly hexpneg.le)
      (Real.exp_pos _).le
  refine le_trans hmid ?_
  have hcollect : Real.exp (P.lam1 * (1 + ‖ζ‖))
        * (Real.exp (-(‖ζ‖ ^ 2 / 2)) * (3 * Real.exp (2 * ‖ζ‖)))
      = 3 * Real.exp P.lam1
          * Real.exp (P.lam1 * ‖ζ‖ + 2 * ‖ζ‖ - ‖ζ‖ ^ 2 / 2) := by
    rw [show (3 : ℝ) * Real.exp P.lam1 * Real.exp (P.lam1 * ‖ζ‖ + 2 * ‖ζ‖ - ‖ζ‖ ^ 2 / 2)
        = 3 * (Real.exp P.lam1 * Real.exp (P.lam1 * ‖ζ‖ + 2 * ‖ζ‖ - ‖ζ‖ ^ 2 / 2)) by ring,
      ← Real.exp_add]
    rw [show Real.exp (P.lam1 * (1 + ‖ζ‖)) * (Real.exp (-(‖ζ‖ ^ 2 / 2))
        * (3 * Real.exp (2 * ‖ζ‖)))
        = 3 * (Real.exp (P.lam1 * (1 + ‖ζ‖)) * Real.exp (-(‖ζ‖ ^ 2 / 2))
            * Real.exp (2 * ‖ζ‖)) by ring,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rw [hcollect, gaussianG0]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [sq_nonneg (‖ζ‖ - (P.lam1 + 2))]

/-! ### The nondegenerate inhabitation -/

/-- **`Limit.EquilibriumClass` is inhabited nondegenerately.**

At `Ŵ = ¼|k|^{-2}` (`witnessPotential`, `ass:P00-potential` with equality at `C_W = ¼`, `γ_W = 1`)
and `f̂⁰(η) = e^{-‖η‖²/2}` (`witnessGaussian`, `ass:P10a-analytic` at `λ₀ = 1`,
`C_{f⁰} = e^{1/2}`), with `f0` the forced moment family `gaussianMomentFamily`, all fifteen fields
of the class hold, `EC.f0hat` is the Gaussian, and the equilibrium is **not** the zero one.

Faithfulness: exact (inhabitation; no source label).

**Disclosure**: this is a witness for the *hypothesis set*, not the physical Maxwellian; see the
module docstring and `_formalization/deferrals.yaml#MATH-P07-maxwellian`, which the moment family
and `gaussian_hG0bd` partially discharge (its Gevrey/moment half) without closing. -/
theorem equilibriumClass_gaussian (P : LDParameters d) :
    ∃ (f0 : (Fin d → ℕ) → MixedCoeffField d d)
      (EC : EquilibriumClass P (Volterra.Resolvent.witnessPotential d) (1 / 4) f0),
      EC.f0hat = Volterra.Resolvent.witnessGaussian d ∧ f0 0 0 ≠ 0 := by
  refine ⟨gaussianMomentFamily d,
    { f0hat := Volterra.Resolvent.witnessGaussian d
      gradf0hat := gaussianGrad d
      G0 := gaussianG0 P
      C_f0 := Real.exp (1 / 2)
      lam0 := 1
      hf0hat := fun v => (gaussianMomentFamily_zero_zero v).symm
      hf0vel := isVelocityMomentFamily_gaussian
      hf0hom := ?_
      hgrad := hasFDerivAt_witnessGaussian d
      hG0bd := gaussian_hG0bd P
      hf0meas := Volterra.Resolvent.measurable_witnessGaussian d
      hC_f0 := (Real.exp_pos _).le
      hlam0 := one_pos
      hf0dec := by
        intro η
        simpa using Volterra.Resolvent.norm_witnessGaussian_le η
      hstar := ?_ }, rfl, ?_⟩
  · intro α k hk η
    rw [gaussianMomentFamily_apply, zeroModeIndicator_of_ne hk]
    simp
  · have h : Real.exp (1 / 2 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    nlinarith [h]
  · intro hcon
    have h0 : gaussianMomentFamily d 0 0 0 = 0 := by rw [hcon]; rfl
    rw [gaussianMomentFamily_zero_zero, Volterra.Resolvent.witnessGaussian_apply] at h0
    have hone : Real.exp (-(‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 / 2)) = 1 := by
      simp
    rw [hone] at h0
    exact one_ne_zero (Complex.ofReal_eq_zero.mp h0)

end Limit

end LandauDamping
