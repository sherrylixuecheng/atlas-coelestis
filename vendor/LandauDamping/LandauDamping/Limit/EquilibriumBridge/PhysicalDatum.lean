import LandauDamping.Limit.EquilibriumBridge.GaussianTails
import LandauDamping.Base.FieldTrace.FieldBound.Assembly

/-!
# `Limit.AnalyticMomentDatum` is inhabited — the Gaussian equilibrium

`Limit.equilibriumClass_of_analyticMomentDatum` (`Limit/EquilibriumBridge.lean`) is conditional on
`Limit.AnalyticMomentDatum`, and until this file nothing in the repository showed that bundle to be
satisfiable. **That is a vacuity risk, not merely an incompleteness**, and this repository has been
bitten by one before — `Limit/AdmissibleWitness.lean`'s own docstring records that both
admissibility classes are satisfied by the all-zero datum, so a class without a *nondegenerate*
inhabitation theorem closes nothing.

`Limit.analyticMomentDatum_gaussian` supplies all four fields at the landed Gaussian moment family
`Limit.gaussianMomentFamily` (`f̂⁰(η) = e^{-‖η‖²/2}`), for **every** Sobolev order `q` and **every**
radius `0 ≤ λ₀`, and `Limit.gaussianMomentFamily_zero_zero_ne_zero` is the nondegeneracy:
`f⁰ ≠ 0`. So the bridge theorem is not vacuous, and its conclusion is reached at a datum whose
zeroth moment is a genuine Gaussian rather than `0`.

## What each field costs

* `hvel` (the naming equation at two levels) — `gaussianMomentFamily` is *defined* as
  `1_{k=0}·(−i)^{|β|}∂^β f̂⁰`, so both levels are the additivity
  `∂^α(∂^β f̂⁰) = ∂^{α+β} f̂⁰` (`iteratedCoordDerivX_witnessGaussianX_add`) together with
  `i^{|α|}(−i)^{|α|} = 1`. The landed `Limit.isVelocityMomentFamily_gaussian` is the `β = 0` level;
  the second level is new here and is what the datum's `hvelShift` needs.
* `hhom` — the mode cutoff, one `rw`.
* `hreg` (the `S3RegX` bundle for `e^{λ₀⟨η⟩}·f⁰`) — **the only analytic content**, and the field
  the R3 packet could not supply. Leibniz (`CoordSobolev.norm_iteratedCoordDerivX_mul_le`) against
  the landed weight-derivative bound
  (`CylinderFourier.norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le`, which bounds `∂^δ Ψ`
  by `Ψ` itself) reduces every derivative of the product to a finite sum of
  `e^{λ₀⟨ζ⟩}‖∂^μ f̂⁰(ζ)‖`, and `EquilibriumBridge/GaussianTails.lean` puts each of those in
  `L¹ ∩ L²`. `hreg`'s hypothesis `|β| ≤ 1` is **not used**: the bundle holds at every `β`.
* `hL2` — the `e^{λ₀‖ξ‖}`-weighted `L²` bound, transported to the chart along the
  measure-preserving re-norming and then dominated by `e^{λ₀⟨ζ⟩}` (`norm_le_jbr`).

## Interval and regime

No time variable, no `ε`, no `LDParameters`. Every dimension `d` (including `d = 0`), every
`q : ℕ`, every radius `0 ≤ λ₀`, every mode. **No radius is spent and no smallness is assumed**: a
Gaussian beats every exponential-linear weight, which is why the witness exists at cleanLD's own
`λ₀`. What the witness does *not* claim is that its `physicalMomentSum` is below `bridgeDelta0` —
that is the source's own smallness hypothesis on `f⁰`, carried by the constructor, and it is a
statement about a *scaled* equilibrium rather than about inhabitation.
`EquilibriumBridge/SmallGaussian.lean` supplies that scaling and, with it,
`Limit.nonempty_equilibriumClass_nondegenerate` — the whole hypothesis list of the constructor
satisfied at once, at a nonzero zeroth moment.

## Faithfulness

`exact`, as an inhabitation witness with no source label — the convention this repository already
uses for `Limit.unregProfileSolution_of_zeroMode`/`Limit.unregProfileSolution_zero`
(`Limit/Profile/Unreg.lean`) and for `Limit.equilibriumClass_gaussian`
(`Limit/AdmissibleWitness.lean`).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff

variable {d : ℕ}

/-! ## Two general-purpose steps

Both are recorded on `_formalization/deferrals.yaml#PROM-R3-equilibrium-bridge-general` as
base-layer material kept in the paper layer for now: `iteratedCoordDerivX_const_mul_complex`
belongs beside `FieldTrace.iteratedCoordDerivX_const_smul` in
`Base/FieldTrace/PullbackField/ChainRule.lean`, and `s3RegX_zero_fun` beside `FieldTrace.S3RegX`
itself. -/

/-- **A complex constant passes through the multi-index coordinate derivative.** The landed
`FieldTrace.iteratedCoordDerivX_const_smul` carries a *real* scalar only; multiplication by `c : ℂ`
is the continuous `ℝ`-linear map `c • id`, so `FieldTrace.iteratedCoordDerivX_clm` gives this at
once. Regime: every `d`, `α`, `c`, `C^∞` factor. -/
theorem iteratedCoordDerivX_const_mul_complex (α : Fin d → ℕ) (c : ℂ) {G : X d → ℂ}
    (hG : ContDiff ℝ ∞ G) :
    iteratedCoordDerivX α (fun ζ => c * G ζ) = fun ζ => c * iteratedCoordDerivX α G ζ := by
  funext ζ
  have h := iteratedCoordDerivX_clm (c • ContinuousLinearMap.id ℝ ℂ) hG α ζ
  simpa [smul_eq_mul] using h

/-- The finite-order form: `|α|` derivatives suffice, which is what a member of the (finitized)
`FieldTrace.S3RegX` bundle carries. -/
theorem iteratedCoordDerivX_const_mul_complex_of_le (α : Fin d → ℕ) (c : ℂ) {N : ℕ} {G : X d → ℂ}
    (hG : ContDiff ℝ (N : WithTop ℕ∞) G) (hN : (∑ i, α i) ≤ N) :
    iteratedCoordDerivX α (fun ζ => c * G ζ) = fun ζ => c * iteratedCoordDerivX α G ζ := by
  funext ζ
  have h := iteratedCoordDerivX_clm_of_le (c • ContinuousLinearMap.id ℝ ℂ) hG α hN ζ
  simpa [smul_eq_mul] using h

/-- The zero function is in the `S3` bundle at every order. This is the `k ≠ 0` branch of `hreg`:
a spatially homogeneous family has nothing there. `Limit.iteratedCoordDerivX_zero_fun` is the
landed `∂^γ 0 = 0` (`Limit/ScatteringData.lean`, where the same branch appears for
`ScatteringData`'s own bundle). -/
theorem s3RegX_zero_fun (q : ℕ) : S3RegX q (fun _ : X d => (0 : ℂ)) := by
  refine ⟨contDiff_const, ?_, ?_⟩
  · intro γ _
    rw [iteratedCoordDerivX_zero_fun γ]
    exact integrable_zero (X d) ℂ volume
  · intro γ _
    rw [iteratedCoordDerivX_zero_fun γ]
    exact MemLp.zero

/-! ## The Gaussian moment family on the chart -/

/-- **`gaussianMomentFamily` on the chart**: a constant times a Gaussian derivative. The mode
cutoff is a *real* scalar, which is what keeps every derivative computation below free of a case
split (the same design point `Limit.isVelocityMomentFamily_gaussian` records). -/
theorem gaussianMomentFamily_comp_xToEuclidean (β : Fin d → ℕ) (k : LatticeVec d) :
    (fun ζ : X d => gaussianMomentFamily d β k (xToEuclidean ζ))
      = fun ζ : X d => (((zeroModeIndicator k : ℝ) : ℂ) * (-Complex.I) ^ (∑ i, β i))
          * iteratedCoordDerivX β (witnessGaussianX d) ζ := by
  funext ζ
  rw [gaussianMomentFamily_apply, euclideanToX_xToEuclidean, Complex.real_smul, mul_assoc]

/-- The zero-mode fibre, with the cutoff evaluated. -/
theorem gaussianMomentFamily_zero_comp (β : Fin d → ℕ) :
    (fun ζ : X d => gaussianMomentFamily d β (0 : LatticeVec d) (xToEuclidean ζ))
      = fun ζ : X d => (-Complex.I) ^ (∑ i, β i)
          * iteratedCoordDerivX β (witnessGaussianX d) ζ := by
  funext ζ
  rw [congrFun (gaussianMomentFamily_comp_xToEuclidean β (0 : LatticeVec d)) ζ,
    zeroModeIndicator_zero]
  simp

/-- Spatial homogeneity: every nonzero spatial mode of the Gaussian family vanishes. -/
theorem gaussianMomentFamily_of_ne (β : Fin d → ℕ) {k : LatticeVec d} (hk : k ≠ 0)
    (η : EuclideanSpace ℝ (Fin d)) : gaussianMomentFamily d β k η = 0 := by
  rw [gaussianMomentFamily_apply, zeroModeIndicator_of_ne hk]
  simp

/-! ## `hvel`: the naming equation at two levels -/

/-- `i^{|α|}·(−i)^{|α|+|β|} = (−i)^{|β|}`, the only algebra `hvel` needs. -/
private theorem I_pow_mul_negI_pow (m n : ℕ) :
    Complex.I ^ m * (-Complex.I) ^ (m + n) = (-Complex.I) ^ n := by
  have hunit : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  calc Complex.I ^ m * (-Complex.I) ^ (m + n)
      = (Complex.I ^ m * (-Complex.I) ^ m) * (-Complex.I) ^ n := by rw [pow_add]; ring
    _ = (-Complex.I) ^ n := by rw [← mul_pow, hunit, one_pow, one_mul]

/-- **`AnalyticMomentDatum.hvel` for the Gaussian family, at both levels.**

    ∂^α (f0 β)_k = i^{|α|} (f0 (α+β))_k .

The `β = 0` level is the landed `Limit.isVelocityMomentFamily_gaussian`; the general level is what
the datum's `hvelShift` — and hence the gradient leg of `hG0bd` — consumes. -/
theorem iteratedCoordDerivX_gaussianMomentFamily (α β : Fin d → ℕ) (k : LatticeVec d) :
    iteratedCoordDerivX α (fun ζ : X d => gaussianMomentFamily d β k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, α i)
          * gaussianMomentFamily d (α + β) k (xToEuclidean ζ) := by
  have hsum : (∑ i, (α + β) i) = (∑ i, α i) + (∑ i, β i) := by
    simp only [Pi.add_apply]
    exact Finset.sum_add_distrib
  rw [gaussianMomentFamily_comp_xToEuclidean β k,
    iteratedCoordDerivX_const_mul_complex α
      (((zeroModeIndicator k : ℝ) : ℂ) * (-Complex.I) ^ (∑ i, β i))
      (contDiff_witnessGaussianX_deriv β)]
  funext ζ
  rw [congrFun (gaussianMomentFamily_comp_xToEuclidean (α + β) k) ζ,
    iteratedCoordDerivX_witnessGaussianX_add α β, hsum,
    ← I_pow_mul_negI_pow (∑ i, α i) (∑ i, β i)]
  ring

/-! ## `hreg`: the `S3RegX` bundle for the weighted fibres -/

/-- The pointwise Leibniz bound behind `hreg`: every derivative of `Ψ·f⁰` is a finite sum of
`e^{λ₀⟨ζ⟩}‖∂^μ f̂⁰(ζ)‖`, with the weight-derivative bound supplying each `∂^δ Ψ ≤ C_δ Ψ`. -/
theorem norm_iteratedCoordDerivX_weight_mul_gauss_le {lam0 : ℝ} (β γ : Fin d → ℕ) (ζ : X d)
    (hWcd : ContDiff ℝ ∞ (fun z : X d =>
      ((sobolevGevreyWeight (0 : ℝ) lam0 1 (0 : LatticeVec d) (xToEuclidean z) : ℝ) : ℂ)))
    (hGcd : ContDiff ℝ ∞ (fun z : X d => (-Complex.I) ^ (∑ i, β i)
      * iteratedCoordDerivX β (witnessGaussianX d) z)) :
    ‖iteratedCoordDerivX γ (fun z : X d =>
        ((sobolevGevreyWeight (0 : ℝ) lam0 1 (0 : LatticeVec d) (xToEuclidean z) : ℝ) : ℂ)
          * ((-Complex.I) ^ (∑ i, β i)
              * iteratedCoordDerivX β (witnessGaussianX d) z)) ζ‖
      ≤ ∑ δ ∈ Finset.Iic γ,
          ((∏ j, (Nat.choose (γ j) (δ j) : ℝ)) * symbolDerivConst (∑ j, δ j) lam0 1 0)
            * (Real.exp (lam0 * jbr (xToEuclidean ζ))
                * ‖iteratedCoordDerivX (γ - δ + β) (witnessGaussianX d) ζ‖) := by
  refine (CoordSobolev.norm_iteratedCoordDerivX_mul_le γ hWcd hGcd ζ).trans ?_
  refine Finset.sum_le_sum fun δ _ => ?_
  have hW := norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le (mu := lam0) (p := 1)
    (r := 0) le_rfl (0 : LatticeVec d) δ ζ
  rw [sobolevGevreyWeight_zero_analytic] at hW
  have hG : ‖iteratedCoordDerivX (γ - δ) (fun z : X d => (-Complex.I) ^ (∑ i, β i)
        * iteratedCoordDerivX β (witnessGaussianX d) z) ζ‖
      = ‖iteratedCoordDerivX (γ - δ + β) (witnessGaussianX d) ζ‖ := by
    rw [iteratedCoordDerivX_const_mul_complex (γ - δ) ((-Complex.I) ^ (∑ i, β i))
      (contDiff_witnessGaussianX_deriv β)]
    simp only [iteratedCoordDerivX_witnessGaussianX_add (γ - δ) β, norm_mul, norm_pow, norm_neg,
      Complex.norm_I, one_pow, one_mul]
  have hchoose : (0 : ℝ) ≤ ∏ j, (Nat.choose (γ j) (δ j) : ℝ) := by positivity
  have hexp : (0 : ℝ) ≤ Real.exp (lam0 * jbr (xToEuclidean ζ)) := Real.exp_nonneg _
  have hconst : (0 : ℝ) < symbolDerivConst (∑ j, δ j) lam0 1 0 :=
    symbolDerivConst_pos _ _ _ _
  -- `rw` cannot see through the `NormedRing ℂ`-derived norm instance that
  -- `norm_iteratedCoordDerivX_mul_le` carries (its own docstring records this), so every step
  -- below is a `calc` closed by `exact`/`gcongr` rather than a rewrite of the goal.
  calc (∏ j, (Nat.choose (γ j) (δ j) : ℝ))
        * ‖iteratedCoordDerivX δ (fun z : X d =>
            ((sobolevGevreyWeight (0 : ℝ) lam0 1 (0 : LatticeVec d) (xToEuclidean z) : ℝ) : ℂ)) ζ‖
        * ‖iteratedCoordDerivX (γ - δ) (fun z : X d => (-Complex.I) ^ (∑ i, β i)
            * iteratedCoordDerivX β (witnessGaussianX d) z) ζ‖
      = (∏ j, (Nat.choose (γ j) (δ j) : ℝ))
        * ‖iteratedCoordDerivX δ (fun z : X d =>
            ((sobolevGevreyWeight (0 : ℝ) lam0 1 (0 : LatticeVec d) (xToEuclidean z) : ℝ) : ℂ)) ζ‖
        * ‖iteratedCoordDerivX (γ - δ + β) (witnessGaussianX d) ζ‖ := by rw [hG]
    _ ≤ (∏ j, (Nat.choose (γ j) (δ j) : ℝ))
        * (symbolDerivConst (∑ j, δ j) lam0 1 0 * Real.exp (lam0 * jbr (xToEuclidean ζ)))
        * ‖iteratedCoordDerivX (γ - δ + β) (witnessGaussianX d) ζ‖ := by gcongr
    _ = ((∏ j, (Nat.choose (γ j) (δ j) : ℝ)) * symbolDerivConst (∑ j, δ j) lam0 1 0)
        * (Real.exp (lam0 * jbr (xToEuclidean ζ))
            * ‖iteratedCoordDerivX (γ - δ + β) (witnessGaussianX d) ζ‖) := by ring

/-- **`AnalyticMomentDatum.hreg` for the Gaussian family** — the field the R3 packet left open.

`|β| ≤ 1` is **not** a hypothesis here: the bundle holds at every multi-index, at every mode, at
every Sobolev order `q`, and at every radius `0 ≤ λ₀`. -/
theorem s3RegX_weight_mul_gaussianMomentFamily (q : ℕ) {lam0 : ℝ} (hlam0 : 0 ≤ lam0)
    (β : Fin d → ℕ) (k : LatticeVec d) :
    S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight (0 : ℝ) lam0 1 k (xToEuclidean ζ) : ℝ) : ℂ)
        * gaussianMomentFamily d β k (xToEuclidean ζ)) := by
  by_cases hk : k = 0
  · subst hk
    have hfun : (fun ζ : X d =>
          ((sobolevGevreyWeight (0 : ℝ) lam0 1 (0 : LatticeVec d) (xToEuclidean ζ) : ℝ) : ℂ)
            * gaussianMomentFamily d β (0 : LatticeVec d) (xToEuclidean ζ))
        = fun ζ : X d =>
          ((sobolevGevreyWeight (0 : ℝ) lam0 1 (0 : LatticeVec d) (xToEuclidean ζ) : ℝ) : ℂ)
            * ((-Complex.I) ^ (∑ i, β i)
                * iteratedCoordDerivX β (witnessGaussianX d) ζ) := by
      funext ζ
      rw [congrFun (gaussianMomentFamily_zero_comp β) ζ]
    rw [hfun]
    have hWcd : ContDiff ℝ ∞ (fun z : X d =>
        ((sobolevGevreyWeight (0 : ℝ) lam0 1 (0 : LatticeVec d) (xToEuclidean z) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (((contDiff_sobolevGevreyWeight lam0 1 0 (0 : LatticeVec d)).of_le le_top).comp
          (piLpCLE d).symm.contDiff)
    have hGcd : ContDiff ℝ ∞ (fun z : X d => (-Complex.I) ^ (∑ i, β i)
        * iteratedCoordDerivX β (witnessGaussianX d) z) :=
      contDiff_const.mul (contDiff_witnessGaussianX_deriv β)
    -- the dominating function, per multi-index `γ`
    have hnn : ∀ (γ : Fin d → ℕ) (ζ : X d), (0 : ℝ) ≤
        ∑ δ ∈ Finset.Iic γ,
          ((∏ j, (Nat.choose (γ j) (δ j) : ℝ)) * symbolDerivConst (∑ j, δ j) lam0 1 0)
            * (Real.exp (lam0 * jbr (xToEuclidean ζ))
                * ‖iteratedCoordDerivX (γ - δ + β) (witnessGaussianX d) ζ‖) := by
      intro γ ζ
      refine Finset.sum_nonneg fun δ _ => ?_
      have h1 : (0 : ℝ) ≤ ∏ j, (Nat.choose (γ j) (δ j) : ℝ) := by positivity
      have h2 : (0 : ℝ) < symbolDerivConst (∑ j, δ j) lam0 1 0 := symbolDerivConst_pos _ _ _ _
      have h3 : (0 : ℝ) ≤ Real.exp (lam0 * jbr (xToEuclidean ζ)) := Real.exp_nonneg _
      positivity
    have hmeas : ∀ γ : Fin d → ℕ, AEStronglyMeasurable
        (iteratedCoordDerivX γ (fun z : X d =>
          ((sobolevGevreyWeight (0 : ℝ) lam0 1 (0 : LatticeVec d) (xToEuclidean z) : ℝ) : ℂ)
            * ((-Complex.I) ^ (∑ i, β i)
                * iteratedCoordDerivX β (witnessGaussianX d) z)))
        (volume : Measure (X d)) := fun γ =>
      (contDiff_iteratedCoordDerivX γ (hWcd.mul hGcd)).continuous.aestronglyMeasurable
    refine ⟨CoordSobolev.contDiff_nat_of_infty (hWcd.mul hGcd) (q + 2), ?_, ?_⟩
    · intro γ _
      refine Integrable.mono' (g := fun ζ : X d =>
          ∑ δ ∈ Finset.Iic γ,
            ((∏ j, (Nat.choose (γ j) (δ j) : ℝ)) * symbolDerivConst (∑ j, δ j) lam0 1 0)
              * (Real.exp (lam0 * jbr (xToEuclidean ζ))
                  * ‖iteratedCoordDerivX (γ - δ + β) (witnessGaussianX d) ζ‖))
        (integrable_finsetSum _ fun δ _ =>
          (integrable_expMulJbr_mul_gaussDeriv hlam0 (γ - δ + β)).const_mul _)
        (hmeas γ) (Filter.Eventually.of_forall fun ζ => ?_)
      exact norm_iteratedCoordDerivX_weight_mul_gauss_le β γ ζ hWcd hGcd
    · intro γ _
      refine MemLp.mono' (g := fun ζ : X d =>
          ∑ δ ∈ Finset.Iic γ,
            ((∏ j, (Nat.choose (γ j) (δ j) : ℝ)) * symbolDerivConst (∑ j, δ j) lam0 1 0)
              * (Real.exp (lam0 * jbr (xToEuclidean ζ))
                  * ‖iteratedCoordDerivX (γ - δ + β) (witnessGaussianX d) ζ‖))
        (memLp_finsetSum _ fun δ _ =>
          (memLp_expMulJbr_mul_gaussDeriv hlam0 (γ - δ + β)).const_mul _)
        (hmeas γ) (Filter.Eventually.of_forall fun ζ => ?_)
      exact norm_iteratedCoordDerivX_weight_mul_gauss_le β γ ζ hWcd hGcd
  · have hzero : (fun ζ : X d =>
          ((sobolevGevreyWeight (0 : ℝ) lam0 1 k (xToEuclidean ζ) : ℝ) : ℂ)
            * gaussianMomentFamily d β k (xToEuclidean ζ))
        = fun _ : X d => (0 : ℂ) := by
      funext ζ
      rw [gaussianMomentFamily_of_ne β hk, mul_zero]
    rw [hzero]
    exact s3RegX_zero_fun q

/-! ## `hL2`: cleanLD's own weighted `L²` bound -/

/-- **`AnalyticMomentDatum.hL2` for the Gaussian family.** Transport to the chart along the
measure-preserving re-norming, then dominate `e^{λ₀‖ξ‖}` by `e^{λ₀⟨ξ⟩}` (`norm_le_jbr`) and apply
the `n = 2` Gaussian tail estimate at radius `2λ₀`. -/
theorem integrable_analyticWeight_sq_gaussianMomentFamily {lam0 : ℝ} (hlam0 : 0 ≤ lam0)
    (α : Fin d → ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (Real.exp (lam0 * ‖ξ‖) * ‖gaussianMomentFamily d α 0 ξ‖) ^ 2) := by
  have hemb : MeasurableEmbedding (xToEuclidean (n := d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  rw [← (xToEuclidean_measurePreserving d).integrable_comp_emb hemb
    (g := fun ξ : EuclideanSpace ℝ (Fin d) =>
      (Real.exp (lam0 * ‖ξ‖) * ‖gaussianMomentFamily d α 0 ξ‖) ^ 2)]
  have hfun : ((fun ξ : EuclideanSpace ℝ (Fin d) =>
        (Real.exp (lam0 * ‖ξ‖) * ‖gaussianMomentFamily d α 0 ξ‖) ^ 2) ∘ xToEuclidean)
      = fun ζ : X d => (Real.exp (lam0 * ‖xToEuclidean ζ‖)
          * ‖iteratedCoordDerivX α (witnessGaussianX d) ζ‖) ^ 2 := by
    funext ζ
    have h := congrFun (gaussianMomentFamily_zero_comp α) ζ
    simp only [Function.comp_apply, h, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow,
      one_mul]
  rw [hfun]
  have hcont : Continuous (fun ζ : X d => (Real.exp (lam0 * ‖xToEuclidean ζ‖)
      * ‖iteratedCoordDerivX α (witnessGaussianX d) ζ‖) ^ 2) := by
    have hnorm : Continuous (fun ζ : X d => ‖xToEuclidean ζ‖) :=
      continuous_norm.comp (piLpCLE d).symm.continuous
    exact (((Real.continuous_exp.comp (hnorm.const_mul lam0)).mul
      (contDiff_witnessGaussianX_deriv α).continuous.norm).pow 2)
  refine Integrable.mono' (integrable_expMulJbr_mul_normPow_gaussDeriv (lam := 2 * lam0)
      (by linarith) α (n := 2) (by norm_num))
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hbr : Real.exp (lam0 * ‖xToEuclidean ζ‖) ≤ Real.exp (lam0 * jbr (xToEuclidean ζ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (norm_le_jbr _) hlam0)
  have hnn : (0 : ℝ) ≤ Real.exp (lam0 * ‖xToEuclidean ζ‖) := Real.exp_nonneg _
  have h2 : Real.exp (2 * lam0 * jbr (xToEuclidean ζ))
      = Real.exp (lam0 * jbr (xToEuclidean ζ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc (Real.exp (lam0 * ‖xToEuclidean ζ‖)
          * ‖iteratedCoordDerivX α (witnessGaussianX d) ζ‖) ^ 2
      = Real.exp (lam0 * ‖xToEuclidean ζ‖) ^ 2
          * ‖iteratedCoordDerivX α (witnessGaussianX d) ζ‖ ^ 2 := by rw [mul_pow]
    _ ≤ Real.exp (lam0 * jbr (xToEuclidean ζ)) ^ 2
          * ‖iteratedCoordDerivX α (witnessGaussianX d) ζ‖ ^ 2 := by gcongr
    _ = Real.exp (2 * lam0 * jbr (xToEuclidean ζ))
          * ‖iteratedCoordDerivX α (witnessGaussianX d) ζ‖ ^ 2 := by rw [h2]

/-! ## The witness -/

/-- **`Limit.AnalyticMomentDatum` is inhabited.** All four fields at the Gaussian equilibrium
`f̂⁰(η) = e^{-‖η‖²/2}`, for every Sobolev order `q` and every radius `0 ≤ λ₀`. -/
theorem analyticMomentDatum_gaussian (q : ℕ) {lam0 : ℝ} (hlam0 : 0 ≤ lam0) :
    AnalyticMomentDatum q lam0 (gaussianMomentFamily d) where
  hvel := fun α β k => iteratedCoordDerivX_gaussianMomentFamily α β k
  hhom := fun β _k hk η => gaussianMomentFamily_of_ne β hk η
  hreg := fun β _ k => s3RegX_weight_mul_gaussianMomentFamily q hlam0 β k
  hL2 := fun α _ => integrable_analyticWeight_sq_gaussianMomentFamily hlam0 α
  hsm := by
    rw [gaussianMomentFamily_comp_xToEuclidean (0 : Fin d → ℕ) (0 : LatticeVec d)]
    exact contDiff_const.mul (contDiff_iteratedCoordDerivX _ (contDiff_witnessGaussianX d))

/-- **Nondegeneracy.** The witness's zeroth moment at the zero mode is the Gaussian, which is not
the zero function — so `analyticMomentDatum_gaussian` is *not* the degenerate all-zero datum that
`Limit/AdmissibleWitness.lean` warns about, and the bridge theorem's conclusion is reached at a
genuine equilibrium. -/
theorem gaussianMomentFamily_zero_zero_ne_zero :
    gaussianMomentFamily d 0 (0 : LatticeVec d) ≠ 0 := by
  intro hcon
  have h0 : gaussianMomentFamily d 0 (0 : LatticeVec d) 0 = 0 := by rw [hcon]; rfl
  rw [gaussianMomentFamily_zero_zero, Volterra.Resolvent.witnessGaussian_apply] at h0
  simp at h0

/-- **The vacuity risk on `Limit.equilibriumClass_of_analyticMomentDatum`, closed.** There is a
velocity-moment family satisfying cleanLD's `f⁰` hypothesis bundle whose zeroth moment is nonzero,
at every order and every radius. -/
theorem exists_nondegenerate_analyticMomentDatum (q : ℕ) {lam0 : ℝ} (hlam0 : 0 ≤ lam0) :
    ∃ f0 : (Fin d → ℕ) → MixedCoeffField d d,
      AnalyticMomentDatum q lam0 f0 ∧ f0 0 0 ≠ 0 :=
  ⟨gaussianMomentFamily d, analyticMomentDatum_gaussian q hlam0,
    gaussianMomentFamily_zero_zero_ne_zero⟩

end Limit

end LandauDamping
