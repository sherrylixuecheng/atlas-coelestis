import LandauDamping.Physical.CoeffRegularity
import LandauDamping.Physical.Inversion

/-!
# Differentiating the analysis map in the **velocity frequency**

The naming identity `Limit.IsVelocityMomentFamilyOn` asks for `∂_η^α a₀ = i^{|α|}a_α`, and at a
physical competitor that is a statement about differentiating `Limit.physCoeff` in its *frequency*
argument — the opposite direction from `Physical/MomentDeriv.lean`, which differentiates the
profile.  This module supplies the one-step identity it rests on:

    ∂_{η_j} physCoeff u k η = −i · physCoeff (v_j·u) k η .

## Where the sign comes from, and why it is derived

`Limit.velocityAnalysis g ξ = ∫ g(v)e^{−i⟪ξ,v⟫}dv`, so differentiating the integrand in `ξ_j`
brings down `−i v_j` and the surviving factor is `−i`.  The proof differentiates **under the
integral** — Mathlib's `MeasureTheory.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, with
dominating function `‖v‖‖g(v)‖` — rather than reading a multiplier off Mathlib's Fourier-transform
API, precisely so that no `2π` convention has to be transcribed
(`run_acceleration.md` §3.3).  Mathlib's transform is used for one thing only: the *existence* of
the Fréchet derivative (`Real.differentiable_fourier` through the landed dilation
`Limit.velocityAnalysis_eq_fourier`), which is what turns a directional derivative into a value of
`fderiv`.

The `−i` is also why `Limit.physCompetitorFamily` carries `(−1)^{|α|}`: the naming identity wants
`+i^{|α|}`, and `i^n(−1)^n = (−i)^n`.  The two conventions were fixed independently — the family's
sign by `MATH-R10-competitor-coefficient-convention`'s closure, this one by the transform — and
they agree.

## Regime

Every `d`, `k`, `j`, `η`; `g` integrable with `‖v‖‖g‖` integrable, and at the `physCoeff` level
`u` integrable on `Q_d × ℝ^d` with `⟨v⟩‖u‖` integrable.  No class membership is used directly:
those are what the class supplies through `Limit.integrable_physMoment_of_memPhysHkEll` and
`Limit.integrable_velocityBracket_pow_mul_of_memPhysHkEll`.  No smallness, no Gevrey, no `ε`.

## Fidelity

Helpers; no source `label:`.  Infrastructure for blueprint item 19.29.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The character along a coordinate line -/

/-- The analysis character, along the line `ξ + r·e_j`, is differentiable in `r` with the
multiplier `−i v_j`. -/
theorem hasDerivAt_velocityChar_line (xi v : EuclideanSpace ℝ (Fin d)) (j : Fin d) (r : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-(Complex.I *
        ((⟪xi + s • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ))))
      (Complex.exp (-(Complex.I *
          ((⟪xi + r • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
        * -(Complex.I * (((v j : ℝ)) : ℂ))) r := by
  have hinner : ∀ s : ℝ,
      (⟪xi + s • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ)
        = (⟪xi, v⟫ : ℝ) + s * v j := by
    intro s
    have hsingle : (⟪(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ)
        = v j := by
      have h : (inner ℝ (EuclideanSpace.single j (1 : ℝ)) v : ℝ) = 1 * v.ofLp j :=
        EuclideanSpace.inner_single_left j (1 : ℝ) v
      simpa using h
    rw [inner_add_left, real_inner_smul_left, hsingle]
  have hofReal : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) 1 r :=
    (Complex.ofRealCLM.hasFDerivAt (x := r)).hasDerivAt
  have hlin : HasDerivAt
      (fun s : ℝ => -(Complex.I * (((⟪xi, v⟫ : ℝ) + s * v j : ℝ) : ℂ)))
      (-(Complex.I * (((v j : ℝ)) : ℂ))) r := by
    have hcast : (fun s : ℝ => -(Complex.I * (((⟪xi, v⟫ : ℝ) + s * v j : ℝ) : ℂ)))
        = fun s : ℝ =>
          -(Complex.I * ((((⟪xi, v⟫ : ℝ)) : ℂ) + ((s : ℝ) : ℂ) * (((v j : ℝ)) : ℂ))) := by
      funext s
      push_cast
      ring
    rw [hcast]
    have h1 : HasDerivAt (fun s : ℝ => ((((⟪xi, v⟫ : ℝ)) : ℂ) + ((s : ℝ) : ℂ) * (((v j : ℝ)) : ℂ)))
        ((((v j : ℝ)) : ℂ)) r := by
      have h := (hofReal.mul_const ((((v j : ℝ)) : ℂ))).const_add ((((⟪xi, v⟫ : ℝ)) : ℂ))
      simpa using h
    have h2 := (h1.const_mul Complex.I).neg
    simpa using! h2
  have hfun : (fun s : ℝ => Complex.exp (-(Complex.I *
        ((⟪xi + s • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ))))
      = fun s : ℝ =>
        Complex.exp (-(Complex.I * (((⟪xi, v⟫ : ℝ) + s * v j : ℝ) : ℂ))) := by
    funext s
    rw [hinner s]
  rw [hfun]
  have hres := hlin.cexp
  have hback : Complex.exp (-(Complex.I * (((⟪xi, v⟫ : ℝ) + r * v j : ℝ) : ℂ)))
      = Complex.exp (-(Complex.I *
          ((⟪xi + r • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ)
            : ℂ))) := by
    rw [hinner r]
  rw [← hback]
  exact hres

/-! ## The derivative along a coordinate line -/

/-- **Differentiation under the velocity integral**, along the line `ξ + r·e_j`.

The dominating function is `‖v‖‖g(v)‖`, which is what the class supplies and what the statement
below is stated against.  No `2π` convention is transcribed anywhere. -/
theorem hasDerivAt_velocityAnalysis_line {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable g volume) (hvg : Integrable (fun v => ‖v‖ * ‖g v‖) volume) (j : Fin d)
    (xi : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r : ℝ => velocityAnalysis g
        (xi + r • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))))
      (-Complex.I * velocityAnalysis (fun v => (((v j : ℝ)) : ℂ) * g v) xi) 0 := by
  classical
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ) with he
  set F : ℝ → EuclideanSpace ℝ (Fin d) → ℂ := fun r v =>
    g v * Complex.exp (-(Complex.I * ((⟪xi + r • e, v⟫ : ℝ) : ℂ))) with hF
  set F' : ℝ → EuclideanSpace ℝ (Fin d) → ℂ := fun r v =>
    g v * (Complex.exp (-(Complex.I * ((⟪xi + r • e, v⟫ : ℝ) : ℂ)))
      * -(Complex.I * (((v j : ℝ)) : ℂ))) with hF'
  -- measurability of every slice
  have hinnercont : ∀ c : EuclideanSpace ℝ (Fin d),
      Continuous fun v : EuclideanSpace ℝ (Fin d) => ((⟪c, v⟫ : ℝ)) :=
    fun c => (innerSL ℝ c).continuous
  have hchar : ∀ r : ℝ, Continuous fun v : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (-(Complex.I * ((⟪xi + r • e, v⟫ : ℝ) : ℂ))) := by
    intro r
    exact Complex.continuous_exp.comp
      ((continuous_const.mul
        (Complex.continuous_ofReal.comp (hinnercont (xi + r • e)))).neg)
  have hFmeas : ∀ r : ℝ, AEStronglyMeasurable (F r) volume := by
    intro r
    exact hg.aestronglyMeasurable.mul (hchar r).aestronglyMeasurable
  have hF'meas : AEStronglyMeasurable (F' 0) volume := by
    refine hg.aestronglyMeasurable.mul (((hchar 0).mul ?_).aestronglyMeasurable)
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous))).neg
  -- the dominating function
  have hbound : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ r ∈ Metric.ball (0 : ℝ) 1, ‖F' r v‖ ≤ ‖v‖ * ‖g v‖ := by
    refine Filter.Eventually.of_forall fun v => fun r _ => ?_
    rw [hF']
    have hnorm : ‖g v * (Complex.exp (-(Complex.I * ((⟪xi + r • e, v⟫ : ℝ) : ℂ)))
        * -(Complex.I * (((v j : ℝ)) : ℂ)))‖ = ‖g v‖ * |v j| := by
      rw [norm_mul, norm_mul, norm_exp_neg_I_mul_ofReal, one_mul, norm_neg, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_coord_le_norm v j) (norm_nonneg _)
  -- the fibrewise derivative
  have hdiffpt : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ r ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun s : ℝ => F s v) (F' r v) r := by
    refine Filter.Eventually.of_forall fun v => fun r _ => ?_
    exact (hasDerivAt_velocityChar_line xi v j r).const_mul (g v)
  have hFint : Integrable (F 0) volume := by
    refine hg.mul_bdd (c := 1) (hchar 0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    exact le_of_eq (norm_exp_neg_I_mul_ofReal _)
  have hball : Metric.ball (0 : ℝ) 1 ∈ nhds (0 : ℝ) :=
    Metric.ball_mem_nhds (0 : ℝ) one_pos
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := (0 : ℝ)) (bound := fun v => ‖v‖ * ‖g v‖) hball
    (Filter.Eventually.of_forall hFmeas) hFint hF'meas hbound hvg hdiffpt
  -- identify both sides
  have hlhs : (fun r : ℝ => velocityAnalysis g (xi + r • e))
      = fun r : ℝ => ∫ v : EuclideanSpace ℝ (Fin d), F r v := by
    funext r
    rw [velocityAnalysis_def, hF]
  have hstep : (∫ v : EuclideanSpace ℝ (Fin d), F' 0 v)
      = ∫ v : EuclideanSpace ℝ (Fin d), -Complex.I *
          ((((v j : ℝ)) : ℂ) * g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ)))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have hzero : xi + (0 : ℝ) • e = xi := by
      rw [zero_smul, add_zero]
    rw [hF']
    dsimp only
    rw [hzero]
    ring
  have hrhs : (∫ v : EuclideanSpace ℝ (Fin d), F' 0 v)
      = -Complex.I * velocityAnalysis (fun v => (((v j : ℝ)) : ℂ) * g v) xi := by
    rw [hstep, velocityAnalysis_def]
    exact MeasureTheory.integral_const_mul _ _
  rw [hlhs, ← hrhs]
  exact hmain.2

/-! ## The analysis map, differentiated in the frequency -/

/-- **The one-step frequency derivative of `Limit.physCoeff`.**

    ∂_{η_j} physCoeff u k η = −i · physCoeff (v_j·u) k η .

The two hypotheses are exactly the ones `Limit.contDiff_physCoeff_of_integrable` reads at `N = 1`;
the class supplies them through `Limit.integrable_physMoment_of_memPhysHkEll` and
`Limit.integrable_velocityBracket_pow_mul_of_memPhysHkEll`.

Regime: every `d`, `k`, `j`, `η`; `u` integrable on `Q_d × ℝ^d` with `⟨v⟩‖u‖` integrable. -/
theorem physCoeff_fderiv_freq {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (hint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (CylinderFourier.velocityBracket p.2 ^ (1 : ℕ) : ℝ) * ‖u p.1 p.2‖) (physProdMeasure d))
    (k : LatticeVec d) (j : Fin d) (xi : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta) xi
        (EuclideanSpace.single j (1 : ℝ))
      = -Complex.I * physCoeff (fun x v => (((v j : ℝ)) : ℂ) * u x v) k xi := by
  classical
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ) with he
  set G : EuclideanSpace ℝ (Fin d) → ℂ := fun v => boxCoeff (fun x => u x v) k with hG
  -- the two integrability facts at the fibre level
  have hGint : Integrable G volume := integrable_boxCoeff_fibre hu k
  have hvGint : Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ * ‖G v‖) volume := by
    have h := integrable_pow_mul_norm_boxCoeff_fibre (n := 1) hu hint k
    refine h.congr (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    rw [pow_one]
  -- the analysis map, as a function of the frequency
  have hA : (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta)
      = fun eta : EuclideanSpace ℝ (Fin d) => velocityAnalysis G eta := by
    funext eta
    exact physCoeff_eq_velocityAnalysis_boxCoeff hu k eta
  -- differentiability, from the landed smoothness statement
  have hnint : ∀ n : ℕ, n ≤ 1 → Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (CylinderFourier.velocityBracket p.2 ^ n : ℝ) * ‖u p.1 p.2‖) (physProdMeasure d) := by
    intro n hn
    interval_cases n
    · refine hu.norm.congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [pow_zero, one_mul]
    · exact hint
  have hcd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
      (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta) :=
    contDiff_physCoeff_of_integrable (N := 1) hu hnint k
  have hdiff : Differentiable ℝ (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta) :=
    hcd.differentiable (by exact_mod_cast Nat.one_ne_zero)
  have hfd : HasFDerivAt (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta)
      (fderiv ℝ (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta) xi) xi :=
    (hdiff xi).hasFDerivAt
  -- the directional derivative, two ways
  have hcurve : HasDerivAt (fun r : ℝ => xi + r • e) e 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add xi
    rwa [one_smul] at h
  have hline : HasDerivAt (fun r : ℝ => physCoeff u k (xi + r • e))
      (fderiv ℝ (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta) xi e) 0 := by
    have hfd' : HasFDerivAt (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta)
        (fderiv ℝ (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta) xi)
        ((fun r : ℝ => xi + r • e) 0) := by
      simpa only [zero_smul, add_zero] using hfd
    exact hfd'.comp_hasDerivAt 0 hcurve
  have hline' : HasDerivAt (fun r : ℝ => physCoeff u k (xi + r • e))
      (-Complex.I * velocityAnalysis (fun v => (((v j : ℝ)) : ℂ) * G v) xi) 0 := by
    have h := hasDerivAt_velocityAnalysis_line hGint hvGint j xi
    have hfun : (fun r : ℝ => physCoeff u k (xi + r • e))
        = fun r : ℝ => velocityAnalysis G (xi + r • e) := by
      funext r
      exact physCoeff_eq_velocityAnalysis_boxCoeff hu k (xi + r • e)
    rw [hfun]
    exact h
  -- the moment-shifted coefficient is the shifted analysis map
  have hmoment : velocityAnalysis (fun v => (((v j : ℝ)) : ℂ) * G v) xi
      = physCoeff (fun x v => (((v j : ℝ)) : ℂ) * u x v) k xi := by
    have hshift : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (((p.2 j : ℝ)) : ℂ) * u p.1 p.2) (physProdMeasure d) := by
      refine hint.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
      · refine AEStronglyMeasurable.mul ?_ hu.aestronglyMeasurable
        exact (Complex.continuous_ofReal.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd)).aestronglyMeasurable
      · have hb : ‖(((p.2 j : ℝ)) : ℂ) * u p.1 p.2‖ = |p.2 j| * ‖u p.1 p.2‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hle : |p.2 j| ≤ CylinderFourier.velocityBracket p.2 ^ (1 : ℕ) := by
          rw [pow_one]
          have hnormle : ‖p.2‖ ≤ CylinderFourier.velocityBracket p.2 := by
            have hsq : ‖p.2‖ ^ 2 ≤ CylinderFourier.velocityBracket p.2 ^ 2 := by
              rw [velocityBracket_sq]
              nlinarith [norm_nonneg p.2]
            have hs := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (norm_nonneg p.2),
              Real.sqrt_sq (velocityBracket_pos p.2).le] at hs
          exact le_trans (abs_coord_le_norm p.2 j) hnormle
        rw [hb]
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have hbox : ∀ v : EuclideanSpace ℝ (Fin d),
        boxCoeff (fun x => (((v j : ℝ)) : ℂ) * u x v) k = (((v j : ℝ)) : ℂ) * G v := by
      intro v
      rw [hG]
      exact boxCoeff_const_mul _ _ k
    have h := physCoeff_eq_velocityAnalysis_boxCoeff
      (u := fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) => (((v j : ℝ)) : ℂ) * u x v)
      hshift k xi
    rw [h]
    refine congrArg (fun w => velocityAnalysis w xi) ?_
    funext v
    exact (hbox v).symm
  rw [← hmoment]
  exact hline.unique hline'

/-! ## In the chart the naming identity is stated in -/

/-- The `X d`-image of a Euclidean coordinate vector.  Both spaces carry the same underlying
function type; only the norm differs. -/
theorem xToEuclidean_single (j : Fin d) :
    xToEuclidean (Pi.single j (1 : ℝ) : X d)
      = (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) := rfl

/-- **The one-step frequency derivative, in the chart `X d`** — the form
`Limit.IsVelocityMomentFamilyOn` is stated in. -/
theorem coordDerivX_physCoeff_freq {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (hint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (CylinderFourier.velocityBracket p.2 ^ (1 : ℕ) : ℝ) * ‖u p.1 p.2‖) (physProdMeasure d))
    (k : LatticeVec d) (j : Fin d) :
    CoordSobolev.coordDerivX j (fun zeta : X d => physCoeff u k (xToEuclidean zeta))
      = fun zeta : X d =>
        -Complex.I * physCoeff (fun x v => (((v j : ℝ)) : ℂ) * u x v) k (xToEuclidean zeta) := by
  classical
  funext zeta
  have hchart : HasFDerivAt (fun z : X d => xToEuclidean z)
      ((piLpCLE d).symm : X d →L[ℝ] EuclideanSpace ℝ (Fin d)) zeta :=
    (piLpCLE d).symm.hasFDerivAt
  have hnint : ∀ n : ℕ, n ≤ 1 → Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (CylinderFourier.velocityBracket p.2 ^ n : ℝ) * ‖u p.1 p.2‖) (physProdMeasure d) := by
    intro n hn
    interval_cases n
    · refine hu.norm.congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [pow_zero, one_mul]
    · exact hint
  have hcd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
      (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta) :=
    contDiff_physCoeff_of_integrable (N := 1) hu hnint k
  have hdiff : Differentiable ℝ (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta) :=
    hcd.differentiable (by exact_mod_cast Nat.one_ne_zero)
  have hcomp0 := ((hdiff (xToEuclidean zeta)).hasFDerivAt).comp zeta hchart
  have hcomp : HasFDerivAt (fun z : X d => physCoeff u k (xToEuclidean z))
      ((fderiv ℝ (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta)
          (xToEuclidean zeta)).comp
        ((piLpCLE d).symm : X d →L[ℝ] EuclideanSpace ℝ (Fin d))) zeta := hcomp0
  rw [CoordSobolev.coordDerivX_def, hcomp.fderiv, ContinuousLinearMap.coe_comp',
    Function.comp_apply]
  have hsingle : ((piLpCLE d).symm : X d →L[ℝ] EuclideanSpace ℝ (Fin d)) (Pi.single j (1 : ℝ))
      = (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) := rfl
  rw [hsingle]
  exact physCoeff_fderiv_freq hu hint k j (xToEuclidean zeta)

end

end Limit

end LandauDamping
