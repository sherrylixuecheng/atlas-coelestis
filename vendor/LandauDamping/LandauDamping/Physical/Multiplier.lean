import LandauDamping.Physical.Analysis
import LandauDamping.Base.TorusLineDeriv.Multiplier
import AnalysisBase.Geometry.CoordinatePartials

/-!
# The Fourier-multiplier engine for the analysis map

A derivative of a physical function becomes a **polynomial factor** on its analysis-map
coefficients.  This module lands that statement in both variables, plus the trivial `L¹` sup
bound on each analysis map.  Everything in Layer C's weighted-envelope budget is assembled from
these three facts, so they are stated once here rather than re-derived per estimate.

* `boxCoeff_coordDerivX` — the **position** multiplier
  `boxCoeff (∂_{x_j} w) k = i k_j · boxCoeff w k`.
* `velocityAnalysis_fderiv_single` — the **velocity** multiplier
  `𝒜 (∂_{v_j} g) ξ = i ξ_j · 𝒜 g ξ`.
* `norm_boxCoeff_le`, `norm_velocityAnalysis_le` — the `L¹` sup bounds.

## The two signs, and where they come from

Both maps integrate against the **conjugate** character `e^{-i⟪·,·⟫}`, so one integration by
parts produces `+i` times the frequency in each case:

    ∫ ∂_j g · e^{-i⟪ξ,v⟫} dv = -∫ g · ∂_{v_j} e^{-i⟪ξ,v⟫} dv = i ξ_j ∫ g · e^{-i⟪ξ,v⟫} dv .

Neither sign is transcribed.  The position one is carried by the landed
`CylinderFourier.mFourierCoeff_coordDerivX_lift`, whose two `(fourierModeNormalization d)⁻¹`
factors cancel between the two sides of `Limit.boxCoeff_eq_mFourierCoeff`.  The velocity one is
**derived** from Mathlib's `Real.fourier_fderiv`, whose multiplier is `2πi⟪v,w⟫`, through the
single dilation bridge `velocityAnalysis_eq_fourier` below:

    velocityAnalysis g ξ = 𝓕 g ((2π)⁻¹ • ξ) ,

so the `2π` of Mathlib's character is cancelled *exactly* by the `(2π)⁻¹` of the dilation — no
compensating factor is inserted anywhere (blueprint risk R3).

## The constant

`boxCoeffConst d = (fourierModeNormalization d)⁻¹ · ((2π)^d)⁻¹` is a named `def` with its own
positivity lemma, and `boxCoeffConst_eq_fourierModeNormalization` pins it to `(2π)^{-d/2}` —
the arithmetic check that `(2π)^{d/2}·(2π)^{-d} = (2π)^{-d/2}` rather than a docstring claim
about it.

## Regime

Every `d`, every `j`, every `k`, every `ξ`.  The position multiplier asks for a continuous
`2π`-periodic `w`, everywhere differentiable, with continuous coordinate derivative; the
velocity multiplier asks for Mathlib's `Real.fourier_fderiv` hypotheses verbatim
(`g` integrable, differentiable, with integrable Fréchet derivative).  The two sup bounds are
essentially unconditional — `norm_velocityAnalysis_le` needs nothing at all, and
`norm_boxCoeff_le` only integrability on the box so that its right-hand side is not junk.

## Fidelity

Helpers throughout; no source label, hence no `alignment:` row.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The analysis-map constant -/

/-- The constant carried by `Limit.boxCoeff`: `(2π)^{d/2} · (2π)^{-d}`.  Named, with its own
positivity lemma, rather than inlined into the estimate below (`AGENTS.md`). -/
def boxCoeffConst (d : ℕ) : ℝ := (fourierModeNormalization d)⁻¹ * ((2 * Real.pi) ^ d)⁻¹

theorem boxCoeffConst_pos (d : ℕ) : 0 < boxCoeffConst d := by
  have hs : (0 : ℝ) < Real.sqrt ((2 * Real.pi) ^ d) := Real.sqrt_pos.mpr (by positivity)
  have hN : (0 : ℝ) < fourierModeNormalization d := by
    rw [fourierModeNormalization]
    positivity
  have hB : (0 : ℝ) < ((2 * Real.pi) ^ d)⁻¹ := by positivity
  rw [boxCoeffConst]
  exact mul_pos (inv_pos.mpr hN) hB

theorem boxCoeffConst_nonneg (d : ℕ) : 0 ≤ boxCoeffConst d :=
  (boxCoeffConst_pos d).le

/-- **The normalization pin.**  `boxCoeffConst d = (2π)^{-d/2}`, i.e. the analysis map's own
constant is again `fourierModeNormalization d`. -/
theorem boxCoeffConst_eq_fourierModeNormalization (d : ℕ) :
    boxCoeffConst d = fourierModeNormalization d := by
  have hA : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  have hs : (0 : ℝ) < Real.sqrt ((2 * Real.pi) ^ d) := Real.sqrt_pos.mpr hA
  have hsq : Real.sqrt ((2 * Real.pi) ^ d) * Real.sqrt ((2 * Real.pi) ^ d) = (2 * Real.pi) ^ d :=
    Real.mul_self_sqrt hA.le
  have key : Real.sqrt ((2 * Real.pi) ^ d) * ((2 * Real.pi) ^ d)⁻¹
      = 1 / Real.sqrt ((2 * Real.pi) ^ d) := by
    rw [eq_div_iff hs.ne']
    calc Real.sqrt ((2 * Real.pi) ^ d) * ((2 * Real.pi) ^ d)⁻¹ * Real.sqrt ((2 * Real.pi) ^ d)
        = Real.sqrt ((2 * Real.pi) ^ d) * Real.sqrt ((2 * Real.pi) ^ d) *
            ((2 * Real.pi) ^ d)⁻¹ := by ring
      _ = 1 := by rw [hsq, mul_inv_cancel₀ hA.ne']
  rw [boxCoeffConst, fourierModeNormalization,
    show (1 / Real.sqrt ((2 * Real.pi) ^ d))⁻¹ = Real.sqrt ((2 * Real.pi) ^ d) by
      rw [one_div, inv_inv]]
  exact key

/-! ## The position multiplier -/

/-- For an everywhere differentiable `w`, `CoordSobolev.coordDerivX j w` is a *global* coordinate
derivative of `w` in the sense of `Geometry.IsGlobalCoordinateDerivative`. -/
theorem isGlobalCoordinateDerivative_coordDerivX (j : Fin d) {w : X d → ℂ}
    (hdiff : ∀ x : X d, DifferentiableAt ℝ w x) :
    IsGlobalCoordinateDerivative j w (CoordSobolev.coordDerivX j w) := fun x =>
  (hdiff x).hasFDerivAt.hasLineDerivAt (𝕜 := ℝ) (coordinateDirection j)

/-- The coordinate derivative of a `2π`-periodic everywhere-differentiable function is
`2π`-periodic.  This is `Geometry.periodic_coordinateDerivative` in the `coordDerivX` spelling. -/
theorem periodicX2pi_coordDerivX (j : Fin d) {w : X d → ℂ} (hper : PeriodicX2pi w)
    (hdiff : ∀ x : X d, DifferentiableAt ℝ w x) :
    PeriodicX2pi (CoordSobolev.coordDerivX j w) :=
  periodic_coordinateDerivative j w (CoordSobolev.coordDerivX j w) hper
    (isGlobalCoordinateDerivative_coordDerivX j hdiff)

/-- **The position multiplier.**

    boxCoeff (∂_{x_j} w) k = i k_j · boxCoeff w k .

Both sides are read off the torus through `Limit.boxCoeff_eq_mFourierCoeff`, where the landed
`CylinderFourier.mFourierCoeff_coordDerivX_lift` supplies the identity and the two
`(fourierModeNormalization d)⁻¹` factors cancel.  The `+i k_j` sign is `boxCoeff`'s
`e^{-i⟪k,x⟫}` convention integrated by parts; it is not chosen here.

Regime: every `d`, `j`, `k`; `w` continuous, `2π`-periodic, everywhere differentiable, with
continuous `j`-th coordinate derivative. -/
theorem boxCoeff_coordDerivX (j : Fin d) {w : X d → ℂ} (hcont : Continuous w)
    (hper : PeriodicX2pi w) (hdiff : ∀ x : X d, DifferentiableAt ℝ w x)
    (hdcont : Continuous (CoordSobolev.coordDerivX j w)) (k : LatticeVec d) :
    boxCoeff (CoordSobolev.coordDerivX j w) k = Complex.I * ((k j : ℝ) : ℂ) * boxCoeff w k := by
  obtain ⟨U, hUc, hU⟩ := exists_continuous_torusDescent hcont hper
  have hdper : PeriodicX2pi (CoordSobolev.coordDerivX j w) :=
    periodicX2pi_coordDerivX j hper hdiff
  obtain ⟨Du, hDuc, hDu⟩ := exists_continuous_torusDescent hdcont hdper
  obtain ⟨C, _, hbound⟩ := exists_norm_bound_of_continuous_periodic hdcont hdper
  have hu : w = fun y : X d => U (CylinderFourier.Internal.TorusBox.boxToTorus y) :=
    funext fun y => (hU y).symm
  have hint : Integrable U (torusMeasure d) :=
    hUc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace U)
  have hmeas : ∀ s : ℝ, AEStronglyMeasurable
      (fun z : UnitAddTorus (Fin d) => U (z + torusShift
        (s • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)))))
      (torusMeasure d) := fun s =>
    (hUc.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hkey := CylinderFourier.mFourierCoeff_coordDerivX_lift U w
    (CoordSobolev.coordDerivX j w) hu j (fun _ => rfl) hdiff Du hDu hmeas
    hDuc.aestronglyMeasurable C hbound hint k
  rw [boxCoeff_eq_mFourierCoeff _ Du hDu k, boxCoeff_eq_mFourierCoeff w U hU k, hkey]
  ring

/-! ## The velocity multiplier -/

/-- **The dilation bridge.**  The repo's `2π`-free velocity analysis map is Mathlib's Fourier
transform at the `(2π)⁻¹`-dilated frequency:

    velocityAnalysis g ξ = 𝓕 g ((2π)⁻¹ • ξ) .

Unconditional — both sides are the same Bochner integral, so the identity holds at the junk
value too.  Composed from the landed `velocityAnalysis_eq` and `velocitySynthesis_dilation`;
the `(2π)^{-d}` normalizations cancel exactly. -/
theorem velocityAnalysis_eq_fourier (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    velocityAnalysis g xi = 𝓕 g (((2 * Real.pi)⁻¹ : ℝ) • xi) := by
  have hne : (velocitySynthesisNormalization d : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < velocitySynthesisNormalization d := velocitySynthesisNormalization_pos d
    exact_mod_cast hpos.ne'
  have hdil : (synthesisDilation : ℝ) • (((2 * Real.pi)⁻¹ : ℝ) • xi) = -xi := by
    rw [smul_smul, synthesisDilation]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hcalc : (-(2 * Real.pi) : ℝ) * ((2 * Real.pi)⁻¹ : ℝ) = -1 := by field_simp
    rw [hcalc, neg_smul, one_smul]
  rw [velocityAnalysis_eq g xi, ← hdil, velocitySynthesis_dilation, ← mul_assoc,
    inv_mul_cancel₀ hne, one_mul]

/-- **Mathlib's multiplier, evaluated at a direction.**  `Real.fourier_fderiv` delivers the
bundled `VectorFourier.fourierSMulRight (-innerSL ℝ)`; read at the direction `e` it is the scalar
`2π i ⟪w, e⟫`.  The two negations — the one in `-innerSL ℝ` and the one in
`fourierSMulRight`'s own `-(2πI)` — cancel, which is why the surviving sign is `+`.

The `change` is not cosmetic and is the reason this is a separate lemma.  `fourierSMulRight`
takes a **linear** pairing `V →L[ℝ] W →L[ℝ] ℝ`, so the `-innerSL ℝ` sitting inside the goal has
its semilinearity hom unified with `RingHom.id ℝ`, whereas `innerSL ℝ` is declared at
`starRingEnd ℝ`.  The two are `rfl`-defeq but not syntactically equal, so
`rw [ContinuousLinearMap.neg_apply]` and `simp [innerSL_apply_apply]` both fail to fire here
(`AGENTS.md`'s "defeq but not syntactically equal" trap).  A defeq-checking tactic closes it. -/
theorem fourierSMulRight_neg_innerSL_apply (F : EuclideanSpace ℝ (Fin d) → ℂ)
    (w e : EuclideanSpace ℝ (Fin d)) :
    VectorFourier.fourierSMulRight (-innerSL ℝ) F w e
      = ((2 * Real.pi * (⟪w, e⟫ : ℝ) : ℝ) : ℂ) * Complex.I * F w := by
  rw [VectorFourier.fourierSMulRight_apply]
  change -(2 * (Real.pi : ℂ) * Complex.I) • ((-(⟪w, e⟫ : ℝ)) • F w)
      = ((2 * Real.pi * (⟪w, e⟫ : ℝ) : ℝ) : ℂ) * Complex.I * F w
  rw [Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-- **The velocity multiplier.**

    velocityAnalysis (∂_{v_j} g) ξ = i ξ_j · velocityAnalysis g ξ .

Mathlib's `Real.fourier_fderiv` gives the multiplier `2πi⟪w,e_j⟫` at the frequency `w`; at
`w = (2π)⁻¹ • ξ` the two `2π`s cancel exactly, leaving `i ξ_j`.

Regime: every `d`, `j`, `ξ`; the hypotheses are Mathlib's verbatim. -/
theorem velocityAnalysis_fderiv_single {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable g volume) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (fderiv ℝ g) volume) (j : Fin d)
    (xi : EuclideanSpace ℝ (Fin d)) :
    velocityAnalysis (fun v => fderiv ℝ g v (EuclideanSpace.single j (1 : ℝ))) xi
      = Complex.I * ((xi j : ℝ) : ℂ) * velocityAnalysis g xi := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ) with hedef
  set w : EuclideanSpace ℝ (Fin d) := ((2 * Real.pi)⁻¹ : ℝ) • xi with hwdef
  have hwj : w j = ((2 * Real.pi)⁻¹ : ℝ) * xi j := rfl
  -- `⟪w, e_j⟫ = w j`.  `EuclideanSpace.inner_single_right` cannot be `rw`n here: its `inner`
  -- instance is `RCLike.innerProductSpace` at `𝕜 = ℝ`, the context's is
  -- `RCLike.toInnerProductSpaceReal`, and the two are `rfl`-defeq but not syntactically equal.
  have hsingle : (⟪w, e⟫ : ℝ) = w j := by
    have h : (inner ℝ w (EuclideanSpace.single j (1 : ℝ)) : ℝ)
        = 1 * (starRingEnd ℝ) (w.ofLp j) := EuclideanSpace.inner_single_right j (1 : ℝ) w
    rw [hedef]
    simpa using h
  have hinner : (⟪w, e⟫ : ℝ) = ((2 * Real.pi)⁻¹ : ℝ) * xi j := by rw [hsingle, hwj]
  -- Mathlib's transform of the vector-valued derivative, evaluated at `e`
  have happly : 𝓕 (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ g v e) w
      = 𝓕 (fderiv ℝ g) w e := (Real.fourier_continuousLinearMap_apply hg').symm
  -- Mathlib's multiplier `2πI⟪w,e⟫`, with the `(2π)⁻¹` of the dilation already inside `⟪w,e⟫`
  have hFD : 𝓕 (fderiv ℝ g) w e
      = ((2 * Real.pi * ((2 * Real.pi)⁻¹ * xi j) : ℝ) : ℂ) * Complex.I * 𝓕 g w := by
    rw [Real.fourier_fderiv hg hdiff hg']
    exact (fourierSMulRight_neg_innerSL_apply (𝓕 g) w e).trans (by rw [hinner])
  have hcoef : ((2 * Real.pi * ((2 * Real.pi)⁻¹ * xi j) : ℝ) : ℂ) * Complex.I
      = Complex.I * ((xi j : ℝ) : ℂ) := by
    rw [show (2 * Real.pi * ((2 * Real.pi)⁻¹ * xi j) : ℝ) = xi j by field_simp]
    ring
  calc velocityAnalysis (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ g v e) xi
      = 𝓕 (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ g v e) w :=
        velocityAnalysis_eq_fourier _ xi
    _ = 𝓕 (fderiv ℝ g) w e := happly
    _ = ((2 * Real.pi * ((2 * Real.pi)⁻¹ * xi j) : ℝ) : ℂ) * Complex.I * 𝓕 g w := hFD
    _ = Complex.I * ((xi j : ℝ) : ℂ) * 𝓕 g w := by rw [hcoef]
    _ = Complex.I * ((xi j : ℝ) : ℂ) * velocityAnalysis g xi := by
        rw [velocityAnalysis_eq_fourier g xi]

/-! ## The `L¹` sup bounds -/

/-- The conjugate character `e^{-i r}` of a real phase is unimodular.  This is the only fact the
two sup bounds below use about either character. -/
theorem norm_exp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-(Complex.I * (r : ℂ)))‖ = 1 := by
  have hrw : -(Complex.I * (r : ℂ)) = ((-r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hrw, Complex.norm_exp_ofReal_mul_I]

/-- **The `L¹` sup bound on the position analysis map.**  The character is unimodular, so the
only constant that survives is `boxCoeffConst d = (2π)^{-d/2}`.

**Unconditional**, so no integrability hypothesis appears: `‖∫ f‖ ≤ ∫ ‖f‖` holds at the Bochner
integral's junk value too, and at a `u` not integrable on the box both sides collapse to `0`.

Regime: every `d`, `k`, `u`; the box is `Q_d = (0, 2π]^d`. -/
theorem norm_boxCoeff_le (u : X d → ℂ) (k : LatticeVec d) :
    ‖boxCoeff u k‖
      ≤ boxCoeffConst d * ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d, ‖u x‖ := by
  have hN : (0 : ℝ) ≤ fourierModeNormalization d := fourierModeNormalization_nonneg d
  have hB : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  have hconst : ‖((fourierModeNormalization d : ℝ) : ℂ)⁻¹ *
      (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹‖ = boxCoeffConst d := by
    rw [norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hN, abs_of_nonneg hB.le, boxCoeffConst]
  have hintegrand : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        ‖u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))‖)
      = ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d, ‖u x‖ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [norm_mul, norm_exp_neg_I_mul_ofReal, mul_one]
  rw [boxCoeff_def, norm_mul, hconst]
  refine mul_le_mul_of_nonneg_left ?_ (boxCoeffConst_nonneg d)
  calc ‖∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))‖
      ≤ ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          ‖u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d, ‖u x‖ := hintegrand

/-- **The `L¹` sup bound on the velocity analysis map**, with no constant: the repo's velocity
analysis map is unnormalized.  Unconditional — at a non-integrable `g` the left side is the junk
value `0` and the right side is nonnegative. -/
theorem norm_velocityAnalysis_le (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    ‖velocityAnalysis g xi‖ ≤ ∫ v : EuclideanSpace ℝ (Fin d), ‖g v‖ := by
  rw [velocityAnalysis_def]
  calc ‖∫ v : EuclideanSpace ℝ (Fin d), g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ)))‖
      ≤ ∫ v : EuclideanSpace ℝ (Fin d),
          ‖g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ)))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ v : EuclideanSpace ℝ (Fin d), ‖g v‖ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        rw [norm_mul, norm_exp_neg_I_mul_ofReal, mul_one]

end

end Limit

end LandauDamping
