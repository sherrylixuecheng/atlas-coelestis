import LandauDamping.Limit.Existence.EnvelopeShear

/-!
# P20 Layer C — the difference (Lipschitz) form of the envelope closure table

P18 landed the ball estimate for `eq:reg-profile`'s vector field and **no** difference form; this
module supplies it, in the pointwise envelope. It is the contraction's engine: blueprint items 13–18
in the envelope rather than in `X_low`.

## Where the linearity comes from, and what it costs

The vector field is *bilinear* in the datum, once through the field `𝓕_ε[c]` and once through the
sheared family, so every difference splits by the two-term telescope

    E·u − E'·u' = E·(u − u') + (E − E')·u' ,

which is `Limit.shearDot_bilinear_telescope_of_support` — an identity between **finite** sums,
because `Π_ε` supports both fields on the same finite mode set. No summability hypothesis appears
anywhere in this module for that reason (contrast `Limit/Profile/Algebra.lean`'s five-term
telescopes, which carry one `Summable` hypothesis per summand).

The one place a genuine analytic input is needed is the linearity of the field in its datum:
`𝓕_ε` factors through `Ĵ_ε`, which is a Bochner integral, and `∫(f − g) = ∫f − ∫g` needs both
integrands integrable. `Limit.integrable_heat_mul_fibre_of_envBound` supplies that from the
**envelope plus fibrewise measurability** — no `MixedCoeffL2`, which is what the landed
`FieldTrace.Jeps_sub` and `Limit.fieldCoeff_sub_fun` require and what an envelope-only class does
not have.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every `0 ≤ t`, every `W` with `C_W > 0`, `γ ≥ 1`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile` / `def:P15-eqn`
(`:257–279`) — the difference form of the closure statement. No item carries a source label of its
own.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Integrability and linearity of the regularized coefficient -/

/-- **The heat-convolution integrand is integrable, from the envelope and fibrewise
measurability.**

The dominating function is `S·Θ_ε(η − ·)`, integrable because `Θ_ε` is; measurability of the
integrand is continuity of the kernel factor times the hypothesis. **This replaces
`FieldTrace.MixedCoeffL2` as the input to every linearity statement below** — the envelope class
carries a sup bound and fibre measurability, not an `L²` bound. -/
theorem integrable_heat_mul_fibre_of_envBound {ε q0 S : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    {c : MixedCoeffField d d} (h : EnvBound q0 S c) (k : LatticeVec d)
    (hmeas : AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (η : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (thetaepsHeat ε (η - ξ) : ℂ) * c k ξ) volume := by
  have hS0 : (0 : ℝ) ≤ S := h.nonneg
  have hker : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε (η - ξ))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (integrable_thetaepsHeat (n := d) hε).comp_sub_left η
  have hdom : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε (η - ξ) * S) volume :=
    hker.mul_const S
  have hcontk : Continuous
      (fun ξ : EuclideanSpace ℝ (Fin d) => ((thetaepsHeat ε (η - ξ) : ℝ) : ℂ)) := by
    have hth : Continuous (thetaepsHeat ε : EuclideanSpace ℝ (Fin d) → ℝ) := by
      unfold thetaepsHeat
      fun_prop
    exact Complex.continuous_ofReal.comp (hth.comp (continuous_const.sub continuous_id))
  refine Integrable.mono' hdom (hcontk.aestronglyMeasurable.mul hmeas) ?_
  filter_upwards with ξ
  have hθ : (0 : ℝ) ≤ thetaepsHeat ε (η - ξ) := thetaepsHeat_nonneg hε _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ]
  exact mul_le_mul_of_nonneg_left (h.norm_le hq0 k ξ) hθ

/-- **`Ĵ_ε` is additive on envelope-bounded, fibrewise measurable data.**
`MeasureTheory.integral_sub` at `integrable_heat_mul_fibre_of_envBound`. -/
theorem Jeps_sub_of_envBound {ε q0 S S' : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    {c c' : MixedCoeffField d d} (h : EnvBound q0 S c) (h' : EnvBound q0 S' c')
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmeas' : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c' k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    Jeps ε (c - c') k η = Jeps ε c k η - Jeps ε c' k η := by
  have h1 := integrable_heat_mul_fibre_of_envBound hε hq0 h k (hmeas k) η
  have h2 := integrable_heat_mul_fibre_of_envBound hε hq0 h' k (hmeas' k) η
  rw [Jeps_apply, Jeps_apply, Jeps_apply, ← mul_sub, ← integral_sub h1 h2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Pi.sub_apply, mul_sub]

/-- **The regularized field is additive in its datum**, on envelope-bounded, fibrewise measurable
data. Pointwise in the mode and the component. -/
theorem fieldCoeff_sub_of_envBound {ε q0 S S' : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (W : LatticeVec d → ℂ) {c c' : MixedCoeffField d d} (h : EnvBound q0 S c)
    (h' : EnvBound q0 S' c')
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmeas' : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c' k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (t : ℝ) (l : LatticeVec d) (j : Fin d) :
    fieldCoeff ε W (c - c') t l j = fieldCoeff ε W c t l j - fieldCoeff ε W c' t l j := by
  rw [fieldCoeff_apply, fieldCoeff_apply, fieldCoeff_apply, densityTrace_def, densityTrace_def,
    densityTrace_def, Jeps_sub_of_envBound hε hq0 h h' hmeas hmeas' l _]
  ring

/-- **The difference of two regularized fields is bounded by the difference's envelope**, with the
same `ε`-free, `t`-free constant `C_W`. -/
theorem norm_fieldCoeff_sub_le_of_envBound {ε q0 S S' Sd C_W gamma : ℝ} (hε : 0 < ε)
    (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {c c' : MixedCoeffField d d} (h : EnvBound q0 S c) (h' : EnvBound q0 S' c')
    (hd : EnvBound q0 Sd (c - c'))
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmeas' : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c' k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (t : ℝ) (l : LatticeVec d) (j : Fin d) :
    ‖fieldCoeff ε W c t l j - fieldCoeff ε W c' t l j‖ ≤ C_W * Sd := by
  rw [← fieldCoeff_sub_of_envBound hε hq0 W h h' hmeas hmeas' t l j]
  exact norm_fieldCoeff_le_of_envBound hε hq0 hCW hgam W hW hd t l j

/-! ## The bilinear telescope, on a finite mode support -/

/-- **The two-term bilinear telescope of the shear product**, on fields supported in a common
`Finset` of modes:

    E·u − E'·u' = E·(u − u') + (E − E')·u' .

An identity between finite sums; **no summability hypothesis**, which is the whole benefit of
`Π_ε`'s finite support here. -/
theorem shearDot_bilinear_telescope_of_support (t : ℝ) (s : Finset (LatticeVec d))
    (E E' : LatticeVec d → Fin d → ℂ) (hE : ∀ l ∉ s, ∀ j : Fin d, E l j = 0)
    (hE' : ∀ l ∉ s, ∀ j : Fin d, E' l j = 0) (u u' : Fin d → MixedCoeffField d d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    shearDot t E u k η - shearDot t E' u' k η
      = shearDot t E (fun j m ξ => u j m ξ - u' j m ξ) k η
        + shearDot t (fun l j => E l j - E' l j) u' k η := by
  classical
  have hEd : ∀ l ∉ s, ∀ j : Fin d, E l j - E' l j = 0 := by
    intro l hl j
    rw [hE l hl j, hE' l hl j, sub_zero]
  rw [shearDot_eq_finsetSum_of_support t s E hE u k η,
    shearDot_eq_finsetSum_of_support t s E' hE' u' k η,
    shearDot_eq_finsetSum_of_support t s E hE (fun j m ξ => u j m ξ - u' j m ξ) k η,
    shearDot_eq_finsetSum_of_support t s (fun l j => E l j - E' l j) hEd u' k η,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## The two Lipschitz estimates -/

/-- **The background term is Lipschitz in the datum, with the same constant as the ball estimate:**

    ⟨k,η⟩^{q0}‖(𝓕_ε[c]·g)(k,η) − (𝓕_ε[c']·g)(k,η)‖ ≤ Σ_ε(q0,t)·C_W·S_δ·S_g ,

where `S_δ` is the envelope of `c − c'`. **Linear in the datum**, so the difference form is the ball
estimate at the difference and nothing more — blueprint item 14's observation, in the envelope. -/
theorem envBound_regBg_sub {ε q0 S S' Sd Sg C_W gamma t T : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (htT : |t| ≤ T) (hSg0 : 0 ≤ Sg)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {c c' : MixedCoeffField d d} (h : EnvBound q0 S c) (h' : EnvBound q0 S' c')
    (hd : EnvBound q0 Sd (c - c'))
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmeas' : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c' k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (g : Fin d → MixedCoeffField d d) (hg : ∀ j : Fin d, EnvBound q0 Sg (g j)) :
    EnvBound q0 (shearEnvConst d hε q0 T * (C_W * Sd * Sg))
      (fun k η => regBg ε W t c g k η - regBg ε W t c' g k η) := by
  have hEd : ∀ (l : LatticeVec d) (j : Fin d),
      fieldCoeff ε W c t l j - fieldCoeff ε W c' t l j = fieldCoeff ε W (c - c') t l j :=
    fun l j => (fieldCoeff_sub_of_envBound hε hq0 W h h' hmeas hmeas' t l j).symm
  have hid : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      regBg ε W t c g k η - regBg ε W t c' g k η = regBg ε W t (c - c') g k η := by
    intro k η
    rw [regBg, regBg, regBg,
      shearDot_eq_finsetSum_of_support t (regModes (d := d) hε) (fieldCoeff ε W c t)
        (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j) g k η,
      shearDot_eq_finsetSum_of_support t (regModes (d := d) hε) (fieldCoeff ε W c' t)
        (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W c' t hl j) g k η,
      shearDot_eq_finsetSum_of_support t (regModes (d := d) hε) (fieldCoeff ε W (c - c') t)
        (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W (c - c') t hl j) g k η,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hEd l j]
    ring
  intro k η
  calc mixedBracket k η ^ q0 * ‖regBg ε W t c g k η - regBg ε W t c' g k η‖
      = mixedBracket k η ^ q0 * ‖regBg ε W t (c - c') g k η‖ := by rw [hid k η]
    _ ≤ shearEnvConst d hε q0 T * (C_W * Sd * Sg) :=
        envBound_regBg hε hq0 htT hSg0 hCW hgam W hW hd g hg k η

/-- **The quadratic term is Lipschitz on a ball**, with the two-term bilinear constant:

    ⟨k,η⟩^{q0}‖S_ε(𝓕_ε[c]·𝒟ₜS_ε c) − S_ε(𝓕_ε[c']·𝒟ₜS_ε c')‖
      ≤ Σ_ε(q0,t)·(C_W·S·(1+t)·ε⁻¹·S_δ + C_W·S_δ·(1+t)·ε⁻¹·S') .

The constant is **proportional to the two data's envelopes**, so it is a Lipschitz constant on a
ball rather than a global one — the pointwise counterpart of the blueprint's item 16 and the reason
the local existence time depends on the ball radius. -/
theorem envBound_regQuad_sub {ε q0 S S' Sd C_W gamma t T : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (htT : |t| ≤ T) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {c c' : MixedCoeffField d d} (h : EnvBound q0 S c) (h' : EnvBound q0 S' c')
    (hd : EnvBound q0 Sd (c - c'))
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmeas' : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c' k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η ^ q0 * ‖regQuad ε W t c k η - regQuad ε W t c' k η‖
      ≤ shearEnvConst d hε q0 T * (C_W * S * ((1 + T) * ε⁻¹ * Sd))
        + shearEnvConst d hε q0 T * (C_W * Sd * ((1 + T) * ε⁻¹ * S')) := by
  classical
  have hT0 : (0 : ℝ) ≤ T := le_trans (abs_nonneg t) htT
  have hεinv : (0 : ℝ) ≤ ε⁻¹ := by positivity
  have hT1 : (0 : ℝ) ≤ 1 + T := by linarith
  have hS0 : (0 : ℝ) ≤ S := h.nonneg
  have hS'0 : (0 : ℝ) ≤ S' := h'.nonneg
  have hSd0 : (0 : ℝ) ≤ Sd := hd.nonneg
  have hM0 : (0 : ℝ) ≤ C_W * S := mul_nonneg hCW.le hS0
  have hMd0 : (0 : ℝ) ≤ C_W * Sd := mul_nonneg hCW.le hSd0
  have hInnD : (0 : ℝ) ≤ (1 + T) * ε⁻¹ * Sd := by positivity
  have hInnS : (0 : ℝ) ≤ (1 + T) * ε⁻¹ * S' := by positivity
  -- the two shear legs
  have htel := shearDot_bilinear_telescope_of_support t (regModes (d := d) hε)
    (fieldCoeff ε W c t) (fieldCoeff ε W c' t)
    (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j)
    (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W c' t hl j)
    (dtMul t (Seps ε c)) (dtMul t (Seps ε c')) k η
  -- the inner difference is the streaming multiplier at the difference
  have hinner : (fun (j : Fin d) (m : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)) =>
        dtMul t (Seps ε c) j m ξ - dtMul t (Seps ε c') j m ξ)
      = dtMul t (Seps ε (c - c')) := by
    funext j m ξ
    have hsub : (c - c') m ξ = c m ξ - c' m ξ := rfl
    rw [dtMul_apply, dtMul_apply, dtMul_apply, Seps_apply, Seps_apply, Seps_apply, hsub]
    ring
  -- the two envelope bounds
  have hA : EnvBound q0 (shearEnvConst d hε q0 T * (C_W * S * ((1 + T) * ε⁻¹ * Sd)))
      (shearDot t (fieldCoeff ε W c t) (dtMul t (Seps ε (c - c')))) :=
    envBound_shearDot_of_support hε hq0 hM0 hInnD htT (fieldCoeff ε W c t)
      (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j)
      (fun l j => norm_fieldCoeff_le_of_envBound hε hq0 hCW hgam W hW h t l j)
      (dtMul t (Seps ε (c - c'))) (fun j => envBound_dtMul_Seps hε htT hd j)
  have hB : EnvBound q0 (shearEnvConst d hε q0 T * (C_W * Sd * ((1 + T) * ε⁻¹ * S')))
      (shearDot t (fun l j => fieldCoeff ε W c t l j - fieldCoeff ε W c' t l j)
        (dtMul t (Seps ε c'))) := by
    refine envBound_shearDot_of_support hε hq0 hMd0 hInnS htT
      (fun l j => fieldCoeff ε W c t l j - fieldCoeff ε W c' t l j) ?_ ?_
      (dtMul t (Seps ε c')) (fun j => envBound_dtMul_Seps hε htT h' j)
    · intro l hl j
      have h1 := fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j
      have h2 := fieldCoeff_eq_zero_of_not_mem_regModes hε W c' t hl j
      change fieldCoeff ε W c t l j - fieldCoeff ε W c' t l j = 0
      rw [h1, h2, sub_zero]
    · intro l j
      exact norm_fieldCoeff_sub_le_of_envBound hε hq0 hCW hgam W hW h h' hd hmeas hmeas' t l j
  -- assemble: the outer `S_ε` is a contraction, and the telescope is the sum of the two legs
  have hsum := (hA.add hB) k η
  have hdiff : regQuad ε W t c k η - regQuad ε W t c' k η
      = ((sepsSymbol ε k η : ℝ) : ℂ)
        * (shearDot t (fieldCoeff ε W c t) (dtMul t (Seps ε (c - c'))) k η
          + shearDot t (fun l j => fieldCoeff ε W c t l j - fieldCoeff ε W c' t l j)
              (dtMul t (Seps ε c')) k η) := by
    rw [regQuad, regQuad, Seps_apply, Seps_apply, ← mul_sub, htel, hinner]
  have hσ : ‖((sepsSymbol ε k η : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sepsSymbol_nonneg ε k η)]
    exact sepsSymbol_le_one ε k η
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  rw [hdiff, norm_mul]
  refine le_trans ?_ hsum
  have hstep : mixedBracket k η ^ q0
        * (‖((sepsSymbol ε k η : ℝ) : ℂ)‖
            * ‖shearDot t (fieldCoeff ε W c t) (dtMul t (Seps ε (c - c'))) k η
              + shearDot t (fun l j => fieldCoeff ε W c t l j - fieldCoeff ε W c' t l j)
                  (dtMul t (Seps ε c')) k η‖)
      ≤ mixedBracket k η ^ q0
        * (1 * ‖shearDot t (fieldCoeff ε W c t) (dtMul t (Seps ε (c - c'))) k η
              + shearDot t (fun l j => fieldCoeff ε W c t l j - fieldCoeff ε W c' t l j)
                  (dtMul t (Seps ε c')) k η‖) := by
    refine mul_le_mul_of_nonneg_left ?_ hw0
    exact mul_le_mul_of_nonneg_right hσ (norm_nonneg _)
  refine le_trans hstep (le_of_eq ?_)
  rw [one_mul]

end

end Limit

end LandauDamping
