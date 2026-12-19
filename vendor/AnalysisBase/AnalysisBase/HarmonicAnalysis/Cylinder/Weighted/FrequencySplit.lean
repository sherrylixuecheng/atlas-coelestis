import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.CoeffSq

/-!
# Splitting the weighted coefficient square over a frequency region

`Weighted/CoeffSq.lean` supplies monotonicity in the weight (`weightedCoeffSq_mono_weight`), in the
field (`weightedCoeffSq_mono_field`) and the crude constant-`4` subadditivity in the field
(`weightedCoeffSq_add_le`). None of those splits an *index set*, and every low/high-frequency
argument needs exactly that: bound the weight one way where `⟨k,η⟩ ≤ R` and another way where
`⟨k,η⟩ > R`, then add.

That is the whole content of this module:

    (∀ k η, W k η ≤ W₀ k η ∨ W k η ≤ W₁ k η)  ⟹  𝓜(Wa) ≤ 𝓜(W₀a) + 𝓜(W₁a) .

**The disjunction is pointwise and needs no measurable set, no indicator and no decidability.**
That is deliberate: the region is usually `{(k,η) : ⟨k,η⟩ ≤ R}`, whose indicator would have to be
carried through `ENNReal.ofReal` and re-proved measurable at every use site, whereas the honest
content of the split is only that *at each frequency, at least one of the two bounds holds*.

## Why measurability is a hypothesis here

`∫⁻` is a supremum over simple functions below the integrand and is therefore **super**additive
without hypotheses; the direction this module needs is the other one. So the two majorant weights
and the coefficient field carry the same measurability hypotheses `weightedCoeffSq_eq_lintegral`
does, and for the same reason. This is the disclosed weakening (h) of `Weighted/CoeffSq.lean`, not
a new one.

The real form additionally needs the two majorant functionals to be finite, because `toReal` sends
`⊤` to the junk value `0` and a real comparison whose dominating side is infinite is false.
-/

namespace CylinderFourier

open MeasureTheory ENNReal

variable {d n : ℕ}

/-- **The frequency split**, in `ℝ≥0∞`. If at every frequency the weight is dominated by *one of*
two majorants, then the functional is dominated by the sum of the two majorants' functionals.

No hypothesis on the region: only the pointwise disjunction. -/
theorem weightedCoeffSq_le_add_of_le_or {W W₀ W₁ : MixedWeight d n}
    (hW : ∀ k, Measurable (W k)) (hW₀ : ∀ k, Measurable (W₀ k)) (hW₁ : ∀ k, Measurable (W₁ k))
    (h : ∀ k η, W k η ≤ W₀ k η ∨ W k η ≤ W₁ k η)
    {a : CoeffIndex d n → ℂ} (ha : AEStronglyMeasurable a (coeffMeasure d n)) :
    weightedCoeffSq W a ≤ weightedCoeffSq W₀ a + weightedCoeffSq W₁ a := by
  have hm : ∀ V : MixedWeight d n, (∀ k, Measurable (V k)) →
      AEMeasurable (fun p : CoeffIndex d n => ENNReal.ofReal (V p.1 p.2) ^ 2 * ‖a p‖ₑ ^ 2)
        (coeffMeasure d n) := by
    intro V hV
    exact ((((measurable_weight_uncurry hV).ennreal_ofReal).pow_const 2).aemeasurable).mul
      (ha.enorm.pow_const 2)
  have hpt : ∀ p : CoeffIndex d n,
      ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖a p‖ₑ ^ 2
        ≤ ENNReal.ofReal (W₀ p.1 p.2) ^ 2 * ‖a p‖ₑ ^ 2
            + ENNReal.ofReal (W₁ p.1 p.2) ^ 2 * ‖a p‖ₑ ^ 2 := by
    rintro ⟨k, η⟩
    rcases h k η with hle | hle
    · exact le_trans (by gcongr) le_self_add
    · exact le_trans (by gcongr) le_add_self
  rw [weightedCoeffSq_eq_lintegral hW ha, weightedCoeffSq_eq_lintegral hW₀ ha,
    weightedCoeffSq_eq_lintegral hW₁ ha, ← lintegral_add_left' (hm W₀ hW₀)]
  exact lintegral_mono hpt

/-- **The frequency split**, in `ℝ`, at the square-root scale:

    √𝓜(Wa) ≤ √𝓜(W₀a) + √𝓜(W₁a) .

Both majorant functionals are assumed finite; without that the left-hand side can be finite while
the right-hand side collapses to `0`. -/
theorem coeffNorm_le_add_of_le_or {W W₀ W₁ : MixedWeight d n}
    (hW : ∀ k, Measurable (W k)) (hW₀ : ∀ k, Measurable (W₀ k)) (hW₁ : ∀ k, Measurable (W₁ k))
    (h : ∀ k η, W k η ≤ W₀ k η ∨ W k η ≤ W₁ k η)
    {a : CoeffIndex d n → ℂ} (ha : AEStronglyMeasurable a (coeffMeasure d n))
    (h₀ : weightedCoeffSq W₀ a ≠ ⊤) (h₁ : weightedCoeffSq W₁ a ≠ ⊤) :
    Real.sqrt (weightedCoeffSq W a).toReal
      ≤ Real.sqrt (weightedCoeffSq W₀ a).toReal + Real.sqrt (weightedCoeffSq W₁ a).toReal := by
  have hsum : weightedCoeffSq W₀ a + weightedCoeffSq W₁ a ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨h₀, h₁⟩
  have hreal : (weightedCoeffSq W a).toReal
      ≤ (weightedCoeffSq W₀ a).toReal + (weightedCoeffSq W₁ a).toReal := by
    have hmono := ENNReal.toReal_mono hsum (weightedCoeffSq_le_add_of_le_or hW hW₀ hW₁ h ha)
    rwa [ENNReal.toReal_add h₀ h₁] at hmono
  have hx : (0 : ℝ) ≤ (weightedCoeffSq W₀ a).toReal := ENNReal.toReal_nonneg
  have hy : (0 : ℝ) ≤ (weightedCoeffSq W₁ a).toReal := ENNReal.toReal_nonneg
  have hsqrt : Real.sqrt ((weightedCoeffSq W₀ a).toReal + (weightedCoeffSq W₁ a).toReal)
      ≤ Real.sqrt (weightedCoeffSq W₀ a).toReal + Real.sqrt (weightedCoeffSq W₁ a).toReal := by
    rw [show Real.sqrt (weightedCoeffSq W₀ a).toReal + Real.sqrt (weightedCoeffSq W₁ a).toReal
        = Real.sqrt ((Real.sqrt (weightedCoeffSq W₀ a).toReal
            + Real.sqrt (weightedCoeffSq W₁ a).toReal) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    have h0 := Real.sq_sqrt hx
    have h1 := Real.sq_sqrt hy
    nlinarith [Real.sqrt_nonneg (weightedCoeffSq W₀ a).toReal,
      Real.sqrt_nonneg (weightedCoeffSq W₁ a).toReal]
  exact le_trans (Real.sqrt_le_sqrt hreal) hsqrt

end CylinderFourier
