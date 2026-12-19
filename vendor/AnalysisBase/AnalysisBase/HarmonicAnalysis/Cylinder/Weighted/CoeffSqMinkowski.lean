import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.CoeffSq

/-!
# The sharp Minkowski inequality for the weighted coefficient square functional

`Weighted/CoeffSq.lean` proves `weightedCoeffSq_add_le`, the **crude** closure estimate

`𝓜(W(a+b)) ≤ 4 (𝓜(Wa) + 𝓜(Wb))`,

deliberately: any finite constant closes the subspace, and the crude route needs no
nonnegativity of the weight. That constant is useless to a consumer who needs the *triangle
inequality* — e.g. a reverse-triangle step whose error term must tend to `0`, where any constant
`> 1` leaves a non-vanishing limsup.

This module supplies the sharp form, on **raw coefficient fields**:

`√𝓜(W(a+b)) ≤ √𝓜(Wa) + √𝓜(Wb)`.

`Weighted/Space.lean`'s `weightedNorm_add_le` is the same inequality for elements of
`CylinderL2 d n`, reached through `weightedFourierSq`; it is not applicable to a bare
`a : CoeffIndex d n → ℂ`, which is what the coefficient-level consumers hold. The route is
identical, though: `weightedCoeffSq_eq_eLpNorm_sq` turns each `√𝓜` into an
`eLpNorm _ 2 (coeffMeasure d n)` and `eLpNorm_add_le` does the rest. Nonnegativity of the weight
enters exactly through that identity, which is why `hWnn` appears here and not in
`weightedCoeffSq_add_le`.

The file sits beside `CoeffSq.lean` rather than inside it so that adding it does not invalidate
that module's `.olean` for its many downstream importers; it imports only `CoeffSq`, so the
coefficient layer stays below `Weighted/Space.lean`.

Main declarations:

* `CylinderFourier.aestronglyMeasurable_weight_mul` — the raw-coefficient-field sibling of
  `aestronglyMeasurable_weightSymbol_mul`.
* `CylinderFourier.sqrt_weightedCoeffSq_toReal` — `√𝓜(Wa)` **is** the `eLpNorm`; unconditional
  in the finiteness of `𝓜(Wa)`, since both sides degenerate to `0` at the junk value.
* `CylinderFourier.eLpNorm_weight_mul_ne_top` — finiteness transfer.
* `CylinderFourier.coeffNorm_add_le` — the sharp Minkowski inequality.
-/

namespace CylinderFourier

open MeasureTheory
open scoped ENNReal CylinderFourier

variable {d n : ℕ}

/-- The weighted coefficient field `p ↦ W(p) a(p)` is a.e. strongly measurable whenever the
weight is per-`k` measurable and `a` is. Raw-coefficient-field sibling of
`aestronglyMeasurable_weightSymbol_mul`, which is stated for `Fcyl d n f`. -/
theorem aestronglyMeasurable_weight_mul {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    {a : CoeffIndex d n → ℂ} (ha : AEStronglyMeasurable a (coeffMeasure d n)) :
    AEStronglyMeasurable (fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ) * a p)
      (coeffMeasure d n) :=
  ((Complex.measurable_ofReal.comp (measurable_weight_uncurry hW)).aestronglyMeasurable).mul ha

/-- **`√𝓜(Wa)` is the `L²(coeffMeasure)` norm of the weighted coefficient field.**

Unconditional in the finiteness of `𝓜(Wa)`: at the junk value both sides are `0`
(`(⊤ : ℝ≥0∞).toReal = 0` and `√0 = 0`), exactly as for `weightedNorm_eq_toReal_eLpNorm`. This is
what lets it underlie `coeffNorm_add_le` without threading finiteness through the rewrite. -/
theorem sqrt_weightedCoeffSq_toReal {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    (hWnn : ∀ k η, 0 ≤ W k η) {a : CoeffIndex d n → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d n)) :
    Real.sqrt (weightedCoeffSq W a).toReal
      = (eLpNorm (fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ) * a p) 2
          (coeffMeasure d n)).toReal := by
  rw [weightedCoeffSq_eq_eLpNorm_sq hW hWnn ha, ENNReal.toReal_pow,
    Real.sqrt_sq ENNReal.toReal_nonneg]

/-- Finiteness of `𝓜(Wa)` transfers to the `eLpNorm`, since the latter squares to the former. -/
theorem eLpNorm_weight_mul_ne_top {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    (hWnn : ∀ k η, 0 ≤ W k η) {a : CoeffIndex d n → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d n)) (hat : weightedCoeffSq W a ≠ ⊤) :
    eLpNorm (fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ) * a p) 2 (coeffMeasure d n)
      ≠ ⊤ := by
  have hsq : eLpNorm (fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ) * a p) 2
      (coeffMeasure d n) ^ 2 ≠ ⊤ := by
    rw [← weightedCoeffSq_eq_eLpNorm_sq hW hWnn ha]
    exact hat
  intro htop
  rw [htop] at hsq
  simp at hsq

/-- **The sharp Minkowski inequality for `weightedCoeffSq`, on raw coefficient fields.**

`√𝓜(W(a+b)) ≤ √𝓜(Wa) + √𝓜(Wb)`, with constant `1` — the triangle inequality proper, as opposed
to `weightedCoeffSq_add_le`'s deliberately crude constant `4`.

Both `a` and `b` are assumed to have finite functional, which is what makes the `ℝ≥0∞`-to-`ℝ`
passage lossless; without it the left-hand side could be finite junk while the right-hand side
collapses to `0`. Nonnegativity of the weight is needed by `weightedCoeffSq_eq_eLpNorm_sq`. -/
theorem coeffNorm_add_le {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    (hWnn : ∀ k η, 0 ≤ W k η) {a b : CoeffIndex d n → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d n))
    (hb : AEStronglyMeasurable b (coeffMeasure d n))
    (hat : weightedCoeffSq W a ≠ ⊤) (hbt : weightedCoeffSq W b ≠ ⊤) :
    Real.sqrt (weightedCoeffSq W (a + b)).toReal
      ≤ Real.sqrt (weightedCoeffSq W a).toReal + Real.sqrt (weightedCoeffSq W b).toReal := by
  have hcong : (fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ) * (a + b) p)
      = (fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ) * a p)
        + fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ) * b p := by
    funext p
    simp [mul_add]
  rw [sqrt_weightedCoeffSq_toReal hW hWnn (ha.add hb), sqrt_weightedCoeffSq_toReal hW hWnn ha,
    sqrt_weightedCoeffSq_toReal hW hWnn hb, hcong,
    ← ENNReal.toReal_add (eLpNorm_weight_mul_ne_top hW hWnn ha hat)
      (eLpNorm_weight_mul_ne_top hW hWnn hb hbt)]
  refine ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨eLpNorm_weight_mul_ne_top hW hWnn ha hat,
      eLpNorm_weight_mul_ne_top hW hWnn hb hbt⟩) ?_
  exact eLpNorm_add_le (by norm_num)

end CylinderFourier
