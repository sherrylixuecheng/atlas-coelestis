import LandauDamping.Limit.BareCancel.Dominated

/-!
# R9 Stage 2c — measurability of the exact-cancellation integrands, unregularized

Three of `Limit.CancelLicense`'s nine slots are measurability rather than size: `hmeas` (the
`(k, ℓ)`-integrand of the top-order pairing, fibrewise in `η`), the measurability half of
`hIA`/`hIC` (which `Limit/BareCancel/Dominated.lean` consumes), and `hcommmeas` (the commutator
coefficient field, against the **product** measure `coeffMeasure d d`).

None of them is an estimate, and none of them sees the field's decay.  What they need is exactly
what the class supplies at every retained moment: a.e.-strong measurability of each velocity fibre.
Everything else in the integrands is either a finite sum, a translation of the velocity frequency,
or one of the two continuous symbols (`Nonlinear.dtSymbol` and the Sobolev weight
`⟨k,η⟩^{q}`).

The one genuinely non-formal step is `hcommmeas`: `Limit.commCoeff` is a `tsum`, and a
Banach-valued `tsum` is not measurable unconditionally at this Mathlib version — the disclosure
`Limit.aestronglyMeasurable_shearDot` already records this for the shear.  It is measurable *given
summability of the lattice family*, which the caller has from the same envelope that produces the
`h2` slot, and the fibres are then glued into the product form by
`CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice`.

## Interval and regime

Every real `t`, every `d`, every Sobolev order `q`, every lattice mode and every velocity
frequency; no decay, no size and no horizon is read anywhere in this module.

## Source

No source label: measurability infrastructure for the licences of `eq:P15a-exact-cancel`.
Register entries `MATH-P15a-uniqueness-assembly` (residual (a)), `MATH-coeffmeasure-fibrewise`
(whose bridge `hcommmeas` consumes).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The two continuous symbols -/

/-- The Sobolev weight is a continuous function of the velocity frequency at a frozen mode. -/
theorem continuous_mixedBracket_rpow (q : ℝ) (k : LatticeVec d) :
    Continuous fun η : EuclideanSpace ℝ (Fin d) => mixedBracket k η ^ q :=
  (continuous_mixedBracket k).rpow_const fun η => Or.inl (mixedBracket_pos k η).ne'

/-- The *shifted* Sobolev weight, at the frequency the shear reads it. -/
theorem continuous_mixedBracket_rpow_shift (q t : ℝ) (m : LatticeVec d) (l : LatticeVec d) :
    Continuous fun η : EuclideanSpace ℝ (Fin d) =>
      mixedBracket m (η - t • latticeToEuclidean l) ^ q :=
  ((continuous_mixedBracket m).comp (continuous_id.sub continuous_const)).rpow_const
    fun η => Or.inl (mixedBracket_pos m (η - t • latticeToEuclidean l)).ne'

/-! ## The Sobolev-rescaled field -/

/-- Rescaling by `⟨k,η⟩^{q}` preserves fibrewise a.e.-strong measurability. -/
theorem aestronglyMeasurable_sobolevMulCoeff_fibre (q : ℝ) {g : MixedCoeffField d d}
    {k : LatticeVec d}
    (hg : AEStronglyMeasurable (g k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (sobolevMulCoeff q g k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hfun : sobolevMulCoeff q g k
      = fun η : EuclideanSpace ℝ (Fin d) => ((mixedBracket k η ^ q : ℝ) : ℂ) * g k η := by
    funext η
    rw [sobolevMulCoeff_apply]
  rw [hfun]
  exact ((Complex.continuous_ofReal.comp (continuous_mixedBracket_rpow q k)).aestronglyMeasurable
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).mul hg

/-! ## The top-order pairing integrand -/

/-- **`hmeas` in the abstract**: the `(k, ℓ)`-integrand of the top-order pairing is
a.e.-strongly measurable in `η` whenever the paired field's fibres are.

The integrand is `conj(û(k,η))·Σ_j E(ℓ)_j p_j(k,η) û(k−ℓ, η−tℓ)`: a conjugate (continuous), a
finite sum, the streaming symbol (`Limit.measurable_dtSymbol_fibre`) and one translated fibre
(`MeasureTheory.measurePreserving_sub_right`). -/
theorem aestronglyMeasurable_shearPairingIntegrand_fibre (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (u : MixedCoeffField d d)
    (hu : ∀ m : LatticeVec d,
      AEStronglyMeasurable (u m) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (k l : LatticeVec d) :
    AEStronglyMeasurable (shearPairingIntegrand t E u k l)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  have hshift : AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => u (k - l) (η - t • latticeToEuclidean l))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (hu (k - l)).comp_measurePreserving
      (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (t • latticeToEuclidean l))
  have hsum : AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
        * u (k - l) (η - t • latticeToEuclidean l))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hfun : (fun η : EuclideanSpace ℝ (Fin d) => ∑ j : Fin d, E l j
          * Nonlinear.dtSymbol t k η j * u (k - l) (η - t • latticeToEuclidean l))
        = ∑ j : Fin d, fun η : EuclideanSpace ℝ (Fin d) => E l j * Nonlinear.dtSymbol t k η j
            * u (k - l) (η - t • latticeToEuclidean l) := by
      funext η
      rw [Finset.sum_apply]
    rw [hfun]
    exact Finset.aestronglyMeasurable_sum _ fun j _ =>
      (aestronglyMeasurable_const.mul
        (measurable_dtSymbol_fibre t k j).aestronglyMeasurable).mul hshift
  have hfun : shearPairingIntegrand t E u k l
      = fun η : EuclideanSpace ℝ (Fin d) => (starRingEnd ℂ) (u k η)
          * ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
              * u (k - l) (η - t • latticeToEuclidean l) := by
    funext η
    rw [shearPairingIntegrand_apply]
  rw [hfun]
  exact (Complex.continuous_conj.comp_aestronglyMeasurable (hu k)).mul hsum

/-! ## The commutator coefficient field -/

/-- One `ℓ`-term of `Limit.commCoeff`, as a function of the velocity frequency, is a.e.-strongly
measurable.  The commutator weight `⟨k,η⟩^{q} − ⟨k−ℓ,η−tℓ⟩^{q}` is continuous in `η`, being a
difference of two `rpow`s of positive continuous functions. -/
theorem aestronglyMeasurable_commTerm_fibre (q t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    {g : MixedCoeffField d d}
    (hg : ∀ m : LatticeVec d,
      AEStronglyMeasurable (g m) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (k l : LatticeVec d) :
    AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
        * ((mixedBracket k η ^ q
            - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * g (k - l) (η - t • latticeToEuclidean l))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  have hshift : AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => g (k - l) (η - t • latticeToEuclidean l))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (hg (k - l)).comp_measurePreserving
      (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (t • latticeToEuclidean l))
  have hweight : AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ((mixedBracket k η ^ q
          - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (Complex.continuous_ofReal.comp ((continuous_mixedBracket_rpow q k).sub
      (continuous_mixedBracket_rpow_shift q t (k - l) l))).aestronglyMeasurable
  have hfun : (fun η : EuclideanSpace ℝ (Fin d) => ∑ j : Fin d, E l j
        * Nonlinear.dtSymbol t k η j
        * ((mixedBracket k η ^ q
            - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * g (k - l) (η - t • latticeToEuclidean l))
      = ∑ j : Fin d, fun η : EuclideanSpace ℝ (Fin d) => E l j * Nonlinear.dtSymbol t k η j
          * ((mixedBracket k η ^ q
              - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
          * g (k - l) (η - t • latticeToEuclidean l) := by
    funext η
    rw [Finset.sum_apply]
  rw [hfun]
  exact Finset.aestronglyMeasurable_sum _ fun j _ =>
    (((aestronglyMeasurable_const.mul
      (measurable_dtSymbol_fibre t k j).aestronglyMeasurable)).mul hweight).mul hshift

/-- **The commutator coefficient field has a.e.-strongly measurable fibres**, given lattice
summability of its own series — the same `h2`-shaped hypothesis the licence's caller already
holds.  The route is the partial sums, as in `Limit.aestronglyMeasurable_shearDot`. -/
theorem aestronglyMeasurable_commCoeff_fibre (q t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    {g : MixedCoeffField d d}
    (hg : ∀ m : LatticeVec d,
      AEStronglyMeasurable (g m) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (k : LatticeVec d)
    (hsum : ∀ η : EuclideanSpace ℝ (Fin d), Summable fun l : LatticeVec d =>
      ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
        * ((mixedBracket k η ^ q
            - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * g (k - l) (η - t • latticeToEuclidean l)) :
    AEStronglyMeasurable (commCoeff q t E g k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  set G : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ := fun l η =>
    ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
      * ((mixedBracket k η ^ q
          - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
      * g (k - l) (η - t • latticeToEuclidean l) with hG
  have hGm : ∀ l : LatticeVec d,
      AEStronglyMeasurable (G l) (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun l =>
    aestronglyMeasurable_commTerm_fibre q t E hg k l
  have hpart : ∀ s : Finset (LatticeVec d),
      AEStronglyMeasurable (fun η : EuclideanSpace ℝ (Fin d) => ∑ l ∈ s, G l η)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro s
    have hfun : (fun η : EuclideanSpace ℝ (Fin d) => ∑ l ∈ s, G l η) = ∑ l ∈ s, G l := by
      funext η
      rw [Finset.sum_apply]
    rw [hfun]
    exact Finset.aestronglyMeasurable_sum s fun l _ => hGm l
  have hfun : commCoeff q t E g k = fun η : EuclideanSpace ℝ (Fin d) =>
      ∑' l : LatticeVec d, G l η := by
    funext η
    rw [commCoeff_apply]
  rw [hfun]
  refine aestronglyMeasurable_of_tendsto_ae
    (Filter.atTop : Filter (Finset (LatticeVec d))) hpart ?_
  filter_upwards with η
  exact (hsum η).hasSum

/-- **`hcommmeas` in the abstract**: the commutator coefficient field is a.e.-strongly measurable
against the product measure `coeffMeasure d d`, by gluing the fibres above.  Legitimate because
the lattice factor of `CylinderFourier.CoeffIndex d d` is countable and discrete. -/
theorem aestronglyMeasurable_commCoeff_coeffMeasure (q t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    {g : MixedCoeffField d d}
    (hg : ∀ m : LatticeVec d,
      AEStronglyMeasurable (g m) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsum : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), Summable fun l : LatticeVec d =>
      ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
        * ((mixedBracket k η ^ q
            - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * g (k - l) (η - t • latticeToEuclidean l)) :
    AEStronglyMeasurable (mixedCoeffUncurry (commCoeff q t E g)) (coeffMeasure d d) :=
  aestronglyMeasurable_coeffMeasure_of_forall_slice fun k =>
    aestronglyMeasurable_commCoeff_fibre q t E hg k (hsum k)

end

end Limit

end LandauDamping
