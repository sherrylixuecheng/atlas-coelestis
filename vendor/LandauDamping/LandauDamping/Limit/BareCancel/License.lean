import LandauDamping.Limit.BareCancel.Measurability

/-!
# R9 Stage 2d — `Limit.CancelLicense`, **derived at the unregularized field**

`Limit.cancelLicense_reg` (`Limit/Existence/Barrier/Energy.lean`) discharges all nine analytic
slots of `eq:P15a-exact-cancel` at the *regularized* field, and the register entry
`MATH-P15a-uniqueness-assembly` records precisely why that proof does not transfer: it spends
`Π_ε`'s finite mode support (which makes four of the slots finite sums) and the Gaussian symbol
`σ_ε` (which supplies the decay `⟨k,η⟩^{−2(d+1)}` the `η`-integral and the `k`-sum need).
`Limit.bareFieldCoeff` has neither.

**This module discharges all nine at the bare field**, from three hypotheses and nothing else:

* `hE` — the field has finite `ℓ¹` mass on the lattice, componentwise.  This is the landed
  `Limit.UnregClass.summable_bareFieldCoeff`, i.e. class data.
* `hgmeas` — the datum has a.e.-strongly measurable velocity fibres.  Class data
  (`UnregProfileSolution.measFibre`), and in fact class members have *continuous* fibres.
* `henv` — the **decaying** pointwise envelope

      ⟨k, η⟩^{2q + 1 + 2ρ} · ‖ĝ(k, η)‖  ≤  S ,        d < ρ .

Nothing here is regularized, Gevrey, exponential or solution-specific; every hypothesis is a
statement about one coefficient field, so the licence is available for *whichever* member of a
compared pair — or for their difference — it is asked of.  That symmetry is the whole point.

## The one thing this costs, stated exactly

`Limit.UnregClass` supplies a pointwise envelope at order `q₀` and no better
(`Limit.UnregClass.envBound_moment`), because the Sobolev sup trace spends `d + 1` orders of the
class's `L²` datum and that datum sits at `p_mid = q₀ + d + 1`.  At `q := q₀` the hypothesis `(★)`
asks for order `2q₀ + 1 + 2ρ` with `ρ > d`, so the shortfall against what the class carries is

    (2q₀ + 1 + 2ρ) − q₀  =  q₀ + 1 + 2ρ  >  q₀ + 2d + 1 ,

and since an envelope at order `p` costs an `L²` datum at order `p + d + 1`, the class's `hL2`
would have to move from `q₀ + d + 1` to more than `2q₀ + 3d + 2`.  **That is a class-parameter
enlargement, not a new estimate**, and it is the exact number
`_formalization/r9_unregclass_symmetric_s3.blueprint.md`'s Stage 2 item 4 asks to be reported.
It is deliberately *not* performed here: this module states the licence at the envelope order it
actually needs, so that the enlargement is a single visible hypothesis rather than an edit to a
landed structure.

## Interval and regime

Every real `t`, with no sign condition and no horizon; every `d`; every Sobolev order `q ≥ 0`;
every `ρ` above the threshold `d`.  The constant `S` and the row masses are bound outside every
quantifier over `k`, `ℓ`, `η`, `j`, as `AGENTS.md` requires.

## Source

No source label: these are the analytic licences `eq:P15a-exact-cancel` presupposes, stated as
consequences rather than hypotheses.  Register entries `MATH-P15a-uniqueness-assembly`
(residual (a)), `MATH-P18-shearsummable-reg`, `MATH-coeffmeasure-fibrewise`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

section Bare

variable {q t rho S : ℝ} {E : LatticeVec d → Fin d → ℂ} {g : MixedCoeffField d d}

/-! ## The envelope, in the two shapes the slots read -/

/-- The decaying envelope contains the *flat* one at order `q`, which is what the two summability
slots `h1` and `h2` of `Limit.CancelLicense` consume. -/
theorem envBound_flat_of_decaying (hq : 0 ≤ q) (hrho : 0 ≤ rho)
    (henv : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket k η ^ (2 * q + 1 + 2 * rho) * ‖g k η‖ ≤ S)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η ^ q * ‖g k η‖ ≤ S := by
  have h := envelope_descent (g := g) (sigma := q) (tau := 0) henv (by linarith) k η
  simpa using h

/-! ## The two integrands, in the `Λ(ℓ)·(c·⟨k,η⟩^{−2ρ})` shape -/

/-- `Limit.norm_shearPairingIntegrand_le_bare`, reassociated into the shape
`Limit/BareCancel/Dominated.lean` consumes. -/
theorem shearPairingIntegrand_latticeDominated (hq : 0 ≤ q) (hrho : 0 ≤ rho)
    (henv : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket k η ^ (2 * q + 1 + 2 * rho) * ‖g k η‖ ≤ S)
    (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖shearPairingIntegrand t E (sobolevMulCoeff q g) k l η‖
      ≤ shearRowMass E l
          * (cancelMajorantConst t S * mixedBracket k η ^ (-(2 * rho))) :=
  (norm_shearPairingIntegrand_le_bare (t := t) hq hrho henv k l η).trans_eq (mul_assoc _ _ _)

/-- `Limit.norm_commTerm_le_bare`, reassociated the same way. -/
theorem commPairingTerm_latticeDominated (hq : 0 ≤ q) (hrho : 0 ≤ rho)
    (henv : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket k η ^ (2 * q + 1 + 2 * rho) * ‖g k η‖ ≤ S)
    (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖(starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η)
        * ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
            * ((mixedBracket k η ^ q
                - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
            * g (k - l) (η - t • latticeToEuclidean l)‖
      ≤ shearRowMass E l
          * (cancelMajorantConst t S * mixedBracket k η ^ (-(2 * rho))) :=
  (norm_commTerm_le_bare (t := t) hq hrho henv k l η).trans_eq (mul_assoc _ _ _)

/-! ## One row of the pairing -/

/-- **The `(k, ℓ)`-term of the pairing, majorized in a product-separated form**: the `k`-profile is
the fibre mass `∫⟨k,η⟩^{−2ρ}dη`, summable by `Limit.summable_integral_mixedBracket_rpow_neg`, and
the `ℓ`-profile is the row mass.  That separation is exactly what `habs`'s product lattice needs.

No measurability is consumed: the bound is `MeasureTheory.norm_integral_le_of_norm_le` against an
integrable majorant, which holds even where the Bochner integral takes its junk value. -/
theorem norm_shearPairing_le_bare (hq : 0 ≤ q) (hrho : (d : ℝ) < rho)
    (henv : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket k η ^ (2 * q + 1 + 2 * rho) * ‖g k η‖ ≤ S)
    (k l : LatticeVec d) :
    ‖shearPairing t E (sobolevMulCoeff q g) k l‖
      ≤ (∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * rho)))
          * (shearRowMass E l * cancelMajorantConst t S) := by
  have hrho0 : (0 : ℝ) ≤ rho := le_trans (Nat.cast_nonneg d) hrho.le
  rw [shearPairing_apply]
  calc ‖∫ η : EuclideanSpace ℝ (Fin d),
        shearPairingIntegrand t E (sobolevMulCoeff q g) k l η‖
      ≤ ∫ η : EuclideanSpace ℝ (Fin d), shearRowMass E l * cancelMajorantConst t S
          * mixedBracket k η ^ (-(2 * rho)) := by
        refine norm_integral_le_of_norm_le
          ((integrable_mixedBracket_rpow_neg hrho k).const_mul
            (shearRowMass E l * cancelMajorantConst t S))
          (Filter.Eventually.of_forall fun η => ?_)
        exact norm_shearPairingIntegrand_le_bare (t := t) hq hrho0 henv k l η
    _ = (∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * rho)))
          * (shearRowMass E l * cancelMajorantConst t S) := by
        rw [integral_const_mul]; ring

/-! ## The nine licences -/

/-- **`MATH-P15a-uniqueness-assembly` residual (a), the `CancelLicense` half — derived at the
unregularized field.**

All nine analytic slots of `eq:P15a-exact-cancel` hold at the bare field `E`, at the Sobolev order
`q ≥ 0` and the datum `g`, from finite `ℓ¹` lattice mass of `E`, fibrewise measurability of `g`,
and a pointwise envelope of `g` at order `2q + 1 + 2ρ` with `d < ρ`.

The seven that were open decompose exactly as the module docstring says: `hmeas` and `hcommmeas`
are measurability (`Limit/BareCancel/Measurability.lean`), and `hint`, `habs`, `hIA`, `hIC`, `hSC`
are each one integration or one summation of the single pointwise majorant of
`Limit/BareCancel/Majorant.lean` (`Limit/BareCancel/Dominated.lean`).  `h1` and `h2` were already
available from the flat envelope alone.

**Nothing about the argument is specific to which field or which datum it is applied to**, which is
what makes it usable on both members of a compared pair and on their difference; see the module
docstring for the exact class-order enlargement that supplies `henv` from `Limit.UnregClass`.

Faithfulness: exact (`Limit.CancelLicense`, derived; the divergences of the cancellation itself are
recorded on `Limit.re_inner_sobolev_shear_eq_re_inner_comm`). -/
theorem cancelLicense_of_envBound (hq : 0 ≤ q) (hrho : (d : ℝ) < rho)
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hgmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (g k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (henv : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket k η ^ (2 * q + 1 + 2 * rho) * ‖g k η‖ ≤ S) :
    CancelLicense q t E g := by
  classical
  have hrho0 : (0 : ℝ) ≤ rho := le_trans (Nat.cast_nonneg d) hrho.le
  have hflat := envBound_flat_of_decaying (g := g) hq hrho0 henv
  have hΛ : Summable (shearRowMass E) := summable_shearRowMass hE
  have hΛ0 : ∀ l : LatticeVec d, 0 ≤ shearRowMass E l := shearRowMass_nonneg E
  have hc : (0 : ℝ) ≤ cancelMajorantConst t S := cancelMajorantConst_nonneg t S
  have hu : ∀ m : LatticeVec d,
      AEStronglyMeasurable (sobolevMulCoeff q g m)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun m => aestronglyMeasurable_sobolevMulCoeff_fibre q (hgmeas m)
  -- the top-order integrand, as a dominated lattice family at each frozen mode
  have hPm : ∀ k l : LatticeVec d,
      AEStronglyMeasurable (shearPairingIntegrand t E (sobolevMulCoeff q g) k l)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun k l => aestronglyMeasurable_shearPairingIntegrand_fibre t E (sobolevMulCoeff q g) hu k l
  have hPd : ∀ (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖shearPairingIntegrand t E (sobolevMulCoeff q g) k l η‖
        ≤ shearRowMass E l
            * (cancelMajorantConst t S * mixedBracket k η ^ (-(2 * rho))) :=
    fun k l η => shearPairingIntegrand_latticeDominated (t := t) hq hrho0 henv k l η
  -- the commutator integrand, likewise
  have hCm : ∀ k l : LatticeVec d,
      AEStronglyMeasurable
        (fun η : EuclideanSpace ℝ (Fin d) =>
          (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η)
            * ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
                * ((mixedBracket k η ^ q
                    - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
                * g (k - l) (η - t • latticeToEuclidean l))
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro k l
    exact (Complex.continuous_conj.comp_aestronglyMeasurable (hu k)).mul
      (aestronglyMeasurable_commTerm_fibre q t E hgmeas k l)
  have hCd : ∀ (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖(starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η)
          * ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
              * ((mixedBracket k η ^ q
                  - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
              * g (k - l) (η - t • latticeToEuclidean l)‖
        ≤ shearRowMass E l
            * (cancelMajorantConst t S * mixedBracket k η ^ (-(2 * rho))) :=
    fun k l η => commPairingTerm_latticeDominated (t := t) hq hrho0 henv k l η
  -- the commutator pairing, rewritten as a lattice sum
  have hCrw : ∀ k : LatticeVec d,
      (fun η : EuclideanSpace ℝ (Fin d) =>
          (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η)
            * commCoeff q t E g k η)
        = fun η : EuclideanSpace ℝ (Fin d) => ∑' l : LatticeVec d,
            (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η)
              * ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
                  * ((mixedBracket k η ^ q
                      - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
                  * g (k - l) (η - t • latticeToEuclidean l) := by
    intro k
    funext η
    rw [commCoeff_apply, ← tsum_mul_left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `h1`
    intro k η
    exact summable_weightedShear_of_envBound (t := t) hE hflat k η
  · -- `h2`
    intro k η
    exact summable_commShear_of_envBound (t := t) hq hE hflat k η
  · -- `hmeas`
    intro k l
    exact hPm k l
  · -- `hint`
    intro k
    exact tsum_lintegral_enorm_ne_top_of_latticeDominated (Λ := shearRowMass E)
      (c := cancelMajorantConst t S) (k := k)
      (F := fun l => shearPairingIntegrand t E (sobolevMulCoeff q g) k l)
      hrho hΛ hΛ0 hc (hPm k) (hPd k)
  · -- `habs`
    have hmaj : Summable fun p : LatticeVec d × LatticeVec d =>
        (∫ η : EuclideanSpace ℝ (Fin d), mixedBracket p.1 η ^ (-(2 * rho)))
          * (shearRowMass E p.2 * cancelMajorantConst t S) :=
      Summable.mul_of_nonneg (summable_integral_mixedBracket_rpow_neg hrho)
        (hΛ.mul_right (cancelMajorantConst t S))
        (fun k => integral_mixedBracket_rpow_neg_nonneg rho k)
        (fun l => mul_nonneg (hΛ0 l) hc)
    exact Summable.of_nonneg_of_le (fun p => norm_nonneg _)
      (fun p => norm_shearPairing_le_bare (t := t) hq hrho henv p.1 p.2) hmaj
  · -- `hIA`
    intro k
    exact integrable_tsum_of_latticeDominated (Λ := shearRowMass E)
      (c := cancelMajorantConst t S) (k := k)
      (F := fun l => shearPairingIntegrand t E (sobolevMulCoeff q g) k l)
      hrho hΛ (hPm k) (hPd k)
  · -- `hIC`
    intro k
    rw [hCrw k]
    exact integrable_tsum_of_latticeDominated (Λ := shearRowMass E)
      (c := cancelMajorantConst t S) (k := k) hrho hΛ (hCm k) (hCd k)
  · -- `hSC`
    have hbound : ∀ k : LatticeVec d,
        ‖∫ η : EuclideanSpace ℝ (Fin d),
            (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η)
              * commCoeff q t E g k η‖
          ≤ (∑' l : LatticeVec d, shearRowMass E l) * cancelMajorantConst t S
              * ∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * rho)) := by
      intro k
      rw [hCrw k]
      calc ‖∫ η : EuclideanSpace ℝ (Fin d), ∑' l : LatticeVec d,
              (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η)
                * ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
                    * ((mixedBracket k η ^ q
                        - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
                    * g (k - l) (η - t • latticeToEuclidean l)‖
          ≤ ∫ η : EuclideanSpace ℝ (Fin d),
              (∑' l : LatticeVec d, shearRowMass E l) * cancelMajorantConst t S
                * mixedBracket k η ^ (-(2 * rho)) := by
            refine norm_integral_le_of_norm_le
              ((integrable_mixedBracket_rpow_neg hrho k).const_mul
                ((∑' l : LatticeVec d, shearRowMass E l) * cancelMajorantConst t S))
              (Filter.Eventually.of_forall fun η => ?_)
            exact norm_tsum_le_latticeDominated (Λ := shearRowMass E)
              (c := cancelMajorantConst t S) (k := k) hΛ (hCd k) η
        _ = (∑' l : LatticeVec d, shearRowMass E l) * cancelMajorantConst t S
              * ∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * rho)) := by
            rw [integral_const_mul]
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) hbound ?_
    exact (summable_integral_mixedBracket_rpow_neg hrho).mul_left _
  · -- `hcommmeas`
    exact aestronglyMeasurable_commCoeff_coeffMeasure q t E hgmeas
      fun k η => summable_commShear_of_envBound (t := t) hq hE hflat k η

end Bare

end

end Limit

end LandauDamping
