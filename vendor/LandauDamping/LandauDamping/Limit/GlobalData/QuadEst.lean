import LandauDamping.Limit.GlobalData.QuadForcing

/-!
# P22 moment-cancellation Layer E, part 6 — `Limit.QuadEstLicence` discharged

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §7; the *estimate* half of
GATE P22-D, whose *identity* half is `Limit/GlobalData/QuadForcing.lean`.)

`Limit.QuadEstLicence` is the fourteen-field bundle under which `eq:P08-V`, `eq:P08-Sin`,
`eq:P08-Sout` and hence `thm:P08-main` at the true nonlinearity
(`Limit.sum_abs_re_pairing_regQuadMoment_le`) are proved. Its fields are of exactly three kinds,
and all three are discharged here from the same inputs `Limit.regQuadLicence_of_gevBound` uses.

## The three kinds

* **Two finiteness clauses** `hfin`, `hfinD` — the weighted coefficient square at the energy and
  the dissipation Sobolev order, of the **raw** family. Both are
  `Limit.weightedCoeffSq_ne_top_of_gevBound_sameExponent`, whose order is a free parameter
  precisely so that the dissipation slot costs nothing extra. These are the *only* two fields that
  read a Gevrey envelope on the raw family at all.
* **Five `habs` clauses** — absolute convergence of a mode series of fibre integrals. `habsC` is
  the landed `Limit.summable_norm_integral_comm_pairing`; the other four are
  `Limit.summable_norm_integral_gevreyMul_of_everyRadius` at the every-radius envelope of the
  corresponding shear.
* **Four `hsp` clauses** — `Limit.PairingSplit` at those same shears, i.e. the same envelopes plus
  fibrewise measurability of the multiplier, through
  `Limit.pairingSplit_gevreyMul_of_everyRadius`.

## Where the raw family's Gevrey hypothesis survives, and in what form

Every shear this module builds sits on the `S_ε`-regularized family `Limit.sepsMoment ε a`, which
carries a Gevrey envelope at **every** radius at the single exponent `P.s`
(`Limit.gevBoundEveryRadius_sepsMoment`). Nine of the eleven analytic fields therefore charge all
of their decay to that slot and read the raw family only through its sup bound
(`Limit.EnvBound 0`) — see `Limit/GlobalData/QuadPairingSameExponent.lean`.

`hfin`/`hfinD` cannot: they are statements about the raw family's own weighted square, at the
weight radius `lam P t`, and no amount of regularization elsewhere supplies them. So `hgev`
survives — but at the exponent `P.s`, and with the **radius gap** `lam P t < λ'` in place of the
exponent gap `P.s < P.sstar` that `Limit.exists_sobolevGevreyWeight_gevBound_exp_le` used to spend
(register entry `MATH-MAIN-same-exponent`; that lemma is false at equal exponents). The gap is free
for every consumer: `Limit.lam_lt_lam1` puts `lam P t` strictly below `P.lam1`, and the carrier of
`Limit/Existence/Gevrey/` carries an envelope at **every** radius below `P.lam1`.

## The one place a bound is *not* uniform

The two **transport** rows carry `π_γ·𝒟ₜ`, whose norm is `≤ C(α,γ)Σ^{(|γ|)}(1+|t|)⟨k,η⟩` — it
grows. `eq:P08-symbol-pays` removes that growth only for `γ ≠ 0`, and `Limit.QuadEstLicence`
quantifies over all of `Finset.Iic α`, so the discharge cannot use it. What is used instead is
`Limit.gevBound_shearMulCoeff_bracket_of_support`, which pays for the growth with half the Gevrey
radius — free here, and unavailable in `eq:P08-main` itself, where the constant must be `ε`-free.

## Interval and regime

As `Limit.regQuadLicence_of_gevBound`'s — every `d`, `P`, `ε > 0`, real `t` with no sign condition,
`ass:P00-potential` at `0 < C_W`, `γ_W ≥ 1`, a polynomial order-`0` envelope on the whole family,
fibrewise measurability, and `ass:P08-R` — **plus** one hypothesis that theorem no longer needs: a
`P.s`-Gevrey envelope on the truncated range at some radius above `lam P t`.

⚠ **`hconj` does not appear**: `Limit.QuadEstLicence` carries no cancellation clause, so
`MATH-P08-Wreal` is *not* needed for the estimate half.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex` — the standing analytic assumptions
`ass:P08-S`/`ass:P08-R` of `lem:P08-V` and `lem:P08-S`. No displayed equation corresponds to a
declaration here.

## Main declarations

* `norm_symbMul_dtSymbol_le_bracket` -- the transport multiplier's bracket bound, at **every** `γ`.
* `quadEstLicence_of_gevBound` -- all fourteen fields of `Limit.QuadEstLicence`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The transport multiplier at every `γ` -/

/-- **The transport rows' multiplier grows at most like the mixed bracket**, at every `γ`:

    ‖c·π_γ(k,η)·𝒟ₜ(k,η)_j‖ ≤ (‖c‖·Σ^{(|γ|)}·(1+|t|))·⟨k,η⟩ .

The `γ ≠ 0` sharpening `Limit.norm_symbMul_dtSymbol_le` (`eq:P08-symbol-pays`) replaces the
`⟨k,η⟩` by `⟨t⟩` and is what `eq:P08-main` needs; **this** crude form is what the *licence*
discharge needs, because `Limit.QuadEstLicence` quantifies over all of `Finset.Iic α`, `γ = 0`
included.

Regime: every `d`, `ε > 0`, `γ`, real `t`, every frequency and component.
Faithfulness: exact (helper; no source label). -/
theorem norm_symbMul_dtSymbol_le_bracket (c : ℂ) {ε : ℝ} (hε : 0 < ε) (γ : Fin d → ℕ) (t : ℝ)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ‖c * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ) * Nonlinear.dtSymbol t k η j‖
      ≤ (‖c‖ * (GaussianSymbol.SigmaConst d (∑ i, γ i) * (1 + |t|))) * mixedBracket k η := by
  have hsym := GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one (d := d) γ hε k η
  have hdt : ‖Nonlinear.dtSymbol t k η j‖ ≤ (1 + |t|) * mixedBracket k η :=
    norm_dtSymbol_le t k η j
  have hS0 : (0 : ℝ) ≤ GaussianSymbol.SigmaConst d (∑ i, γ i) :=
    GaussianSymbol.SigmaConst_nonneg d _
  have hpi : |Nonlinear.sepsDerivSymbol ε γ k η| ≤ GaussianSymbol.SigmaConst d (∑ i, γ i) := by
    rw [Nonlinear.sepsDerivSymbol_apply]
    exact hsym
  have hdt0 : (0 : ℝ) ≤ ‖Nonlinear.dtSymbol t k η j‖ := norm_nonneg _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖c‖ * |Nonlinear.sepsDerivSymbol ε γ k η| * ‖Nonlinear.dtSymbol t k η j‖
      = ‖c‖ * (|Nonlinear.sepsDerivSymbol ε γ k η| * ‖Nonlinear.dtSymbol t k η j‖) := by ring
    _ ≤ ‖c‖ * (GaussianSymbol.SigmaConst d (∑ i, γ i) * ((1 + |t|) * mixedBracket k η)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hpi hdt hdt0 hS0) (norm_nonneg c)
    _ = ‖c‖ * (GaussianSymbol.SigmaConst d (∑ i, γ i) * (1 + |t|)) * mixedBracket k η := by
        ring

/-! ## The fourteen fields -/

/-- **`Limit.QuadEstLicence` at a Gevrey-bounded moment family** — the analytic licences of
`eq:P08-V`, `eq:P08-Sin` and `eq:P08-Sout`, inhabited at a nonzero field.

Together with `Limit.regQuadLicence_of_gevBound` this makes
`Limit.sum_abs_re_pairing_regQuadMoment_le` (`eq:P08-main` at the true nonlinearity) and
`Limit.forcingPreQ_of_solution` (`GlobalData09.forcingPre`) unconditional in their analytic
hypotheses.

Interval and regime: as `Limit.regQuadLicence_of_gevBound`, minus `hconj`, plus `hgev` — the raw
family's `P.s`-Gevrey envelope at a radius strictly above `lam P t`, which only `hfin`/`hfinD`
read.

Faithfulness: exact — the fourteen fields are `Limit.abs_re_pairing_V_le`,
`Limit.abs_re_pairing_Sin_le` and `Limit.abs_re_pairing_Sout_le`'s own hypotheses, discharged
rather than assumed. -/
theorem quadEstLicence_of_gevBound (P : LDParameters d) {ε C_W gamma : ℝ} (hε : 0 < ε)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    {Sb : (Fin d → ℕ) → ℝ} (henv : ∀ β : Fin d → ℕ, EnvBound 0 (Sb β) (a β))
    (hgev : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∃ lam' G : ℝ, lam P t < lam' ∧ GevBound lam' P.s G (a α))
    (hmeas : ∀ (β : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (a β k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hρ : Summable fun l : {l : LatticeVec d // l ≠ 0} =>
      densityWeighted P (Jeps ε (a 0)) t l.1 ^ 2) :
    QuadEstLicence P ε W t a := by
  classical
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hs1 : P.s ≤ 1 := s_le_one P
  have hgam0 : (0 : ℝ) ≤ gamma := le_trans zero_le_one hgam
  have hEsupp : ∀ l ∉ regModes (d := d) hε, ∀ j : Fin d, fieldCoeff ε W (a 0) t l j = 0 :=
    fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W (a 0) t hl j
  have hErow : ∀ (l : LatticeVec d) (j : Fin d),
      ‖fieldCoeff ε W (a 0) t l j‖ ≤ C_W * Sb 0 := fun l j =>
    norm_fieldCoeff_le_of_envBound hε le_rfl hCW hgam W hW (henv 0) t l j
  have hM0 : (0 : ℝ) ≤ C_W * Sb 0 := mul_nonneg hCW.le (henv 0).nonneg
  have hraw : ∀ (β : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖a β k η‖ ≤ Sb β := fun β k η => (henv β).norm_le le_rfl k η
  set w : (Fin d → ℕ) → MixedCoeffField d d := sepsMoment ε a with hwdef
  -- the smoothed family at **every** radius, at the single exponent `P.s`
  have hwEvery : ∀ β : Fin d → ℕ, GevBoundEveryRadius P.s (w β) := fun β =>
    gevBoundEveryRadius_sepsMoment P hε henv β
  have hwSup : ∀ β : Fin d → ℕ, ∃ S : ℝ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖w β k η‖ ≤ S := by
    intro β
    obtain ⟨G, hG⟩ := hwEvery β 0 le_rfl
    exact ⟨G, fun k η => hG.norm_le le_rfl k η⟩
  have hwm : ∀ (β : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (w β k) (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun β k =>
    aestronglyMeasurable_sepsMoment_fibre ε a β k fun α' => hmeas α' k
  -- the three shear shapes, each at **every** radius and at the single exponent `P.s`
  have hshV : ∀ (n : ℕ) (j : Fin d) (β : Fin d → ℕ), GevBoundEveryRadius P.s
      (shearMulCoeff t (fieldCoeff ε W (a 0) t)
        (fun _ _ j' => if j' = j then (n : ℂ) else 0) (w β)) := by
    intro n j β lam hlam
    obtain ⟨G, hG⟩ := hwEvery β lam hlam
    refine ⟨_, gevBound_shearMulCoeff_of_support (K := (n : ℝ)) hε hs0.le hs1 hlam
      hM0 (Nat.cast_nonneg n) (le_refl |t|) (fieldCoeff ε W (a 0) t) hEsupp hErow
      _ ?_ hG⟩
    intro k η j'
    by_cases hj : j' = j
    · rw [if_pos hj, Complex.norm_natCast]
    · rw [if_neg hj, norm_zero]
      exact Nat.cast_nonneg n
  have hshT : ∀ (c : ℂ) (γ β : Fin d → ℕ), GevBoundEveryRadius P.s
      (shearMulCoeff t (fieldCoeff ε W (a 0) t)
        (fun k η j => c * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)
          * Nonlinear.dtSymbol t k η j) (w β)) := by
    intro c γ β
    refine gevBoundEveryRadius_of_pos hs0.le fun lam hlam => ?_
    obtain ⟨G, hG⟩ := hwEvery β (2 * lam) (by linarith)
    have hK0 : (0 : ℝ) ≤ ‖c‖ * (GaussianSymbol.SigmaConst d (∑ i, γ i) * (1 + |t|)) := by
      have h1 : (0 : ℝ) ≤ GaussianSymbol.SigmaConst d (∑ i, γ i) :=
        GaussianSymbol.SigmaConst_nonneg d _
      have h2 : (0 : ℝ) ≤ 1 + |t| := by positivity
      exact mul_nonneg (norm_nonneg c) (mul_nonneg h1 h2)
    refine ⟨_, gevBound_shearMulCoeff_bracket_of_support
      (K := ‖c‖ * (GaussianSymbol.SigmaConst d (∑ i, γ i) * (1 + |t|)))
      hε hs0 hs1 hlam hM0 hK0 (le_refl |t|) (fieldCoeff ε W (a 0) t) hEsupp hErow
      _ ?_ hG⟩
    intro k η j
    exact norm_symbMul_dtSymbol_le_bracket c hε γ t k η j
  have hshD : ∀ (c : ℂ) (γ : Fin d → ℕ) (n : ℕ) (j : Fin d) (β : Fin d → ℕ),
      GevBoundEveryRadius P.s
      (shearMulCoeff t (fieldCoeff ε W (a 0) t)
        (fun k η j' => c * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)
          * (if j' = j then (n : ℂ) else 0)) (w β)) := by
    intro c γ n j β lam hlam
    obtain ⟨G, hG⟩ := hwEvery β lam hlam
    have hK0 : (0 : ℝ) ≤ ‖c‖ * (GaussianSymbol.SigmaConst d (∑ i, γ i) * (n : ℝ)) :=
      mul_nonneg (norm_nonneg c)
        (mul_nonneg (GaussianSymbol.SigmaConst_nonneg d _) (Nat.cast_nonneg n))
    refine ⟨_, gevBound_shearMulCoeff_of_support
      (K := ‖c‖ * (GaussianSymbol.SigmaConst d (∑ i, γ i) * (n : ℝ)))
      hε hs0.le hs1 hlam hM0 hK0
      (le_refl |t|) (fieldCoeff ε W (a 0) t) hEsupp hErow _ ?_ hG⟩
    intro k η j'
    exact norm_symbMul_drop_le c hε γ (fun _ => n) j k η j'
  -- the three multiplier families are fibrewise measurable
  have hmuT : ∀ (c : ℂ) (γ : Fin d → ℕ) (k : LatticeVec d) (j : Fin d),
      AEStronglyMeasurable
        (fun η : EuclideanSpace ℝ (Fin d) => c
          * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ) * Nonlinear.dtSymbol t k η j)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro c γ k j
    refine (aestronglyMeasurable_const.mul ?_).mul
      ((measurable_dtSymbol_fibre t k j).aestronglyMeasurable)
    exact (Complex.continuous_ofReal.comp
      (continuous_sepsDerivSymbol_fibre ε γ k)).aestronglyMeasurable
  have hmuD : ∀ (c : ℂ) (γ : Fin d → ℕ) (n : ℕ) (j : Fin d) (k : LatticeVec d) (j' : Fin d),
      AEStronglyMeasurable
        (fun η : EuclideanSpace ℝ (Fin d) => c
          * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)
          * (if j' = j then (n : ℂ) else 0))
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro c γ n j k j'
    refine (aestronglyMeasurable_const.mul ?_).mul aestronglyMeasurable_const
    exact (Complex.continuous_ofReal.comp
      (continuous_sepsDerivSymbol_fibre ε γ k)).aestronglyMeasurable
  refine
    { hmeas := hmeas
      hfin := ?_
      hrho := hρ
      hfinD := ?_
      habsC := ?_
      habsV := ?_
      habsIt := ?_
      habsId := ?_
      habsOt := ?_
      habsOd := ?_
      hspIt := ?_
      hspId := ?_
      hspOt := ?_
      hspOd := ?_ }
  · -- `hfin`
    intro β hβ
    obtain ⟨lam', G, hgap, hg⟩ := hgev β hβ
    exact weightedCoeffSq_ne_top_of_gevBound_sameExponent P (r := P.sigma + 1) hgap hg
  · -- `hfinD`
    intro β hβ
    obtain ⟨lam', G, hgap, hg⟩ := hgev β hβ
    exact weightedCoeffSq_ne_top_of_gevBound_sameExponent P (r := P.sigma + P.s / 2 + 1) hgap hg
  · -- `habsC`
    intro α _
    exact summable_norm_integral_comm_pairing P hCW.le hgam0 W hW t (Jeps ε (a 0)) (w α) hρ
      zero_lt_one (gevBoundEveryRadius_sepsMoment P hε henv α)
  · -- `habsV`
    intro α _ j
    obtain ⟨S, hS⟩ := hwSup α
    exact summable_norm_integral_gevreyMul_of_everyRadius P t (P.sigma + 1) hS
      (hshV (α j) j (α - Pi.single j 1))
  · -- `habsIt`
    intro α _ γ _
    exact summable_norm_integral_gevreyMul_of_everyRadius P t (P.sigma + 1) (hraw (α - γ))
      (hshT ((starRingEnd ℂ) (((Nonlinear.multiChoose α γ : ℕ) : ℂ)
        * (-Complex.I) ^ (∑ i, γ i))) γ α)
  · -- `habsId`
    intro α _ γ _ j
    exact summable_norm_integral_gevreyMul_of_everyRadius P t (P.sigma + 1) (hraw (α - γ))
      (hshD ((starRingEnd ℂ) (((Nonlinear.multiChoose α γ : ℕ) : ℂ)
        * (-Complex.I) ^ (∑ i, γ i))) γ (α j) j (α - Pi.single j 1))
  · -- `habsOt`
    intro α _ γ _
    exact summable_norm_integral_gevreyMul_of_everyRadius P t (P.sigma + 1) (hraw α)
      (hshT (((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ i, γ i)) γ (α - γ))
  · -- `habsOd`
    intro α _ γ _ j
    exact summable_norm_integral_gevreyMul_of_everyRadius P t (P.sigma + 1) (hraw α)
      (hshD (((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ i, γ i)) γ
        ((α - γ) j) j (α - γ - Pi.single j 1))
  · -- `hspIt`
    intro α _ γ _
    refine pairingSplit_gevreyMul_of_everyRadius P t (P.sigma + 1) (hraw (α - γ))
      (hshT ((starRingEnd ℂ) (((Nonlinear.multiChoose α γ : ℕ) : ℂ)
        * (-Complex.I) ^ (∑ i, γ i))) γ α)
      (hmeas (α - γ)) fun k => ?_
    exact aestronglyMeasurable_shearMulCoeff_of_support t (regModes (d := d) hε)
      (fieldCoeff ε W (a 0) t) hEsupp _
      (fun k' j => hmuT _ γ k' j) (w α) (hwm α) k
  · -- `hspId`
    intro α _ γ _ j
    refine pairingSplit_gevreyMul_of_everyRadius P t (P.sigma + 1) (hraw (α - γ))
      (hshD ((starRingEnd ℂ) (((Nonlinear.multiChoose α γ : ℕ) : ℂ)
        * (-Complex.I) ^ (∑ i, γ i))) γ (α j) j (α - Pi.single j 1))
      (hmeas (α - γ)) fun k => ?_
    exact aestronglyMeasurable_shearMulCoeff_of_support t (regModes (d := d) hε)
      (fieldCoeff ε W (a 0) t) hEsupp _
      (fun k' j' => hmuD _ γ (α j) j k' j') (w (α - Pi.single j 1))
      (hwm (α - Pi.single j 1)) k
  · -- `hspOt`
    intro α _ γ _
    refine pairingSplit_gevreyMul_of_everyRadius P t (P.sigma + 1) (hraw α)
      (hshT (((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ i, γ i)) γ (α - γ))
      (hmeas α) fun k => ?_
    exact aestronglyMeasurable_shearMulCoeff_of_support t (regModes (d := d) hε)
      (fieldCoeff ε W (a 0) t) hEsupp _
      (fun k' j => hmuT _ γ k' j) (w (α - γ)) (hwm (α - γ)) k
  · -- `hspOd`
    intro α _ γ _ j
    refine pairingSplit_gevreyMul_of_everyRadius P t (P.sigma + 1) (hraw α)
      (hshD (((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ i, γ i)) γ
        ((α - γ) j) j (α - γ - Pi.single j 1))
      (hmeas α) fun k => ?_
    exact aestronglyMeasurable_shearMulCoeff_of_support t (regModes (d := d) hε)
      (fieldCoeff ε W (a 0) t) hEsupp _
      (fun k' j' => hmuD _ γ ((α - γ) j) j k' j') (w (α - γ - Pi.single j 1))
      (hwm (α - γ - Pi.single j 1)) k

end

end Limit

end LandauDamping
