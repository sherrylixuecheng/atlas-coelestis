import LandauDamping.Limit.EpsilonLimit.HkmClass.FlatEnvelope
import LandauDamping.Limit.CauchyRepair.UniquenessPointwise
import LandauDamping.Limit.Existence.Barrier.EnergyDeriv

/-!
# R9 — `GATE-H1`'s dominating function at the **unregularized** pair

`MATH-P15a-uniqueness-assembly` residual (b): `Limit.unreg_cauchy_stability`'s `henergy` slot is
*proved* by `Limit.sq_sobolevNormQ_hasDerivAt` at the cost of one integrable dominating function for
the frequency-wise energy derivative, and until now nothing constructed that function at the
unregularized profile equation.  This module constructs it, from two `Limit.UnregClass`
memberships and the pair-level licence bundle, with no Gevrey, no regularization and no `ε`-limit
fact.

## The whole arithmetic, in one line

    | energyDeriv q₀ h F s k η |  ≤  2·S·C·⟨k,η⟩^{2q₀ − σ_𝒰 − 0} ,     σ_𝒰 = 2q₀ + 2d + 3 ,

so the majorant decays like `⟨k,η⟩^{−(2d+3)}` and is integrable against `coeffMeasure d d` because
`2d + 3 > 2d`, i.e. `d < d + 3/2` — with room to spare.  **All of the decay comes from the
difference**, at the class's enlarged internal order (`Limit.uniqSigma`,
`DEBT-R9-class-order-enlargement`); the right-hand side contributes a *flat* bound only, which is
why `Limit/EpsilonLimit/HkmClass/FlatEnvelope.lean` needs neither a Peetre split nor a weighted
`ℓ¹` mode sum.  That corrects the register entry's own prediction, and the correction is this
packet's second measurement.

## The one binder that is **not** removed, and why

`henergy` is produced on the **open** horizon `Set.Ioo 0 T`, not on `Set.Icc 0 T`.  The reason is
structural and is `MATH-P15E-pointwise-equation-endpoints`: Mathlib's dominated differentiation
needs the pointwise derivative on a two-sided ball around the point, and
`Limit.UnregProfileSolution.heqn` asserts `eq:unreg-profile` only for `0 ≤ t`.  At any `t > 0` the
ball `Ioo (t − r) (t + r)` with `r = min t (T − t)` lies inside `(0, T)` and nothing is lost; at
`t = 0` a two-sided derivative genuinely reads the solution at negative times, where the concept
supplies nothing.  So the left endpoint is a property of the carrier, not a gap in this argument.

## Interval and regime

`t ∈ (0, T)` for the energy identity, `s ∈ [0, T]` for the majorant, every reduced multi-index
inside the trace budget `|α| + q ≤ ⌊P.m⌋` with `d < 2q`, every lattice mode and every velocity
frequency.  Every constant is bound outside every quantifier over `s`, `α`, `k`, `η`.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`, `GATE-H1`'s energy identity.  Register entries
`MATH-P15a-uniqueness-assembly` (residual (b)), `MATH-P15E-pointwise-equation-endpoints`,
`DEBT-R9-class-order-enlargement`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The energy derivative against two envelopes of arbitrary orders -/

/-- **The frequency-wise energy derivative is majorized by the product of the two envelopes**, at
whatever orders they happen to hold:

    | 2·⟨k,η⟩^{2q}·Re( conj(ĥ(s,k,η))·F̂(k,η) ) |  ≤  2·S·C·⟨k,η⟩^{2q − p₁ − p₂} .

`Limit.abs_energyDeriv_zero_le` is the `q = 0`, `p₁ = p₂ = q₀` case; the general form is what the
unregularized pair needs, where the two slots carry *different* orders — the difference is
enveloped at `σ_𝒰` and the right-hand side only flatly, at `0`.

Faithfulness: exact (helper; no source label). -/
theorem abs_energyDeriv_le {q p1 p2 S C : ℝ} (h : ℝ → MixedCoeffField d d)
    (F : MixedCoeffField d d) (s : ℝ) (hS : 0 ≤ S)
    (hA : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      mixedBracket k eta ^ p1 * ‖h s k eta‖ ≤ S)
    (hB : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      mixedBracket k eta ^ p2 * ‖F k eta‖ ≤ C)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    |energyDeriv q h F s k eta| ≤ 2 * S * C * mixedBracket k eta ^ (2 * q - p1 - p2) := by
  have hb : (0 : ℝ) < mixedBracket k eta := mixedBracket_pos k eta
  have hq2 : (0 : ℝ) ≤ mixedBracket k eta ^ (2 * q) := Real.rpow_nonneg hb.le _
  have hsq : (mixedBracket k eta ^ q) ^ 2 = mixedBracket k eta ^ (2 * q) := by
    rw [pow_two, ← Real.rpow_add hb]
    congr 1
    ring
  have hval : energyDeriv q h F s k eta
      = 2 * mixedBracket k eta ^ (2 * q)
          * ((starRingEnd ℂ) (h s k eta) * F k eta).re := by
    rw [energyDeriv_apply, sobolevWeight_apply, hsq]
  have hre : |((starRingEnd ℂ) (h s k eta) * F k eta).re| ≤ ‖h s k eta‖ * ‖F k eta‖ := by
    calc |((starRingEnd ℂ) (h s k eta) * F k eta).re|
        ≤ ‖(starRingEnd ℂ) (h s k eta) * F k eta‖ := Complex.abs_re_le_norm _
      _ = ‖h s k eta‖ * ‖F k eta‖ := by rw [norm_mul, Complex.norm_conj]
  have hAB : mixedBracket k eta ^ (p1 + p2) * (‖h s k eta‖ * ‖F k eta‖) ≤ S * C := by
    have hsplit : mixedBracket k eta ^ (p1 + p2)
        = mixedBracket k eta ^ p1 * mixedBracket k eta ^ p2 := Real.rpow_add hb p1 p2
    have hn2 : (0 : ℝ) ≤ mixedBracket k eta ^ p2 * ‖F k eta‖ :=
      mul_nonneg (Real.rpow_nonneg hb.le _) (norm_nonneg _)
    rw [hsplit]
    calc mixedBracket k eta ^ p1 * mixedBracket k eta ^ p2 * (‖h s k eta‖ * ‖F k eta‖)
        = (mixedBracket k eta ^ p1 * ‖h s k eta‖) * (mixedBracket k eta ^ p2 * ‖F k eta‖) := by
          ring
      _ ≤ S * C := mul_le_mul (hA k eta) (hB k eta) hn2 hS
  have hexp : mixedBracket k eta ^ (2 * q)
      = mixedBracket k eta ^ (2 * q - p1 - p2) * mixedBracket k eta ^ (p1 + p2) := by
    rw [← Real.rpow_add hb]
    congr 1
    ring
  have hpos : (0 : ℝ) ≤ 2 * mixedBracket k eta ^ (2 * q) := by linarith
  have hpos' : (0 : ℝ) ≤ 2 * mixedBracket k eta ^ (2 * q - p1 - p2) := by
    have : (0 : ℝ) ≤ mixedBracket k eta ^ (2 * q - p1 - p2) := Real.rpow_nonneg hb.le _
    linarith
  calc |energyDeriv q h F s k eta|
      = 2 * mixedBracket k eta ^ (2 * q) * |((starRingEnd ℂ) (h s k eta) * F k eta).re| := by
        rw [hval, abs_mul, abs_of_nonneg hpos]
    _ ≤ 2 * mixedBracket k eta ^ (2 * q) * (‖h s k eta‖ * ‖F k eta‖) :=
        mul_le_mul_of_nonneg_left hre hpos
    _ = 2 * mixedBracket k eta ^ (2 * q - p1 - p2)
          * (mixedBracket k eta ^ (p1 + p2) * (‖h s k eta‖ * ‖F k eta‖)) := by
        rw [hexp]; ring
    _ ≤ 2 * mixedBracket k eta ^ (2 * q - p1 - p2) * (S * C) :=
        mul_le_mul_of_nonneg_left hAB hpos'
    _ = 2 * S * C * mixedBracket k eta ^ (2 * q - p1 - p2) := by ring

/-! ## The flat bound on the difference equation's right-hand side -/

section FlatRhs

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
  {U U' : UnregProfileSolution P W}

/-- **`Limit.unregDiffRhs` is uniformly bounded on the horizon**, by class data alone.

The three shears of the difference equation's right-hand side are each the field's `ℓ¹` lattice
mass times a flat bound on the sheared datum, and each of the three data has one: the velocity
gradient of the equilibrium through `UnregClass.envBound_f0_moment` at order `q₀ + 1`, and the two
streaming brackets through the class's own envelope at the enlarged order `σ_𝒰 ≥ 1`.  **No decay in
`(k, η)` is claimed and none is needed** — the energy majorant takes all of its decay from the
difference itself.

The constant is existential and bound outside every quantifier over `t`, `α`, `k`, `η`, exactly as
`AGENTS.md` requires; it is `2·A·((1+⌊m⌋)·F + 2(1+T+⌊m⌋)·S)` with `A` the field mass, `F` the
equilibrium envelope and `S` the solution envelope.

Faithfulness: exact (helper; no source label). -/
theorem exists_flat_bound_unregDiffRhs (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U') {q : ℕ} (hq : d < 2 * q) (hT0 : 0 ≤ T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha : Fin d → ℕ,
      (∑ i, alpha i) + q ≤ Nat.floor P.m →
      ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
        ‖unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha k eta‖ ≤ B := by
  classical
  have hM0 : (0 : ℝ) ≤ M := CU.M_nonneg hT0
  have hq00 : (0 : ℝ) ≤ q0 := CU.hq0.pos.le
  have hsig1 : (1 : ℝ) ≤ uniqSigma q0 d := by
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    rw [uniqSigma]; linarith
  set mm : ℝ := (Nat.floor P.m : ℝ) with hmmdef
  have hmm0 : (0 : ℝ) ≤ mm := Nat.cast_nonneg _
  set Am : ℝ := (d : ℝ) * (fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * M) with hAmdef
  have hAm0 : (0 : ℝ) ≤ Am := by
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hf : (0 : ℝ) ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma :=
      CU.fieldSumConst_nonneg'
    rw [hAmdef]
    exact mul_nonneg hd (mul_nonneg hf hM0)
  set Fc : ℝ := Csup d q 0 0 (q0 + 1) * M with hFcdef
  have hFc0 : (0 : ℝ) ≤ Fc := mul_nonneg (Csup_pos d q hq 0 0 (q0 + 1)).le hM0
  set Sc : ℝ := Csup d q 0 0 (uniqSigma q0 d) * M with hScdef
  have hSc0 : (0 : ℝ) ≤ Sc := mul_nonneg (Csup_pos d q hq 0 0 (uniqSigma q0 d)).le hM0
  refine ⟨2 * Am * ((1 + mm) * Fc + 2 * ((1 + T + mm) * Sc)), ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ (1 + mm) * Fc := mul_nonneg (by linarith) hFc0
    have h2 : (0 : ℝ) ≤ (1 + T + mm) * Sc := mul_nonneg (by linarith) hSc0
    nlinarith
  intro t ht alpha halpha k eta
  obtain ⟨ht0, htT⟩ := ht
  have htmem : t ∈ Set.Icc (0 : ℝ) T := ⟨ht0, htT⟩
  have habst : |t| = t := abs_of_nonneg ht0
  -- the three moment budgets
  have hsubj : ∀ j : Fin d,
      (∑ i, (alpha - Pi.single j (1 : ℕ) : Fin d → ℕ) i) + q ≤ Nat.floor P.m := by
    intro j
    refine le_trans (Nat.add_le_add_right ?_ q) halpha
    exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _
  have halphaj : ∀ j : Fin d, (alpha j : ℝ) ≤ mm := by
    intro j
    have h1 : alpha j ≤ ∑ i, alpha i :=
      Finset.single_le_sum (f := fun i => alpha i) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : (∑ i, alpha i) ≤ Nat.floor P.m := by omega
    rw [hmmdef]
    exact_mod_cast le_trans h1 h2
  -- the equilibrium slot
  have hgrad : ∀ (j : Fin d) (k' : LatticeVec d) (eta' : EuclideanSpace ℝ (Fin d)),
      ‖gradVCoeff U.f0 alpha j k' eta'‖ ≤ (1 + mm) * Fc := by
    intro j k' eta'
    exact norm_gradVCoeff_le_of_envelope (mm := Nat.floor P.m) hFc0 (halphaj j)
      (fun k'' eta'' => bracket_mul_norm_le_of_envelope (by linarith)
        (fun a b => CU.envBound_f0_moment hq halpha a b) k'' eta'')
      (fun k'' eta'' => norm_le_of_envelope (by linarith)
        (fun a b => CU.envBound_f0_moment hq (hsubj j) a b) k'' eta'') k' eta'
  -- the two streaming slots
  have hmomU : ∀ (j : Fin d) (k' : LatticeVec d) (eta' : EuclideanSpace ℝ (Fin d)),
      ‖dtMoment t (U.a t) alpha j k' eta'‖ ≤ (1 + T + mm) * Sc := by
    intro j k' eta'
    have hbase := norm_dtMoment_le_of_envelope (t := t) (c := U.a t) (mm := Nat.floor P.m)
      (alpha := alpha) (j := j) hSc0 (halphaj j)
      (fun k'' eta'' => bracket_mul_norm_le_of_envelope hsig1
        (fun a b => UnregClassAtOrder.envBound_moment CU CU.atOrder_uniqSigma hq halpha htmem a b)
        k'' eta'')
      (fun k'' eta'' => norm_le_of_envelope (by linarith)
        (fun a b =>
          UnregClassAtOrder.envBound_moment CU CU.atOrder_uniqSigma hq (hsubj j) htmem a b)
        k'' eta'') k' eta'
    refine hbase.trans ?_
    rw [habst]
    exact mul_le_mul_of_nonneg_right (by linarith) hSc0
  have hmomD : ∀ (j : Fin d) (k' : LatticeVec d) (eta' : EuclideanSpace ℝ (Fin d)),
      ‖dtMoment t (U.a t - U'.a t) alpha j k' eta'‖ ≤ (1 + T + mm) * (2 * Sc) := by
    intro j k' eta'
    have hbase := norm_dtMoment_le_of_envelope (t := t) (c := U.a t - U'.a t)
      (mm := Nat.floor P.m) (alpha := alpha) (j := j) (by linarith) (halphaj j)
      (fun k'' eta'' => bracket_mul_norm_le_of_envelope hsig1
        (fun a b => envBound_diff_moment_atOrder CU CU' CU.atOrder_uniqSigma CU'.atOrder_uniqSigma
          hq halpha htmem a b) k'' eta'')
      (fun k'' eta'' => norm_le_of_envelope (by linarith)
        (fun a b => envBound_diff_moment_atOrder CU CU' CU.atOrder_uniqSigma CU'.atOrder_uniqSigma
          hq (hsubj j) htmem a b) k'' eta'') k' eta'
    refine hbase.trans ?_
    rw [habst]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  -- the three shears
  have hED : Summable (shearRowMass (bareFieldCoeff W ((U.a t - U'.a t) 0) t)) :=
    summable_shearRowMass fun j => summable_bareFieldCoeff_diff CU CU' t j
  have hEU' : Summable (shearRowMass (bareFieldCoeff W (U'.a t 0) t)) :=
    summable_shearRowMass fun j => CU'.summable_bareFieldCoeff t j
  have hmassD := tsum_shearRowMass_diff_le CU CU' htmem
  have hmassU' := CU'.tsum_shearRowMass_le htmem
  have hT1 : ‖shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t)
        (gradVCoeff U.f0 alpha) k eta‖ ≤ 2 * Am * ((1 + mm) * Fc) := by
    refine le_trans (norm_shearDot_le_of_flat (mul_nonneg (by linarith) hFc0) hED hgrad k eta) ?_
    exact mul_le_mul_of_nonneg_right hmassD (mul_nonneg (by linarith) hFc0)
  have hT2 : ‖shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t)
        (dtMoment t (U.a t) alpha) k eta‖ ≤ 2 * Am * ((1 + T + mm) * Sc) := by
    refine le_trans (norm_shearDot_le_of_flat
      (mul_nonneg (by linarith) hSc0) hED hmomU k eta) ?_
    exact mul_le_mul_of_nonneg_right hmassD (mul_nonneg (by linarith) hSc0)
  have hT3 : ‖shearDot t (bareFieldCoeff W (U'.a t 0) t)
        (dtMoment t (U.a t - U'.a t) alpha) k eta‖ ≤ Am * ((1 + T + mm) * (2 * Sc)) := by
    refine le_trans (norm_shearDot_le_of_flat
      (mul_nonneg (by linarith) (by linarith)) hEU' hmomD k eta) ?_
    exact mul_le_mul_of_nonneg_right hmassU'
      (mul_nonneg (by linarith) (by linarith))
  have hsplit : unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha k eta
      = -(shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 alpha) k eta)
        - shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (dtMoment t (U.a t) alpha) k eta
        - shearDot t (bareFieldCoeff W (U'.a t 0) t)
            (dtMoment t (U.a t - U'.a t) alpha) k eta := rfl
  rw [hsplit]
  have hn1 := norm_sub_le
    (-(shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 alpha) k eta)
      - shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (dtMoment t (U.a t) alpha) k eta)
    (shearDot t (bareFieldCoeff W (U'.a t 0) t) (dtMoment t (U.a t - U'.a t) alpha) k eta)
  have hn2 := norm_sub_le
    (-(shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 alpha) k eta))
    (shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (dtMoment t (U.a t) alpha) k eta)
  have hneg : ‖-(shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t)
      (gradVCoeff U.f0 alpha) k eta)‖
      = ‖shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t)
          (gradVCoeff U.f0 alpha) k eta‖ := norm_neg _
  rw [hneg] at hn2
  nlinarith [hT1, hT2, hT3, hn1, hn2]

end FlatRhs

/-! ## The integrable majorant, uniform over the entire closed horizon -/

/-- The frequency profile left after spending the energy weight against the enlarged class
envelope. The product frequency space has dimension `2d`, and the exponent is `-(2d+3)`. -/
def unregEnergyDomFun (d : ℕ) (S B : ℝ) (p : CoeffIndex d d) : ℝ :=
  2 * S * B * mixedBracket p.1 p.2 ^ (-(2 * (d : ℝ) + 3))

theorem unregEnergyDomFun_nonneg {S B : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B)
    (p : CoeffIndex d d) : 0 ≤ unregEnergyDomFun d S B p := by
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hS) hB)
    (Real.rpow_nonneg (mixedBracket_nonneg p.1 p.2) _)

/-- Integrability of the time-independent energy majorant, at every dimension. -/
theorem integrable_unregEnergyDomFun (S B : ℝ) :
    Integrable (unregEnergyDomFun d S B) (coeffMeasure d d) := by
  have h := (integrable_mixedBracket_rpow_neg_coeffMeasure
    (d := d) (q0 := (d : ℝ) + 3 / 2) (by linarith)).const_mul (2 * S * B)
  have he : -(2 * ((d : ℝ) + 3 / 2)) = -(2 * (d : ℝ) + 3) := by ring
  change Integrable (fun p : CoeffIndex d d =>
    2 * S * B * mixedBracket p.1 p.2 ^ (-(2 * (d : ℝ) + 3))) (coeffMeasure d d)
  simpa only [he] using h

/-- A single integrable function dominates every retained energy derivative of a pair of class
members on `[0,T]`. No equation, stationarity, Gevrey bound, or regularization is assumed.
The reduced moment budget is exactly the budget of the class's Sobolev sup trace. -/
theorem exists_integrable_bound_unreg_energyDeriv
    {P : LDParameters d} {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {U U' : UnregProfileSolution P W}
    (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U')
    {q : ℕ} (hq : d < 2 * q) (hT0 : 0 ≤ T) :
    ∃ G : CoeffIndex d d → ℝ, Integrable G (coeffMeasure d d) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha : Fin d → ℕ,
        (∑ i, alpha i) + q ≤ Nat.floor P.m → ∀ p : CoeffIndex d d,
        |energyDeriv q0 (fun s => (U.a s - U'.a s) alpha)
          (unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha) t p.1 p.2| ≤ G p := by
  obtain ⟨B, hB, hbound⟩ := exists_flat_bound_unregDiffRhs CU CU' hq hT0
  let S : ℝ := 2 * (Csup d q 0 0 (uniqSigma q0 d) * M)
  have hS : 0 ≤ S := mul_nonneg (by norm_num)
    (mul_nonneg (Csup_pos d q hq 0 0 (uniqSigma q0 d)).le (CU.M_nonneg hT0))
  refine ⟨unregEnergyDomFun d S B, integrable_unregEnergyDomFun S B, ?_⟩
  intro t ht alpha halpha p
  have hflat : ∀ k eta, mixedBracket k eta ^ (0 : ℝ) *
      ‖unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha k eta‖ ≤ B := by
    simpa only [Real.rpow_zero, one_mul] using hbound t ht alpha halpha
  have hmain := abs_energyDeriv_le (q := q0) (p1 := uniqSigma q0 d) (p2 := 0)
    (fun s => (U.a s - U'.a s) alpha)
    (unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha) t hS
    (fun k eta => envBound_diff_moment_atOrder CU CU'
      CU.atOrder_uniqSigma CU'.atOrder_uniqSigma hq halpha ht k eta) hflat p.1 p.2
  have he : 2 * q0 - uniqSigma q0 d - 0 = -(2 * (d : ℝ) + 3) := by
    rw [uniqSigma]; ring
  simpa only [he, unregEnergyDomFun] using hmain

end

end Limit

end LandauDamping
