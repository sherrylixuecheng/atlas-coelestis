import LandauDamping.Base.UniformConvergence
import LandauDamping.Limit.EpsilonLimit.PointwiseShear

/-!
# P15 Layer E — horizon-uniform convergence, jointly in `(t, k, η)`

`PointwiseRep.lean` records the sup-norm Cauchy estimate
`EpsilonLimitSetup.norm_regZeroMoment_sub_le_uniform`, whose right-hand side depends on the two
regularization scales **and on nothing else** — not on the time, not on the lattice mode, not on
the velocity frequency.  `tendstoUniformlyOn_limitCoeffRep` spends only the time half of that
uniformity, because that is all Checkpoint A′ needed.

This module spends all three at once.  The consequence used downstream is that the convergence
survives composition with an arbitrary *moving* evaluation point
(`tendstoUniformlyOn_regZeroMoment_curve`): both the field trace `b(t, ℓ, t·ℓ)` and the sheared
argument `b(t, k − ℓ, η − t·ℓ)` of the quadratic term are evaluations at points that move with the
time, and a fixed-frequency uniform statement says nothing about either.

The second half of the module is the internal-mode decay of the **regularized** field,
`EpsilonLimitSetup.norm_fieldCoeff_reg_le` — `PointwiseShear.lean`'s
`norm_bareFieldCoeff_reg_le` at `fieldCoeff` instead of `bareFieldCoeff`, from the same landed
weighted-`ℓ²` mode bound (`reg_fieldModeBounds`).  It is what lets Tannery's theorem run directly
on the regularized quadratic term of `eq:reg-profile`, with no detour through the bare field.

**Scope: `α = 0` only**, the locked scope of
`_formalization/p15e_nonlinear_graph_pointwise_replan.md`; see `PointwiseRep.lean`'s docstring.

Interval and regime: the horizon `[0, T]`, every mode, every velocity frequency, along the full
positive-scale filter `𝓝[Ioi 0] 0`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-! ## The joint uniform statement -/

/-- The horizon-uniform sup-norm Cauchy estimate, read as a `UniformCauchySeqOn` statement on the
**whole** product of the horizon with the frequency space.

Nothing new is proved here: `norm_regZeroMoment_sub_le_uniform`'s right-hand side already depends
only on the two scales, so the same filter argument that gives Cauchyness at one frequency gives it
at all frequencies simultaneously. -/
theorem EpsilonLimitSetup.uniformCauchySeqOn_regZeroMoment_prod {P : LDParameters d}
    (D : EpsilonLimitSetup P) :
    UniformCauchySeqOn
      (fun eps (p : ℝ × LatticeVec d × EuclideanSpace ℝ (Fin d)) => (D.S eps).a p.1 0 p.2.1 p.2.2)
      (𝓝[Set.Ioi 0] 0)
      (Set.Icc (0 : ℝ) D.T ×ˢ (Set.univ : Set (LatticeVec d × EuclideanSpace ℝ (Fin d)))) := by
  let l : Filter ℝ := 𝓝[Set.Ioi 0] 0
  intro u hu
  rcases Metric.mem_uniformity_dist.1 hu with ⟨delta, hdelta, hdeltaSub⟩
  have hbound := regCauchyUniformBound_tendsto (CRem := D.CRem) P D.S D.C D.hdata
  have hscaled : Tendsto (fun p : ℝ × ℝ => Csup d (Nat.floor P.m) 0 0 D.q0 *
      regCauchyUniformBound P D.q0 D.T D.M D.C_W D.gamma D.CRem D.N (D.S p.1) (D.S p.2))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
    simpa using hbound.const_mul (Csup d (Nat.floor P.m) 0 0 D.q0)
  have hboundLt : ∀ᶠ p : ℝ × ℝ in l ×ˢ l,
      Csup d (Nat.floor P.m) 0 0 D.q0 *
        regCauchyUniformBound P D.q0 D.T D.M D.C_W D.gamma D.CRem D.N
          (D.S p.1) (D.S p.2) < delta := by
    have h := hscaled.eventually_lt tendsto_const_nhds hdelta
    simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using h
  have hpos : ∀ᶠ p : ℝ × ℝ in l ×ˢ l, 0 < p.1 ∧ 0 < p.2 := by
    have hpairs : ∀ᶠ p : ℝ × ℝ in 𝓝[positiveScalePairs] (0, 0),
        p ∈ positiveScalePairs := self_mem_nhdsWithin
    simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using hpairs
  have hmaxFull : Tendsto (fun p : ℝ × ℝ => max p.1 p.2) (𝓝 (0, 0)) (𝓝 0) := by
    have hc : ContinuousAt (fun p : ℝ × ℝ => max p.1 p.2) (0, 0) :=
      continuousAt_fst.max continuousAt_snd
    simpa using hc.tendsto
  have hmax : Tendsto (fun p : ℝ × ℝ => max p.1 p.2) (l ×ˢ l) (𝓝 0) := by
    change Tendsto (fun p : ℝ × ℝ => max p.1 p.2)
      ((𝓝[Set.Ioi 0] 0) ×ˢ (𝓝[Set.Ioi 0] 0)) (𝓝 0)
    rw [← nhdsWithin_prod_eq]
    exact hmaxFull.mono_left inf_le_left
  have hmaxLe : ∀ᶠ p : ℝ × ℝ in l ×ˢ l, max p.1 p.2 ≤ 1 :=
    ((tendsto_order.1 hmax).2 1 zero_lt_one).mono fun _ hp => hp.le
  filter_upwards [hboundLt, hpos, hmaxLe] with p hpBound hp hpmax
  intro x hx
  apply hdeltaSub
  rw [dist_eq_norm]
  exact (D.norm_regZeroMoment_sub_le_uniform hp.1 hp.2 hpmax hx.1 x.2.1 x.2.2).trans_lt hpBound

/-- **The joint uniform convergence.**  The regularized zeroth moments converge to the canonical
continuous representative uniformly over the horizon *and* over all frequencies at once. -/
theorem EpsilonLimitSetup.tendstoUniformlyOn_regZeroMoment_prod {P : LDParameters d}
    (D : EpsilonLimitSetup P) :
    TendstoUniformlyOn
      (fun eps (p : ℝ × LatticeVec d × EuclideanSpace ℝ (Fin d)) => (D.S eps).a p.1 0 p.2.1 p.2.2)
      (fun p => D.limitCoeffRep p.1 p.2.1 p.2.2) (𝓝[Set.Ioi 0] 0)
      (Set.Icc (0 : ℝ) D.T ×ˢ (Set.univ : Set (LatticeVec d × EuclideanSpace ℝ (Fin d)))) :=
  D.uniformCauchySeqOn_regZeroMoment_prod.tendstoUniformlyOn_of_tendsto
    (fun p hp => D.regZeroMoment_tendsto_limitCoeffRep hp.1 p.2.1 p.2.2)

/-- **The moving-evaluation-point form.**  Along *any* curve of frequencies — in particular the
field trace's `ℓ ↦ (ℓ, t·ℓ)` and the shear's `(k − ℓ, η − t·ℓ)`, both of which move with the time —
the regularized zeroth moments converge uniformly on the horizon.

This is the statement the quadratic term's uniform passage to the limit consumes; the
fixed-frequency `tendstoUniformlyOn_limitCoeffRep` does not suffice for it. -/
theorem EpsilonLimitSetup.tendstoUniformlyOn_regZeroMoment_curve {P : LDParameters d}
    (D : EpsilonLimitSetup P) (kap : ℝ → LatticeVec d)
    (xi : ℝ → EuclideanSpace ℝ (Fin d)) :
    TendstoUniformlyOn (fun eps (s : ℝ) => (D.S eps).a s 0 (kap s) (xi s))
      (fun s => D.limitCoeffRep s (kap s) (xi s)) (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) := by
  have h := D.tendstoUniformlyOn_regZeroMoment_prod.comp (fun s : ℝ => (s, kap s, xi s))
  refine h.mono ?_
  intro s hs
  exact ⟨hs, Set.mem_univ _⟩

/-! ## The Gaussian regularizer on the zeroth moment -/

/-- The Gaussian regularizer does not increase the scale-uniform sup bound: its symbol is bounded
by one. -/
theorem EpsilonLimitSetup.norm_Seps_regZeroMoment_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖Seps eps ((D.S eps).a t 0) k eta‖ ≤ zeroMomentSupConst d P D.q0 D.M := by
  have hsym : ‖((sepsSymbol eps k eta : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sepsSymbol_nonneg eps k eta)]
    exact sepsSymbol_le_one eps k eta
  have hbase := D.norm_regZeroMoment_le heps ht k eta
  rw [Seps_apply, norm_mul]
  calc ‖((sepsSymbol eps k eta : ℝ) : ℂ)‖ * ‖(D.S eps).a t 0 k eta‖
      ≤ 1 * zeroMomentSupConst d P D.q0 D.M :=
        mul_le_mul hsym hbase (norm_nonneg _) zero_le_one
    _ = zeroMomentSupConst d P D.q0 D.M := one_mul _

/-! ## The regularized field's internal-mode decay -/

/-- **The regularized twin of `norm_bareFieldCoeff_reg_le`.**  The field of a regularized zeroth
moment decays like `⟨m⟩^{−q₀}` in the internal mode, with the *same* amplitude, uniformly in the
scale.

`reg_fieldModeBounds`'s weighted-`ℓ²` clause bounds the whole mode sum; one term of a nonnegative
summable series is at most its sum, and the `X_low` factor is capped by `M` on the horizon
(`xlowNorm_reg_le`).  The regularizer costs nothing here: the landed estimate is already stated at
`fieldCoeff`. -/
theorem EpsilonLimitSetup.norm_fieldCoeff_reg_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d) (j : Fin d) :
    ‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j‖
      ≤ bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M * latticeBracket k ^ (-D.q0) := by
  have hC := D.C eps heps
  obtain ⟨-, -, hsumm, hle⟩ := reg_fieldModeBounds P hC (Set.mem_Ici.mpr ht.1) j
  have hbpos : (0 : ℝ) < latticeBracket k :=
    lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)
  have hlhs0 : (0 : ℝ) ≤
      latticeBracket k ^ D.q0 * ‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j‖ :=
    mul_nonneg (Real.rpow_nonneg hbpos.le _) (norm_nonneg _)
  have hterm : (latticeBracket k ^ D.q0 * ‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j‖) ^ 2
      ≤ ∑' m : LatticeVec d,
          (latticeBracket m ^ D.q0 * ‖fieldCoeff eps D.W ((D.S eps).a t 0) t m j‖) ^ 2 :=
    hsumm.le_tsum k (fun m _ => sq_nonneg _)
  have hsqrt : latticeBracket k ^ D.q0 * ‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j‖
      ≤ Real.sqrt (∑' m : LatticeVec d,
          (latticeBracket m ^ D.q0 * ‖fieldCoeff eps D.W ((D.S eps).a t 0) t m j‖) ^ 2) := by
    have h := Real.sqrt_le_sqrt hterm
    rwa [Real.sqrt_sq hlhs0] at h
  have hcap : latticeBracket k ^ D.q0 * ‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j‖
      ≤ bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M := by
    refine hsqrt.trans (hle.trans ?_)
    exact mul_le_mul_of_nonneg_left (D.xlowNorm_reg_le heps ht)
      (fieldL2Const_nonneg d (Nat.floor P.m) hC.hq hC.hCW)
  have hid : latticeBracket k ^ (-D.q0) * latticeBracket k ^ D.q0 = 1 := by
    rw [← Real.rpow_add hbpos]
    simp
  calc ‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j‖
      = latticeBracket k ^ (-D.q0) *
          (latticeBracket k ^ D.q0 * ‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j‖) := by
        rw [← mul_assoc, hid, one_mul]
    _ ≤ latticeBracket k ^ (-D.q0) * bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M :=
        mul_le_mul_of_nonneg_left hcap (Real.rpow_nonneg hbpos.le _)
    _ = bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M * latticeBracket k ^ (-D.q0) :=
        mul_comm _ _

/-! ## The field converges uniformly on the horizon -/

/-- The bare fields of the regularized profiles converge to the bare field of the canonical
representative, uniformly on the horizon.  This is the moving-point uniform convergence at the
trace curve `s ↦ (ℓ, s·ℓ)`, multiplied by the fixed symbol `−i ℓ_j Ŵ(ℓ)`. -/
theorem EpsilonLimitSetup.tendstoUniformlyOn_bareFieldCoeff {P : LDParameters d}
    (D : EpsilonLimitSetup P) (l : LatticeVec d) (j : Fin d) :
    TendstoUniformlyOn (fun eps (s : ℝ) => bareFieldCoeff D.W ((D.S eps).a s 0) s l j)
      (fun s => bareFieldCoeff D.W (D.limitCoeffRep s) s l j) (𝓝[Set.Ioi 0] 0)
      (Set.Icc (0 : ℝ) D.T) := by
  have hcurve := D.tendstoUniformlyOn_regZeroMoment_curve (fun _ => l)
    (fun s => s • latticeToEuclidean l)
  have hmul := tendstoUniformlyOn_const_mul hcurve (-Complex.I * (l j : ℂ) * D.W l)
  have hfun : ∀ (b : MixedCoeffField d d) (s : ℝ),
      bareFieldCoeff D.W b s l j
        = (-Complex.I * (l j : ℂ) * D.W l) * b l (s • latticeToEuclidean l) :=
    fun _ _ => rfl
  simpa only [hfun] using hmul

/-- The **regularized** fields of the regularized profiles converge to the bare field of the
canonical representative, uniformly on the horizon.  The regularizer's own error
(`norm_fieldCoeff_sub_bare_le`) is already bounded by a scale-only quantity, so it transfers
through `tendstoUniformlyOn_of_norm_sub_le` with no new estimate. -/
theorem EpsilonLimitSetup.tendstoUniformlyOn_fieldCoeff {P : LDParameters d}
    (D : EpsilonLimitSetup P) (l : LatticeVec d) (j : Fin d) :
    TendstoUniformlyOn (fun eps (s : ℝ) => fieldCoeff eps D.W ((D.S eps).a s 0) s l j)
      (fun s => bareFieldCoeff D.W (D.limitCoeffRep s) s l j) (𝓝[Set.Ioi 0] 0)
      (Set.Icc (0 : ℝ) D.T) := by
  refine tendstoUniformlyOn_of_norm_sub_le (D.tendstoUniformlyOn_bareFieldCoeff l j)
    (c := fun eps => latticeBracketConst d D.q0 *
      (regFieldDiffAmp d P D.q0 D.C_W D.gamma 0 eps * D.M)) ?_ ?_
  · have hamp := regFieldDiffAmp_zero_left_tendsto P
      (q0 := D.q0) (C_W := D.C_W) (gamma := D.gamma)
    simpa using (hamp.mul_const D.M).const_mul (latticeBracketConst d D.q0)
  · have hid : Tendsto (fun eps : ℝ => eps) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
      tendsto_id.mono_left inf_le_left
    have hle1 : ∀ᶠ eps : ℝ in 𝓝[Set.Ioi 0] 0, eps ≤ 1 :=
      ((tendsto_order.1 hid).2 1 zero_lt_one).mono fun _ h => h.le
    filter_upwards [self_mem_nhdsWithin, hle1] with eps heps heps1 s hs
    exact D.norm_fieldCoeff_sub_bare_le heps heps1 ⟨s, hs⟩ l j

end

end Limit

end LandauDamping
