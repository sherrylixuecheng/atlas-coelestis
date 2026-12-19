import LandauDamping.Limit.EpsilonLimit.PointwiseLinear
import LandauDamping.Limit.CauchyRepair.FieldXlow
import LandauDamping.Limit.Forcing.QuadError

/-!
# P15 Layer E — the quadratic (shear) term passes to the limit at `α = 0`

This is the packet's principal analytic step.  `eq:unreg-profile`'s quadratic term at the zeroth
velocity moment is

    unregQuad W t a 0 = shearDot t (𝓕[a₀]) (𝒟ₜ a₀) ,   (`unregQuad_zero`)

an infinite sum over internal lattice modes `ℓ`, both of whose factors move with the scale.  The
content of this module is a **scale-uniform summable majorant** for that sum's terms, which turns
the passage to the limit into Tannery's theorem.

## The two uniform bounds, and where they come from

Both are the `α = 0` sup-embedding, spent twice:

* `EpsilonLimitSetup.norm_regZeroMoment_le` — a bound on `‖â₀^ε(t, m, ξ)‖` **uniform in the scale,
  the mode and the velocity frequency**.  This is `FieldTrace.fiber_sup_le_moment_sum_on` (the
  pointwise, not `sSup`, sup embedding; `RegClass.hq : d < 2⌊m⌋` is exactly its dimensional
  threshold) composed with `RegClass.hbound`'s scale-uniform `X_low` budget `M`.
* `EpsilonLimitSetup.norm_bareFieldCoeff_reg_le` — the field's **decay in the internal mode**,
  `‖Ê[â₀^ε](t, m)_j‖ ≤ C·⟨m⟩^{−q₀}`, again uniform in the scale.  This is the landed weighted-`ℓ²`
  field bound `bareFieldCoeff_l2_weighted_le_xlowNorm_of_trace` read at a single mode: one term of
  a nonnegative summable series is at most its sum.  The exponent `q₀` is admissible
  (`q0Admissible.lt_of_dim : d < q₀`), which is precisely what makes `∑_m ⟨m⟩^{−q₀}` converge —
  the weighted-`ℓ¹` route would only reach `⟨m⟩^{−N}` with `N < q₀ + γ_W − d/2`, too small to be
  summable in general, which is why the `ℓ²` half of `eq:P15a-aniso` is the one used here.

Multiplying them, and using that the streaming symbol is shear-invariant
(`Nonlinear.dtSymbol_shift`, so the `𝒟ₜ` factor is the **constant** `i(η − t·k)` and does not grow
with `ℓ`), gives `shearTailMajorant`, a fixed summable function of `ℓ` dominating every term of
every scale's shear sum and of the limit's.

## Scope

**`α = 0` only**, the locked scope of `_formalization/p15e_nonlinear_graph_pointwise_replan.md`;
see `PointwiseRep.lean`'s docstring for why no retained `α ≠ 0` admits this route.

Interval and regime: every horizon time `t ∈ [0, T]`, every mode `k`, every velocity frequency `η`,
along the full positive-scale filter `𝓝[Ioi 0] 0`.  The majorant depends on `(k, η)` and `t` but
**not** on the scale — the uniformity the argument needs.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-! ## Two named constants -/

/-- The scale-uniform sup bound on a zeroth velocity moment of `X_low`-size at most `M`:
`C_sup(d, ⌊m⌋, q₀)·M`. -/
noncomputable def zeroMomentSupConst (d : ℕ) (P : LDParameters d) (q0 M : ℝ) : ℝ :=
  Csup d (Nat.floor P.m) 0 0 q0 * M

theorem zeroMomentSupConst_nonneg (d : ℕ) (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) (q0 : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ zeroMomentSupConst d P q0 M :=
  mul_nonneg (Csup_pos d (Nat.floor P.m) hq 0 0 q0).le hM

/-- The amplitude of the internal-mode decay `⟨m⟩^{−q₀}` of the bare field of a zeroth moment of
`X_low`-size at most `M`. -/
noncomputable def bareFieldDecayConst (d : ℕ) (P : LDParameters d)
    (q0 C_W gamma M : ℝ) : ℝ :=
  fieldL2Const d (Nat.floor P.m) q0 C_W gamma * M

theorem bareFieldDecayConst_nonneg (d : ℕ) (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) {q0 C_W gamma M : ℝ} (hCW : 0 < C_W) (hM : 0 ≤ M) :
    0 ≤ bareFieldDecayConst d P q0 C_W gamma M :=
  mul_nonneg (fieldL2Const_nonneg d (Nat.floor P.m) hq hCW) hM

/-! ## The scale-uniform `X_low` budget -/

/-- The scale-uniform `X_low` budget is nonnegative, since it dominates a norm. -/
theorem EpsilonLimitSetup.M_nonneg {P : LDParameters d} (D : EpsilonLimitSetup P) : 0 ≤ D.M :=
  le_trans (xlowNorm_nonneg P (D.q0 + 1) _)
    ((D.C 1 one_pos).hbound 0 ⟨le_refl 0, D.hT0⟩)

/-- The `X_low` norm at the estimate order `q₀`, bounded by the class budget uniformly on the
horizon and in the scale.  `RegClass.hbound` is stated one Sobolev order higher; the descent is
`xlowNorm_mono_exponent`, whose finiteness slot is `RegClass.hfin` read at `q₀ + 1 ≤ p_mid`. -/
theorem EpsilonLimitSetup.xlowNorm_reg_le {P : LDParameters d} (D : EpsilonLimitSetup P)
    {eps : ℝ} (heps : 0 < eps) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) :
    xlowNorm P D.q0 (fun alpha => mixedCoeffUncurry ((D.S eps).a t alpha)) ≤ D.M :=
  le_trans (xlowNorm_mono_exponent P (by linarith) _
      (fun alpha halpha => weightedCoeffSq_ne_top_of_exponent_le
        (q0_add_one_le_pmidOf D.q0 d) _
          ((D.C eps heps).hfin t (Set.mem_Ici.mpr ht.1) alpha halpha).1))
    ((D.C eps heps).hbound t ht)

/-- The fibre `L²` masses at a single mode, summed over the retained hierarchy, are at most the
`X_low` norm.  This is `sqrt_fibreSq_le_sobolevNormQ` under the retained sum. -/
theorem EpsilonLimitSetup.sum_sqrt_fibreSq_le {P : LDParameters d} (D : EpsilonLimitSetup P)
    {eps : ℝ} (heps : 0 < eps) (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) (k : LatticeVec d) :
    ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        Real.sqrt (fibreSq D.q0 ((D.S eps).a t alpha) k)
      ≤ xlowNorm P D.q0 (fun alpha => mixedCoeffUncurry ((D.S eps).a t alpha)) := by
  rw [xlowNorm_def]
  refine Finset.sum_le_sum fun alpha halpha => ?_
  refine sqrt_fibreSq_le_sobolevNormQ D.q0 ((D.S eps).a t alpha) k ?_
    ((D.C eps heps).hfin_zero_lin ht halpha)
  intro k'
  simpa only [sobolevGevreyWeight_zero_zero] using (D.C eps heps).hL2_zero_lin ht k' halpha

/-! ## Item 7(a) — the scale-uniform sup bound on the zeroth moment -/

/-- **Stage C′, the first uniform bound.**  The regularized zeroth velocity moments are bounded in
sup norm by a single constant, uniformly in the scale, the lattice mode and the velocity
frequency.

The Sobolev sup embedding `fiber_sup_le_moment_sum_on` is applied at the *bare* weight
(`mu = 0`, `p = 0`, `r = q₀`) and at the single point `η`; the resulting sum of fibre masses is the
`X_low` norm, which `RegClass.hbound` caps by `M` uniformly. -/
theorem EpsilonLimitSetup.norm_regZeroMoment_le {P : LDParameters d} (D : EpsilonLimitSetup P)
    {eps : ℝ} (heps : 0 < eps) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖(D.S eps).a t 0 k eta‖ ≤ zeroMomentSupConst d P D.q0 D.M := by
  have hC := D.C eps heps
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht.1
  have htrace := fiber_sup_le_moment_sum_on (Nat.floor P.m) hC.hq (le_refl (0 : ℝ)) zero_le_one
    ((D.S eps).a t) (fun alpha halpha => (D.S eps).hvel t alpha halpha) (hC.hS3 t htI) k
    (fun alpha halpha => hC.hL2_zero_lin htI k halpha) eta
  have hone : (1 : ℝ) ≤ sobolevWeight D.q0 k eta :=
    one_le_sobolevWeight hC.hq0.pos.le k eta
  calc ‖(D.S eps).a t 0 k eta‖
      ≤ sobolevWeight D.q0 k eta * ‖(D.S eps).a t 0 k eta‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hone
    _ ≤ Csup d (Nat.floor P.m) 0 0 D.q0 *
          ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
            Real.sqrt (fibreSq D.q0 ((D.S eps).a t alpha) k) := by
        simpa only [fibreSq, sobolevGevreyWeight_zero_zero] using htrace
    _ ≤ Csup d (Nat.floor P.m) 0 0 D.q0 * D.M :=
        mul_le_mul_of_nonneg_left
          ((D.sum_sqrt_fibreSq_le heps t htI k).trans (D.xlowNorm_reg_le heps ht))
          (Csup_pos d (Nat.floor P.m) hC.hq 0 0 D.q0).le
    _ = zeroMomentSupConst d P D.q0 D.M := rfl

/-- The same sup bound at the limiting representative, by passing `norm_regZeroMoment_le` to the
limit along the positive-scale filter. -/
theorem EpsilonLimitSetup.norm_limitCoeffRep_le {P : LDParameters d} (D : EpsilonLimitSetup P)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖D.limitCoeffRep t k eta‖ ≤ zeroMomentSupConst d P D.q0 D.M := by
  refine le_of_tendsto (D.regZeroMoment_tendsto_limitCoeffRep ht k eta).norm ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact D.norm_regZeroMoment_le heps ht k eta

/-! ## Item 7(b) — the scale-uniform internal-mode decay of the field -/

/-- The trace bound at the moving point `η = t·k`, in the shape the landed weighted-`ℓ²` field
estimate consumes as its `htrace` slot.

This is `bracket_rpow_mul_norm_bareTrace_le` with the **truncated** naming predicate: a
`RegProfileSolution` carries `IsVelocityMomentFamilyOn (multiIndexLeDeg d ⌊m⌋)`, not the full
`IsVelocityMomentFamily`, so `fiber_sup_le_moment_sum_on` is the applicable form. -/
theorem EpsilonLimitSetup.bracket_rpow_mul_norm_bareTrace_reg_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps) (t : ℝ)
    (ht : t ∈ Set.Ici (0 : ℝ)) (k : LatticeVec d) :
    latticeBracket k ^ D.q0 * ‖bareTrace ((D.S eps).a t 0) t k‖
      ≤ Csup d (Nat.floor P.m) 0 0 D.q0 *
          ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
            Real.sqrt (fibreSq D.q0 ((D.S eps).a t alpha) k) := by
  have hC := D.C eps heps
  have hfib := fiber_sup_le_moment_sum_on (Nat.floor P.m) hC.hq (le_refl (0 : ℝ)) zero_le_one
    ((D.S eps).a t) (fun alpha halpha => (D.S eps).hvel t alpha halpha) (hC.hS3 t ht) k
    (fun alpha halpha => hC.hL2_zero_lin ht k halpha) (t • latticeToEuclidean k)
  simp only [sobolevGevreyWeight_zero_zero] at hfib
  refine le_trans ?_ hfib
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hlbm : latticeBracket k ≤ mixedBracket k (t • latticeToEuclidean k) := by
    rw [latticeBracket_eq_sqrt]
    simp only [mixedBracket]
    exact Real.sqrt_le_sqrt
      (by nlinarith [sq_nonneg ‖(t • latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖])
  exact Real.rpow_le_rpow (latticeBracket_nonneg k) hlbm hC.hq0.pos.le

/-- **Stage C′, the second uniform bound.**  The bare field of a regularized zeroth moment decays
like `⟨m⟩^{−q₀}` in the internal mode, with an amplitude independent of the scale.

`bareFieldCoeff_l2_weighted_le_xlowNorm_of_trace` bounds the whole weighted `ℓ²` mode sum; one term
of a nonnegative summable series is at most that sum, which is the pointwise statement here.  The
`X_low` factor is then capped by `M` uniformly (`xlowNorm_reg_le`). -/
theorem EpsilonLimitSetup.norm_bareFieldCoeff_reg_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d) (j : Fin d) :
    ‖bareFieldCoeff D.W ((D.S eps).a t 0) t k j‖
      ≤ bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M * latticeBracket k ^ (-D.q0) := by
  have hC := D.C eps heps
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht.1
  obtain ⟨hsumm, hle⟩ := bareFieldCoeff_l2_weighted_le_xlowNorm_of_trace P hC.hq
    hC.hCW hC.hgam D.W hC.hW ((D.S eps).a t) ((D.S eps).a t 0)
    (fun k' alpha halpha => hC.hL2_zero_lin htI k' halpha)
    (fun alpha halpha => hC.hfin_zero_lin htI halpha) t j
    (fun k' => D.bracket_rpow_mul_norm_bareTrace_reg_le heps t htI k')
  have hbpos : (0 : ℝ) < latticeBracket k :=
    lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)
  have hlhs0 : (0 : ℝ) ≤ latticeBracket k ^ D.q0 * ‖bareFieldCoeff D.W ((D.S eps).a t 0) t k j‖ :=
    mul_nonneg (Real.rpow_nonneg hbpos.le _) (norm_nonneg _)
  have hterm : (latticeBracket k ^ D.q0 * ‖bareFieldCoeff D.W ((D.S eps).a t 0) t k j‖) ^ 2
      ≤ ∑' m : LatticeVec d,
          (latticeBracket m ^ D.q0 * ‖bareFieldCoeff D.W ((D.S eps).a t 0) t m j‖) ^ 2 :=
    hsumm.le_tsum k (fun m _ => sq_nonneg _)
  have hsqrt : latticeBracket k ^ D.q0 * ‖bareFieldCoeff D.W ((D.S eps).a t 0) t k j‖
      ≤ Real.sqrt (∑' m : LatticeVec d,
          (latticeBracket m ^ D.q0 * ‖bareFieldCoeff D.W ((D.S eps).a t 0) t m j‖) ^ 2) := by
    have h := Real.sqrt_le_sqrt hterm
    rwa [Real.sqrt_sq hlhs0] at h
  have hcap : latticeBracket k ^ D.q0 * ‖bareFieldCoeff D.W ((D.S eps).a t 0) t k j‖
      ≤ bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M := by
    refine hsqrt.trans (hle.trans ?_)
    exact mul_le_mul_of_nonneg_left (D.xlowNorm_reg_le heps ht)
      (fieldL2Const_nonneg d (Nat.floor P.m) hC.hq hC.hCW)
  have hid : latticeBracket k ^ (-D.q0) * latticeBracket k ^ D.q0 = 1 := by
    rw [← Real.rpow_add hbpos]
    simp
  calc ‖bareFieldCoeff D.W ((D.S eps).a t 0) t k j‖
      = latticeBracket k ^ (-D.q0) *
          (latticeBracket k ^ D.q0 * ‖bareFieldCoeff D.W ((D.S eps).a t 0) t k j‖) := by
        rw [← mul_assoc, hid, one_mul]
    _ ≤ latticeBracket k ^ (-D.q0) * bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M :=
        mul_le_mul_of_nonneg_left hcap (Real.rpow_nonneg hbpos.le _)
    _ = bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M * latticeBracket k ^ (-D.q0) :=
        mul_comm _ _

/-- The same internal-mode decay at the limiting representative's bare field. -/
theorem EpsilonLimitSetup.norm_bareFieldCoeff_limit_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (j : Fin d) :
    ‖bareFieldCoeff D.W (D.limitCoeffRep t) t k j‖
      ≤ bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M * latticeBracket k ^ (-D.q0) := by
  have h := (D.bareFieldCoeff_tendsto_limitZeroMoment ⟨t, ht⟩ k j).norm
  rw [← D.limitCoeffRep_of_mem ht] at h
  refine le_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact D.norm_bareFieldCoeff_reg_le heps ht k j

/-! ## Item 7 — the scale-uniform summable majorant of the shear sum -/

/-- The amplitude of the shear majorant: `d` components, each carrying one field amplitude, one
streaming symbol `|η − t·k|` (constant in the internal mode, by `Nonlinear.dtSymbol_shift`) and
one moment sup bound. -/
noncomputable def shearTailConst (d : ℕ) (P : LDParameters d) (q0 C_W gamma M t : ℝ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ) * bareFieldDecayConst d P q0 C_W gamma M *
    ‖eta - t • latticeToEuclidean k‖ * zeroMomentSupConst d P q0 M

/-- **Stage C′, item 7 — the majorant.**  A fixed summable function of the internal mode `ℓ`,
depending on the frequency `(k, η)` and the time but **not** on the regularization scale, that
dominates every term of the `α = 0` shear sum. -/
noncomputable def shearTailMajorant (d : ℕ) (P : LDParameters d) (q0 C_W gamma M t : ℝ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) : LatticeVec d → ℝ :=
  fun l => shearTailConst d P q0 C_W gamma M t k eta * latticeBracket l ^ (-q0)

/-- The majorant is summable.  The lattice `p`-series `∑_ℓ ⟨ℓ⟩^{−q₀}` converges exactly because
`q0Admissible` puts `q₀` above the dimension — the reason this argument runs through the
weighted-`ℓ²` field bound rather than the weighted-`ℓ¹` one. -/
theorem summable_shearTailMajorant (d : ℕ) (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0) (C_W gamma M t : ℝ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Summable (shearTailMajorant d P q0 C_W gamma M t k eta) := by
  have hhalf : (d : ℝ) / 2 < q0 / 2 := by
    have hd := hq0.lt_of_dim
    linarith
  have hbase : Summable (fun l : LatticeVec d => latticeBracket l ^ (-q0)) := by
    refine (summable_latticeBracket_rpow_neg (d := d) hhalf).congr fun l => ?_
    congr 1
    ring
  exact hbase.mul_left _

/-- **Stage C′, item 7 — the termwise domination.**  Every summand of the `α = 0` shear sum, at any
datum obeying the two uniform bounds, is dominated by the majorant.

Stated at an arbitrary **pair** of data — a field family `E` and a streaming datum `c` — rather
than at the scale-indexed family, because it is used at every positive scale, at the limit, and
(with `E` and `c` genuinely different) at the *regularized* quadratic term of `eq:reg-profile`,
whose Gaussian regularizer sits on the streaming factor only. -/
theorem norm_shearTerm_dtMul_le_of_bounds {P : LDParameters d} {q0 C_W gamma M : ℝ}
    (t : ℝ) (E : LatticeVec d → Fin d → ℂ) (c : MixedCoeffField d d)
    (hfield : ∀ (m : LatticeVec d) (j : Fin d), ‖E m j‖
      ≤ bareFieldDecayConst d P q0 C_W gamma M * latticeBracket m ^ (-q0))
    (hsup : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖c m xi‖ ≤ zeroMomentSupConst d P q0 M)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) (l : LatticeVec d) :
    ‖shearTerm t E (dtMul t c) k eta l‖
      ≤ shearTailMajorant d P q0 C_W gamma M t k eta l := by
  have hterm : ∀ j : Fin d,
      ‖E l j * dtMul t c j (k - l) (eta - t • latticeToEuclidean l)‖
        ≤ (bareFieldDecayConst d P q0 C_W gamma M * latticeBracket l ^ (-q0)) *
            (‖eta - t • latticeToEuclidean k‖ * zeroMomentSupConst d P q0 M) := by
    intro j
    have hA0 : (0 : ℝ) ≤ bareFieldDecayConst d P q0 C_W gamma M * latticeBracket l ^ (-q0) :=
      le_trans (norm_nonneg _) (hfield l j)
    rw [dtMul_apply, Nonlinear.dtSymbol_shift, norm_mul, norm_mul, ← mul_assoc]
    calc ‖E l j‖ * ‖Nonlinear.dtSymbol t k eta j‖ *
            ‖c (k - l) (eta - t • latticeToEuclidean l)‖
        ≤ (bareFieldDecayConst d P q0 C_W gamma M * latticeBracket l ^ (-q0)) *
              ‖eta - t • latticeToEuclidean k‖ * zeroMomentSupConst d P q0 M := by
          refine mul_le_mul (mul_le_mul (hfield l j) (norm_dtSymbol_le_shift t k eta j)
            (norm_nonneg _) hA0) (hsup _ _) (norm_nonneg _) ?_
          exact mul_nonneg hA0 (norm_nonneg _)
      _ = (bareFieldDecayConst d P q0 C_W gamma M * latticeBracket l ^ (-q0)) *
              (‖eta - t • latticeToEuclidean k‖ * zeroMomentSupConst d P q0 M) := by ring
  calc ‖shearTerm t E (dtMul t c) k eta l‖
      ≤ ∑ j : Fin d, ‖E l j * dtMul t c j (k - l) (eta - t • latticeToEuclidean l)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, (bareFieldDecayConst d P q0 C_W gamma M * latticeBracket l ^ (-q0)) *
          (‖eta - t • latticeToEuclidean k‖ * zeroMomentSupConst d P q0 M) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = shearTailMajorant d P q0 C_W gamma M t k eta l := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
          shearTailMajorant, shearTailConst]
        ring

/-- **Stage C′, item 7 — the termwise domination at a bare field.**  The `(E, c) := (𝓕[b], b)`
instance of `norm_shearTerm_dtMul_le_of_bounds`, which is the one the pointwise limit of the
*unregularized* quadratic term consumes; the regularized term needs the two data to differ. -/
theorem norm_shearTerm_dtMul_le {P : LDParameters d} {q0 C_W gamma M : ℝ}
    (t : ℝ) (W : LatticeVec d → ℂ) (b : MixedCoeffField d d)
    (hfield : ∀ (m : LatticeVec d) (j : Fin d), ‖bareFieldCoeff W b t m j‖
      ≤ bareFieldDecayConst d P q0 C_W gamma M * latticeBracket m ^ (-q0))
    (hsup : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖b m xi‖ ≤ zeroMomentSupConst d P q0 M)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) (l : LatticeVec d) :
    ‖shearTerm t (bareFieldCoeff W b t) (dtMul t b) k eta l‖
      ≤ shearTailMajorant d P q0 C_W gamma M t k eta l :=
  norm_shearTerm_dtMul_le_of_bounds t (bareFieldCoeff W b t) b hfield hsup k eta l

/-- **Stage C′, item 7, in tail form.**  Outside any finite set of internal modes, the shear tail
of a datum obeying the two uniform bounds is at most the tail of the fixed majorant.

The right-hand side does not mention the datum at all, which is the uniformity the three-epsilon
argument of item 8 needs. -/
theorem tsum_compl_norm_shearTerm_le {P : LDParameters d} {q0 C_W gamma M : ℝ}
    (hq0 : q0Admissible P q0) (t : ℝ) (W : LatticeVec d → ℂ) (b : MixedCoeffField d d)
    (hfield : ∀ (m : LatticeVec d) (j : Fin d), ‖bareFieldCoeff W b t m j‖
      ≤ bareFieldDecayConst d P q0 C_W gamma M * latticeBracket m ^ (-q0))
    (hsup : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖b m xi‖ ≤ zeroMomentSupConst d P q0 M)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) (L : Finset (LatticeVec d)) :
    ∑' l : {x : LatticeVec d // x ∉ L},
        ‖shearTerm t (bareFieldCoeff W b t) (dtMul t b) k eta (l : LatticeVec d)‖
      ≤ ∑' l : {x : LatticeVec d // x ∉ L},
          shearTailMajorant d P q0 C_W gamma M t k eta (l : LatticeVec d) := by
  have hmaj : ∀ l : LatticeVec d,
      ‖shearTerm t (bareFieldCoeff W b t) (dtMul t b) k eta l‖
        ≤ shearTailMajorant d P q0 C_W gamma M t k eta l :=
    fun l => norm_shearTerm_dtMul_le t W b hfield hsup k eta l
  have hB : Summable (fun l : {x : LatticeVec d // x ∉ L} =>
      shearTailMajorant d P q0 C_W gamma M t k eta (l : LatticeVec d)) :=
    (summable_shearTailMajorant d P hq0 C_W gamma M t k eta).subtype _
  have hA : Summable (fun l : {x : LatticeVec d // x ∉ L} =>
      ‖shearTerm t (bareFieldCoeff W b t) (dtMul t b) k eta (l : LatticeVec d)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => hmaj (l : LatticeVec d)) hB
  exact hA.tsum_le_tsum (fun l => hmaj (l : LatticeVec d)) hB

/-! ## Item 8 — the finite internal-mode cutoff -/

/-- A finite set of internal modes outside which the majorant has total mass below any prescribed
tolerance: the tail of a convergent lattice series. -/
theorem exists_finset_shearTailMajorant_tsum_lt (d : ℕ) (P : LDParameters d) (q0 C_W gamma M t : ℝ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) {delta : ℝ} (hdelta : 0 < delta) :
    ∃ L : Finset (LatticeVec d), ∑' l : {x : LatticeVec d // x ∉ L},
      shearTailMajorant d P q0 C_W gamma M t k eta (l : LatticeVec d) < delta := by
  have htend := tendsto_tsum_compl_atTop_zero (shearTailMajorant d P q0 C_W gamma M t k eta)
  exact ((tendsto_order.1 htend).2 delta hdelta).exists

/-- **Stage C′, item 8.**  A *single* finite set of internal lattice modes outside which the shear
tail of the `α = 0` quadratic term is below any prescribed tolerance — simultaneously at **every**
positive scale and at the limit.

This is the uniform smallness the three-epsilon argument consumes: the cutoff is chosen from the
scale-free majorant, so it does not depend on the scale, and the limiting datum obeys the same two
bounds by `norm_bareFieldCoeff_limit_le` and `norm_limitCoeffRep_le`. -/
theorem EpsilonLimitSetup.exists_internalModeCutoff_forall_shearTail_lt {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) {delta : ℝ} (hdelta : 0 < delta) :
    ∃ L : Finset (LatticeVec d),
      (∀ eps : ℝ, 0 < eps → ∑' l : {x : LatticeVec d // x ∉ L},
          ‖shearTerm t (bareFieldCoeff D.W ((D.S eps).a t 0) t)
            (dtMul t ((D.S eps).a t 0)) k eta (l : LatticeVec d)‖ < delta)
        ∧ ∑' l : {x : LatticeVec d // x ∉ L},
            ‖shearTerm t (bareFieldCoeff D.W (D.limitCoeffRep t) t)
              (dtMul t (D.limitCoeffRep t)) k eta (l : LatticeVec d)‖ < delta := by
  obtain ⟨L, hL⟩ := exists_finset_shearTailMajorant_tsum_lt d P D.q0 D.C_W D.gamma D.M t k eta
    hdelta
  refine ⟨L, fun eps heps => ?_, ?_⟩
  · exact lt_of_le_of_lt (tsum_compl_norm_shearTerm_le (D.C 1 one_pos).hq0 t D.W
      ((D.S eps).a t 0) (fun m j => D.norm_bareFieldCoeff_reg_le heps ht m j)
      (fun m xi => D.norm_regZeroMoment_le heps ht m xi) k eta L) hL
  · exact lt_of_le_of_lt (tsum_compl_norm_shearTerm_le (D.C 1 one_pos).hq0 t D.W
      (D.limitCoeffRep t) (fun m j => D.norm_bareFieldCoeff_limit_le ht m j)
      (fun m xi => D.norm_limitCoeffRep_le ht m xi) k eta L) hL

/-! ## Item 9 — the quadratic term passes to the limit -/

/-- **Stage C′, item 9.**  The `α = 0` shear product converges, pointwise at every frequency, to
the shear product of the limiting field against the limiting streaming moment.

Tannery's theorem (`tendsto_tsum_of_dominated_convergence`) on the internal-mode sum: the termwise
limits are the already-landed pointwise field and moment convergences, and the scale-uniform
dominator is item 7's majorant. -/
theorem EpsilonLimitSetup.shearDot_dtMul_tendsto {P : LDParameters d} (D : EpsilonLimitSetup P)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun eps => shearDot t (bareFieldCoeff D.W ((D.S eps).a t 0) t)
        (dtMul t ((D.S eps).a t 0)) k eta)
      (𝓝[Set.Ioi 0] 0)
      (𝓝 (shearDot t (bareFieldCoeff D.W (D.limitCoeffRep t) t)
        (dtMul t (D.limitCoeffRep t)) k eta)) := by
  simp only [shearDot_eq_tsum_shearTerm]
  refine tendsto_tsum_of_dominated_convergence
    (f := fun eps (l : LatticeVec d) => shearTerm t (bareFieldCoeff D.W ((D.S eps).a t 0) t)
      (dtMul t ((D.S eps).a t 0)) k eta l)
    (g := fun l : LatticeVec d => shearTerm t (bareFieldCoeff D.W (D.limitCoeffRep t) t)
      (dtMul t (D.limitCoeffRep t)) k eta l)
    (bound := shearTailMajorant d P D.q0 D.C_W D.gamma D.M t k eta)
    (summable_shearTailMajorant d P (D.C 1 one_pos).hq0 D.C_W D.gamma D.M t k eta) ?_ ?_
  · intro l
    simp only [shearTerm, dtMul_apply, Nonlinear.dtSymbol_shift]
    refine tendsto_finsetSum _ fun j _ => ?_
    have hE := D.bareFieldCoeff_tendsto_limitZeroMoment ⟨t, ht⟩ l j
    rw [← D.limitCoeffRep_of_mem ht] at hE
    exact hE.mul (tendsto_const_nhds.mul
      (D.regZeroMoment_tendsto_limitCoeffRep ht (k - l) (eta - t • latticeToEuclidean l)))
  · filter_upwards [self_mem_nhdsWithin] with eps heps l
    exact norm_shearTerm_dtMul_le t D.W ((D.S eps).a t 0)
      (fun m j => D.norm_bareFieldCoeff_reg_le heps ht m j)
      (fun m xi => D.norm_regZeroMoment_le heps ht m xi) k eta l

/-- **Stage C′, item 9, in the source's own name.**  `unregQuad` at the zeroth moment converges
pointwise along the positive-scale filter.  This is `unregQuad_zero` on both sides of
`shearDot_dtMul_tendsto`. -/
theorem EpsilonLimitSetup.unregQuad_zero_tendsto {P : LDParameters d} (D : EpsilonLimitSetup P)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun eps => unregQuad D.W t ((D.S eps).a t) 0 k eta)
      (𝓝[Set.Ioi 0] 0)
      (𝓝 (unregQuad D.W t (fun _ => D.limitCoeffRep t) 0 k eta)) := by
  simpa only [unregQuad_zero] using D.shearDot_dtMul_tendsto ht k eta

end

end Limit

end LandauDamping
