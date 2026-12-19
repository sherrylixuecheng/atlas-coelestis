import LandauDamping.Limit.EpsilonLimit.Bounds
import LandauDamping.Limit.EpsilonLimit.PointwiseShear

/-!
# R11 Part B — the **regularized** density trace has the same `ε → 0` limit as the bare one

`Limit.EpsilonLimitSetup.regDensityCoeff_scaleSeq_tendsto` says the **bare** trace
`a_ε(t,k,tk)` converges to `Limit.EpsilonLimitSetup.limitDensityCoeff`.  Every `ε`-uniform
*density* bound this repository proves — P14's `Rho_eps` half of `eq:P15-limit-bounds`, through
`LandauDamping.GlobalData13.rho` — is a bound on the **regularized** trace
`ρ̂_ε(t,k) = Ĵ_ε a_ε(k, tk)` instead, because that is the density the regularized equation is
written with.  The Fatou passage of `Limit.EpsilonLimitSetup.limit_Rho_eps_le` therefore could not
consume it: its sequence is the bare one.

This module removes the mismatch, by proving that the two sequences have the **same** limit.

## The estimate that does it was already here

`Limit.latticeBracket_rpow_mul_norm_Jeps_sub_self_le` (`Limit/RegCauchy/FieldDiff.lean`) bounds
the *mode-wise* regularizer-minus-identity error

    ⟨k⟩^{q₀}·‖Ĵ_ε b(k,η) − b(k,η)‖  ≤  C·ε·Σ_j Σ_β √(fibreSq q₀ b_{e_j+β} k)
                                        + C'·ε^{p_mid−q₀}·Σ_α √(fibreSq p_mid b_α k) ,

at the *one* profile `b`.  `Limit.EpsilonLimitSetup.Jeps_fixedProfile_tendsto` already reads it at
a **fixed** profile and lets only the regularizer's scale go to zero.  The step taken here is the
**diagonal** one — the profile moves with the scale — and the only thing it needs beyond the
landed estimate is that the two fibre sums on the right are bounded **uniformly in `ε`**.  They
are: both are `X`-norms of the regularized solution at one mode, and `Limit.RegClass.hbound` and
`Limit.RegClass.hboundMid` cap them by the class constant `M` at every scale.  That is exactly
what `Limit.EpsilonLimitSetup` was built to carry.

## Interval and regime

Every horizon time `t ∈ [0,T]`, every lattice mode, every scale in `(0,1]`; the budget
`d/2 + 2 ≤ ⌊m⌋`, which is the one-derivative room the heat half of the error spends (it is implied
by the public moment order `m > d + 4`).

## Main results

* `Limit.jErrConstA`, `Limit.jErrConstB` — the two `ε`-free amplitudes.
* `Limit.EpsilonLimitSetup.norm_Jeps_sub_self_le_uniform` — the diagonal error bound.
* `Limit.EpsilonLimitSetup.densityTrace_scaleSeq_tendsto` — the convergence.
* `Limit.EpsilonLimitSetup.limit_Rho_eps_le_reg` — `Limit.EpsilonLimitSetup.limit_Rho_eps_le`
  with its hypotheses moved to the regularized trace.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-! ## The two `ε`-free amplitudes -/

/-- The amplitude of the **heat** half of the regularizer-minus-identity trace error, at a
solution of `X_low`-size at most `M`: the heat first-moment constant, the Sobolev sup-embedding
constant at the bare weight, one factor of `d` for the `Σ_j`, and `M`. -/
def jErrConstA (d : ℕ) (M : ℝ) : ℝ :=
  FunctionSpaces.heatMomentConst d 0 * Csup d (d / 2 + 1) 0 0 0 * (d : ℝ) * M

/-- The amplitude of the **mode-cutoff** half of the same error, at a solution of `X_mid`-size at
most `M`. -/
def jErrConstB (d : ℕ) (q0 M : ℝ) : ℝ :=
  Csup d (d / 2 + 1) 0 0 (pmidOf q0 d) * M

theorem jErrConstA_nonneg (d : ℕ) (hq : d < 2 * (d / 2 + 1)) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ jErrConstA d M := by
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (Nat.cast_nonneg d)) hM
  · exact (FunctionSpaces.heatMomentConst_pos d 0).le
  · exact (Csup_pos d (d / 2 + 1) hq 0 0 0).le

theorem jErrConstB_nonneg (d : ℕ) (hq : d < 2 * (d / 2 + 1)) (q0 : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ jErrConstB d q0 M :=
  mul_nonneg (Csup_pos d (d / 2 + 1) hq 0 0 (pmidOf q0 d)).le hM

/-! ## The two fibre sums, bounded uniformly in the scale -/

/-- **The shifted fibre sum at the estimate order.**  The map `β ↦ e_j + β` is injective and
carries `multiIndexLeDeg d (d/2+1)` into `multiIndexLeDeg d ⌊m⌋` under the budget
`d/2 + 2 ≤ ⌊m⌋`, so the shifted sum is dominated by the full retained sum, hence by `M`. -/
theorem EpsilonLimitSetup.sum_sqrt_fibreSq_shift_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) (hmq : d / 2 + 2 ≤ Nat.floor P.m)
    {eps : ℝ} (heps : 0 < eps) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (j : Fin d) :
    ∑ beta ∈ multiIndexLeDeg d (d / 2 + 1),
        Real.sqrt (fibreSq D.q0 ((D.S eps).a t (Pi.single j 1 + beta)) k) ≤ D.M := by
  classical
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht.1
  have hinj : Set.InjOn (fun beta : Fin d → ℕ => Pi.single j 1 + beta)
      (multiIndexLeDeg d (d / 2 + 1) : Set (Fin d → ℕ)) := by
    intro b1 _ b2 _ h
    exact add_left_cancel h
  have himg : ∀ beta ∈ multiIndexLeDeg d (d / 2 + 1),
      (Pi.single j 1 + beta : Fin d → ℕ) ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    intro beta hbeta
    rw [mem_multiIndexLeDeg] at hbeta ⊢
    have hsum : (∑ i, (Pi.single j 1 + beta : Fin d → ℕ) i) = 1 + ∑ i, beta i := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        if_pos]
    omega
  have himage : ∑ alpha ∈ (multiIndexLeDeg d (d / 2 + 1)).image
        (fun beta : Fin d → ℕ => Pi.single j 1 + beta),
      Real.sqrt (fibreSq D.q0 ((D.S eps).a t alpha) k)
      = ∑ beta ∈ multiIndexLeDeg d (d / 2 + 1),
        Real.sqrt (fibreSq D.q0 ((D.S eps).a t (Pi.single j 1 + beta)) k) := by
    refine Finset.sum_image ?_
    intro b1 _ b2 _ h
    exact hinj (by simpa using ‹b1 ∈ multiIndexLeDeg d (d / 2 + 1)›)
      (by simpa using ‹b2 ∈ multiIndexLeDeg d (d / 2 + 1)›) h
  calc
    ∑ beta ∈ multiIndexLeDeg d (d / 2 + 1),
        Real.sqrt (fibreSq D.q0 ((D.S eps).a t (Pi.single j 1 + beta)) k)
        = ∑ alpha ∈ (multiIndexLeDeg d (d / 2 + 1)).image
            (fun beta : Fin d → ℕ => Pi.single j 1 + beta),
          Real.sqrt (fibreSq D.q0 ((D.S eps).a t alpha) k) := himage.symm
    _ ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          Real.sqrt (fibreSq D.q0 ((D.S eps).a t alpha) k) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Real.sqrt_nonneg _)
        intro alpha halpha
        rw [Finset.mem_image] at halpha
        obtain ⟨beta, hbeta, rfl⟩ := halpha
        exact himg beta hbeta
    _ ≤ D.M := le_trans (D.sum_sqrt_fibreSq_le heps t htI k) (D.xlowNorm_reg_le heps ht)

/-- **The fibre sum at the intermediate order**, dominated by `Limit.RegClass.hboundMid`. -/
theorem EpsilonLimitSetup.sum_sqrt_fibreSq_mid_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d) :
    ∑ alpha ∈ multiIndexLeDeg d (d / 2 + 1),
        Real.sqrt (fibreSq (pmidOf D.q0 d) ((D.S eps).a t alpha) k) ≤ D.M := by
  classical
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht.1
  have hC := D.C eps heps
  have hsub : multiIndexLeDeg d (d / 2 + 1) ⊆ multiIndexLeDeg d (Nat.floor P.m) := by
    intro alpha halpha
    rw [mem_multiIndexLeDeg] at halpha ⊢
    have := hC.hq
    omega
  have hterm : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      Real.sqrt (fibreSq (pmidOf D.q0 d) ((D.S eps).a t alpha) k)
        ≤ sobolevNormQ (pmidOf D.q0 d) (mixedCoeffUncurry ((D.S eps).a t alpha)) := by
    intro alpha halpha
    refine sqrt_fibreSq_le_sobolevNormQ (pmidOf D.q0 d) ((D.S eps).a t alpha) k ?_
      (hC.hfin t htI alpha halpha).1
    intro k'
    simpa only [sobolevGevreyWeight_zero_zero] using hC.hL2 t htI k' alpha halpha
  calc
    ∑ alpha ∈ multiIndexLeDeg d (d / 2 + 1),
        Real.sqrt (fibreSq (pmidOf D.q0 d) ((D.S eps).a t alpha) k)
        ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          Real.sqrt (fibreSq (pmidOf D.q0 d) ((D.S eps).a t alpha) k) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.sqrt_nonneg _)
    _ ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ (pmidOf D.q0 d) (mixedCoeffUncurry ((D.S eps).a t alpha)) :=
        Finset.sum_le_sum hterm
    _ ≤ D.M := hC.hboundMid t ht

/-! ## The diagonal regularizer-minus-identity bound -/

/-- **The regularizer-minus-identity error at the moving profile, with `ε`-free amplitudes.**

`Limit.latticeBracket_rpow_mul_norm_Jeps_sub_self_le` at `a := (S ε).a t`, with the two fibre
sums replaced by the class constant.  Both amplitudes are functions of `(d, q₀, M)` alone, so the
right-hand side tends to `0` as `ε → 0⁺` — which is the whole point.

Interval and regime: `t ∈ [0,T]`, `ε ∈ (0,1]`, every mode and every velocity frequency;
`d/2 + 2 ≤ ⌊m⌋`.

Faithfulness: exact (an implication between landed statements; no source label). -/
theorem EpsilonLimitSetup.norm_Jeps_sub_self_le_uniform {P : LDParameters d}
    (D : EpsilonLimitSetup P) (hmq : d / 2 + 2 ≤ Nat.floor P.m)
    {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖Jeps eps ((D.S eps).a t 0) k eta - (D.S eps).a t 0 k eta‖
      ≤ jErrConstA d D.M * eps
        + jErrConstB d D.q0 D.M * eps ^ (pmidOf D.q0 d - D.q0) := by
  classical
  have hC := D.C eps heps
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht.1
  set q : ℕ := d / 2 + 1 with hqdef
  have hq : d < 2 * q := by rw [hqdef]; omega
  have htop : ∀ alpha ∈ multiIndexLeDeg d (q + 1),
      alpha ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2)) := by
    intro alpha ha
    rw [mem_multiIndexLeDeg] at ha ⊢
    rw [hqdef] at ha
    omega
  set r : ℝ := pmidOf D.q0 d with hrdef
  have hgap : 0 < r - D.q0 := sub_pos.mpr (q0_lt_pmidOf D.q0 d)
  have hreg : ∀ k : LatticeVec d, S3RegX q (fun zeta : X d =>
      ((sobolevGevreyWeight r 0 0 k (xToEuclidean zeta) : ℝ) : ℂ) *
        (D.S eps).a t 0 k (xToEuclidean zeta)) := by
    intro k'
    have H := hC.hS3mid t htI k'
    have hqm : q ≤ Nat.floor P.m := by rw [hqdef]; omega
    refine ⟨CoordSobolev.contDiff_of_natLe H.1 (Nat.add_le_add_right hqm 2), ?_, ?_⟩
    · intro beta hb
      exact H.2.1 beta (by omega)
    · intro beta hb
      exact H.2.2 beta (by omega)
  have hraw := latticeBracket_rpow_mul_norm_Jeps_sub_self_le q hq hC.hq0.pos.le
    (lt_trans hC.hq0.lt_of_dim (q0_lt_pmidOf D.q0 d))
    (q0_lt_pmidOf D.q0 d).le heps heps1 ((D.S eps).a t)
    (fun alpha ha => hC.hvelTop t htI alpha (htop alpha ha))
    (hC.hareg t htI) hreg (hC.hmeasfib t htI)
    (fun k' alpha halpha => by
      simpa only [hrdef, sobolevGevreyWeight_zero_zero] using
        hC.hL2Top t htI k' alpha (htop alpha halpha))
    (fun k' alpha halpha => hC.hL2Top_descend t htI
      (q0_lt_pmidOf D.q0 d).le k' (htop alpha halpha))
    (hC.hint_zero_at heps t htI) k eta
  have hone : 1 ≤ latticeBracket k ^ D.q0 :=
    Real.one_le_rpow (one_le_latticeBracket k) hC.hq0.pos.le
  have hdrop : ‖Jeps eps ((D.S eps).a t 0) k eta - (D.S eps).a t 0 k eta‖
      ≤ latticeBracket k ^ D.q0 *
        ‖Jeps eps ((D.S eps).a t 0) k eta - (D.S eps).a t 0 k eta‖ :=
    le_mul_of_one_le_left (norm_nonneg _) hone
  refine hdrop.trans (hraw.trans ?_)
  -- the two fibre sums, capped by the class constant
  have hMnn : (0 : ℝ) ≤ D.M := D.M_nonneg
  have hA : ∑ j : Fin d, ∑ beta ∈ multiIndexLeDeg d q,
      Real.sqrt (fibreSq D.q0 ((D.S eps).a t (Pi.single j 1 + beta)) k) ≤ (d : ℝ) * D.M := by
    calc
      ∑ j : Fin d, ∑ beta ∈ multiIndexLeDeg d q,
          Real.sqrt (fibreSq D.q0 ((D.S eps).a t (Pi.single j 1 + beta)) k)
          ≤ ∑ _j : Fin d, D.M :=
            Finset.sum_le_sum fun j _ => D.sum_sqrt_fibreSq_shift_le hmq heps ht k j
      _ = (d : ℝ) * D.M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB : ∑ alpha ∈ multiIndexLeDeg d q,
      Real.sqrt (fibreSq r ((D.S eps).a t alpha) k) ≤ D.M :=
    D.sum_sqrt_fibreSq_mid_le heps ht k
  have hCsup0 : (0 : ℝ) ≤ Csup d q 0 0 0 := (Csup_pos d q hq 0 0 0).le
  have hCsupr : (0 : ℝ) ≤ Csup d q 0 0 r := (Csup_pos d q hq 0 0 r).le
  have hheat0 : (0 : ℝ) ≤ FunctionSpaces.heatMomentConst d 0 :=
    (FunctionSpaces.heatMomentConst_pos d 0).le
  have hepsr : (0 : ℝ) ≤ eps ^ (r - D.q0) := Real.rpow_nonneg heps.le _
  have hfirst : FunctionSpaces.heatMomentConst d 0 * eps * Csup d q 0 0 0 *
      ∑ j : Fin d, ∑ beta ∈ multiIndexLeDeg d q,
        Real.sqrt (fibreSq D.q0 ((D.S eps).a t (Pi.single j 1 + beta)) k)
      ≤ jErrConstA d D.M * eps := by
    have hc : (0 : ℝ) ≤ FunctionSpaces.heatMomentConst d 0 * eps * Csup d q 0 0 0 :=
      mul_nonneg (mul_nonneg hheat0 heps.le) hCsup0
    calc
      FunctionSpaces.heatMomentConst d 0 * eps * Csup d q 0 0 0 *
          ∑ j : Fin d, ∑ beta ∈ multiIndexLeDeg d q,
            Real.sqrt (fibreSq D.q0 ((D.S eps).a t (Pi.single j 1 + beta)) k)
          ≤ FunctionSpaces.heatMomentConst d 0 * eps * Csup d q 0 0 0 * ((d : ℝ) * D.M) :=
            mul_le_mul_of_nonneg_left hA hc
      _ = jErrConstA d D.M * eps := by rw [jErrConstA, hqdef]; ring
  have hsecond : eps ^ (r - D.q0) * Csup d q 0 0 r *
      ∑ alpha ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq r ((D.S eps).a t alpha) k)
      ≤ jErrConstB d D.q0 D.M * eps ^ (pmidOf D.q0 d - D.q0) := by
    have hc : (0 : ℝ) ≤ eps ^ (r - D.q0) * Csup d q 0 0 r := mul_nonneg hepsr hCsupr
    calc
      eps ^ (r - D.q0) * Csup d q 0 0 r *
          ∑ alpha ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq r ((D.S eps).a t alpha) k)
          ≤ eps ^ (r - D.q0) * Csup d q 0 0 r * D.M := mul_le_mul_of_nonneg_left hB hc
      _ = jErrConstB d D.q0 D.M * eps ^ (pmidOf D.q0 d - D.q0) := by
            rw [jErrConstB, hrdef, hqdef]; ring
  linarith

/-! ## The convergence -/

/-- **The regularized density trace converges to the limiting one.**

`ρ̂_{ε_n}(t,k) = Ĵ_{ε_n} a_{ε_n}(k, tk) → Limit.EpsilonLimitSetup.limitDensityCoeff t k`
along any sequence of scales in `(0,1]` tending to `0` from the right.  The bare trace does so by
`Limit.EpsilonLimitSetup.regDensityCoeff_scaleSeq_tendsto`; the difference between the two
tends to `0` by `Limit.EpsilonLimitSetup.norm_Jeps_sub_self_le_uniform`, whose amplitudes do not
move with the scale.

Interval and regime: `t ∈ [0,T]`, every mode; `d/2 + 2 ≤ ⌊m⌋`.

Faithfulness: exact (an implication between landed statements; no source label). -/
theorem EpsilonLimitSetup.densityTrace_scaleSeq_tendsto {P : LDParameters d}
    (D : EpsilonLimitSetup P) (hmq : d / 2 + 2 ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d)
    (e : ℕ → ℝ) (hpos : ∀ n, 0 < e n) (hle1 : ∀ n, e n ≤ 1)
    (htend : Tendsto e atTop (𝓝[Set.Ioi (0 : ℝ)] 0)) :
    Tendsto (fun n => densityTrace (e n) ((D.S (e n)).a t 0) t k) atTop
      (𝓝 (D.limitDensityCoeff t k)) := by
  classical
  set eta : EuclideanSpace ℝ (Fin d) := t • latticeToEuclidean k with hetadef
  -- the bare trace converges
  have hbare : Tendsto (fun n => (D.S (e n)).a t 0 k eta) atTop
      (𝓝 (D.limitDensityCoeff t k)) := by
    rw [EpsilonLimitSetup.limitDensityCoeff, dif_pos ht]
    exact (D.regZeroMoment_tendsto ⟨t, ht⟩ k eta).comp htend
  -- the regularizer error tends to zero
  have hid : Tendsto e atTop (𝓝 (0 : ℝ)) := htend.mono_right inf_le_left
  have hgap : 0 < pmidOf D.q0 d - D.q0 := sub_pos.mpr (q0_lt_pmidOf D.q0 d)
  have hpow : Tendsto (fun n => e n ^ (pmidOf D.q0 d - D.q0)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, Real.zero_rpow hgap.ne'] using
      (Real.continuousAt_rpow_const 0 _ (Or.inr hgap.le)).tendsto.comp hid
  have hrhs : Tendsto (fun n => jErrConstA d D.M * e n
      + jErrConstB d D.q0 D.M * e n ^ (pmidOf D.q0 d - D.q0)) atTop (𝓝 (0 : ℝ)) := by
    simpa using (hid.const_mul (jErrConstA d D.M)).add
      (hpow.const_mul (jErrConstB d D.q0 D.M))
  have herr : Tendsto (fun n => densityTrace (e n) ((D.S (e n)).a t 0) t k
      - (D.S (e n)).a t 0 k eta) atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) hrhs
    have h := D.norm_Jeps_sub_self_le_uniform hmq (hpos n) (hle1 n) ht k eta
    simpa only [densityTrace_def, hetadef] using h
  have hsum := herr.add hbare
  simpa using hsum

/-! ## The Fatou passage, at the regularized trace -/

/-- **`Limit.EpsilonLimitSetup.limit_Rho_eps_le` with its hypotheses at the regularized trace.**

The bound `Rho_ε ≤ B` that P14's closure actually proves is a bound on `ρ̂_ε = Ĵ_ε a_ε`, not on
the bare trace; this is that theorem's statement with the sequence replaced accordingly, which is
now legitimate because `Limit.EpsilonLimitSetup.densityTrace_scaleSeq_tendsto` identifies the two
limits.

Interval and regime: the horizon `[0,T]` of the given bundle; `d/2 + 2 ≤ ⌊m⌋`.

Faithfulness: exact (the same Fatou argument as the landed theorem, at a different sequence). -/
theorem positiveScaleSeq_le_one (n : ℕ) : positiveScaleSeq n ≤ 1 := by
  rw [positiveScaleSeq]
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  rw [inv_le_one_iff₀]
  exact Or.inr hn

/-- **The `ℝ≥0∞` half of `Limit.EpsilonLimitSetup.limit_Rho_eps_le_reg`**, kept separate because
the infinite-horizon tail of `Limit.ScatteringData.rhoTail` needs the **mass** and not its
junk-tolerant real square root: `Rho_eps` is `√((·).toReal)`, which is `0` on the divergent
branch, so a real bound on it carries no finiteness and cannot be integrated over a growing
horizon.

Interval and regime: the horizon `[0,T]` of the given bundle; `d/2 + 2 ≤ ⌊m⌋`.

Faithfulness: exact. -/
theorem EpsilonLimitSetup.limit_rhoMass_le_reg {P : LDParameters d}
    (D : EpsilonLimitSetup P) (hmq : d / 2 + 2 ≤ Nat.floor P.m) (B : ℝ) (hB : 0 ≤ B)
    (e : ℕ → ℝ) (hpos : ∀ n, 0 < e n) (hle1 : ∀ n, e n ≤ 1)
    (htend : Tendsto e atTop (𝓝[Set.Ioi (0 : ℝ)] 0))
    (hmeas : ∀ n, AEMeasurable
      (fun t => ENNReal.ofReal (jbr t ^ (2 * P.b)) *
        ∑' k : {k : LatticeVec d // k ≠ 0}, ENNReal.ofReal
          (streamSymbolA P t k.1 ^ 2 *
            ‖densityTrace (e n) ((D.S (e n)).a t 0) t k.1‖ ^ 2))
      (volume.restrict (Set.Ioc 0 D.T)))
    (hfin : ∀ n, rhoMass P
      (fun t k => densityTrace (e n) ((D.S (e n)).a t 0) t k) D.T ≠ ⊤)
    (hbound : ∀ n, Rho_eps P
      (fun t k => densityTrace (e n) ((D.S (e n)).a t 0) t k) D.T ≤ B) :
    rhoMass P D.limitDensityCoeff D.T ≤ ENNReal.ofReal (B ^ 2) := by
  have hlim : rhoMass P D.limitDensityCoeff D.T
      ≤ liminf (fun n => rhoMass P
        (fun t k => densityTrace (e n) ((D.S (e n)).a t 0) t k) D.T) atTop := by
    refine rhoMass_le_liminf_of_tendsto P D.T
      (rho := fun n t k => densityTrace (e n) ((D.S (e n)).a t 0) t k)
      (rhoLim := D.limitDensityCoeff) hmeas ?_
    intro t ht k
    exact D.densityTrace_scaleSeq_tendsto hmq ⟨ht.1.le, ht.2⟩ k e hpos hle1 htend
  have hmassSeq : ∀ n, rhoMass P
      (fun t k => densityTrace (e n) ((D.S (e n)).a t 0) t k) D.T
        ≤ ENNReal.ofReal (B ^ 2) := fun n =>
    rhoMass_le_of_Rho_eps_le P _ D.T B hB (hfin n) (hbound n)
  exact hlim.trans (liminf_le_of_frequently_le' (Frequently.of_forall hmassSeq))

/-- **`Limit.EpsilonLimitSetup.limit_Rho_eps_le` with its hypotheses at the regularized trace**,
in real-valued form. -/
theorem EpsilonLimitSetup.limit_Rho_eps_le_reg {P : LDParameters d}
    (D : EpsilonLimitSetup P) (hmq : d / 2 + 2 ≤ Nat.floor P.m) (B : ℝ) (hB : 0 ≤ B)
    (e : ℕ → ℝ) (hpos : ∀ n, 0 < e n) (hle1 : ∀ n, e n ≤ 1)
    (htend : Tendsto e atTop (𝓝[Set.Ioi (0 : ℝ)] 0))
    (hmeas : ∀ n, AEMeasurable
      (fun t => ENNReal.ofReal (jbr t ^ (2 * P.b)) *
        ∑' k : {k : LatticeVec d // k ≠ 0}, ENNReal.ofReal
          (streamSymbolA P t k.1 ^ 2 *
            ‖densityTrace (e n) ((D.S (e n)).a t 0) t k.1‖ ^ 2))
      (volume.restrict (Set.Ioc 0 D.T)))
    (hfin : ∀ n, rhoMass P
      (fun t k => densityTrace (e n) ((D.S (e n)).a t 0) t k) D.T ≠ ⊤)
    (hbound : ∀ n, Rho_eps P
      (fun t k => densityTrace (e n) ((D.S (e n)).a t 0) t k) D.T ≤ B) :
    Rho_eps P D.limitDensityCoeff D.T ≤ B := by
  have hmass : rhoMass P D.limitDensityCoeff D.T ≤ ENNReal.ofReal (B ^ 2) :=
    D.limit_rhoMass_le_reg hmq B hB e hpos hle1 htend hmeas hfin hbound
  rw [Rho_eps_eq_sqrt_rhoMass_toReal]
  have hreal : (rhoMass P D.limitDensityCoeff D.T).toReal ≤ B ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (sq_nonneg B) hmass
  have hsqrt := Real.sq_sqrt (ENNReal.toReal_nonneg :
    0 ≤ (rhoMass P D.limitDensityCoeff D.T).toReal)
  nlinarith [Real.sqrt_nonneg (rhoMass P D.limitDensityCoeff D.T).toReal]

end

end Limit

end LandauDamping
