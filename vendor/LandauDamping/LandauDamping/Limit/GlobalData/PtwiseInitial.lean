import LandauDamping.Limit.GlobalData.PtwiseSplit
import LandauDamping.Gevrey.SmallDataAt

/-!
# R6/R7 Stage A, item 2 — the initial-data term, pointwise in time

Layer 2 of the split of `Limit/GlobalData/PtwiseDensity.lean` (BMM `lem:Ptwise`): the constant
`Limit.CinPtAt`/`Limit.CinPt` of the *pointwise* initial-data bound, its positivity and its
monotonicity in the Gevrey datum radius, and the estimate `Limit.rhoPtSq_Hin_le` itself. This is
`Density.Nb_Hin_le`'s own pointwise heart — the same two steps (the `H^{d/2+}↪C⁰` embedding
summed over modes, and "λ(t) is decreasing"), stopping before the time integral, and therefore
without the `√(∫₀^∞⟨t⟩^{-10})` factor the `L²`-in-time statement pays.

## Interval and regime

Every `t ≥ 0` — no upper endpoint, and no `t`-loss: the bound is flat in `t`. Needs
`d < 2⌊m⌋` (the Sobolev embedding), `0 < ε ≤ 1` (the heat regularizer), and a datum radius
`lam P 0 ≤ lam' ≤ P.lam1`; `CinPtAt_le_CinPt` returns the reduced-radius estimate to the landed
constant at `P.lam1`, so no consumer's statement moves.

## Source

BMM, *Landau damping: paraproducts and Gevrey regularity* (arXiv:1311.2870), `ineq:rhoPtID`
(`:1815-1819`), and this project's `eq:P11-Cin` for the constant. The full source correspondence
is recorded on
`Docs/formalization_map/modules/landaudamping_limit_globaldata_ptwisedensity.md`.

## Main definitions

* `Limit.CinPtAt`, `Limit.CinPt` — the pointwise initial constant at a general datum radius, and
  its value at the source's own `λ₁`.

## Main theorems

* `Limit.CinPtAt_pos`, `Limit.CinPt_pos` — the two positivity lemmas.
* `Limit.CinPtAt_le_CinPt` — monotonicity in the Gevrey radius.
* `Limit.rhoPtSq_Hin_le` — the initial-data term, pointwise (item 2).
-/

open MeasureTheory CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox

open scoped ENNReal ContDiff

namespace LandauDamping

namespace Limit

noncomputable section

variable {d : ℕ}

/-! ## Item 2 — the initial-data term -/

/-- **`eq:P11-Cin` without the time factor** — the constant of the *pointwise* initial-data
bound. `Density.Cin` is this times `√(π/2)`, the `√(∫₀^∞⟨t⟩^{-10})` that the `L²`-in-time
statement pays and the pointwise one does not.

Depends only on `(d, q, σ, b, s, λ₁)`: not on `T`, not on `ε`, not on `λ`, not on the datum. -/
def CinPtAt (d q : ℕ) (P : LDParameters d) (mu : ℝ) : ℝ :=
  2 ^ ((P.sigma + P.b + 5) / 2) * FieldTrace.GammaStar d (P.sigma + P.b + 5) mu P.s
    * FieldTrace.Csup d q mu P.s (P.sigma + P.b + 5)

/-- **The pointwise initial constant at the source's own datum radius `λ₁`** — the landed
constant, unchanged. R11 Part A proves the estimate at any datum radius `lam' ≤ λ₁`, and
`Limit.CinPtAt_le_CinPt` returns it to this one, so no consumer's statement moves. -/
def CinPt (d q : ℕ) (P : LDParameters d) : ℝ := CinPtAt d q P P.lam1

theorem CinPtAt_pos (d q : ℕ) (P : LDParameters d) (hq : d < 2 * q) {mu : ℝ} (hmu : 0 ≤ mu) :
    0 < CinPtAt d q P mu := by
  have hpow : (0 : ℝ) < 2 ^ ((P.sigma + P.b + 5) / 2) := Real.rpow_pos_of_pos two_pos _
  have hG : (0 : ℝ) < FieldTrace.GammaStar d (P.sigma + P.b + 5) mu P.s :=
    lt_of_lt_of_le zero_lt_one
      (FieldTrace.one_le_GammaStar (Density.zero_le_sigma_add_b_add_five P)
        hmu (s_pos P) (by linarith [s_le_one P] : P.s < 2))
  have hC : (0 : ℝ) < FieldTrace.Csup d q mu P.s (P.sigma + P.b + 5) :=
    FieldTrace.Csup_pos d q hq mu P.s (P.sigma + P.b + 5)
  rw [CinPtAt]
  positivity

theorem CinPt_pos (d q : ℕ) (P : LDParameters d) (hq : d < 2 * q) : 0 < CinPt d q P :=
  CinPtAt_pos d q P hq (Density.lam1_pos P).le

/-- `Γ_*` and `C_sup` are nondecreasing in the Gevrey radius, so the reduced-radius estimate
implies the landed one. -/
theorem CinPtAt_le_CinPt (d q : ℕ) (P : LDParameters d) (hq : d < 2 * q) {mu : ℝ}
    (hmu : 0 ≤ mu) (hle : mu ≤ P.lam1) : CinPtAt d q P mu ≤ CinPt d q P := by
  have hr : (0 : ℝ) ≤ P.sigma + P.b + 5 := Density.zero_le_sigma_add_b_add_five P
  have hp0 : (0 : ℝ) < P.s := s_pos P
  have hp2 : P.s < 2 := by linarith [s_le_one P]
  have hG : FieldTrace.GammaStar d (P.sigma + P.b + 5) mu P.s
      ≤ FieldTrace.GammaStar d (P.sigma + P.b + 5) P.lam1 P.s :=
    FieldTrace.GammaStar_mono_mu hr hmu hle hp0 hp2
  have hC : FieldTrace.Csup d q mu P.s (P.sigma + P.b + 5)
      ≤ FieldTrace.Csup d q P.lam1 P.s (P.sigma + P.b + 5) :=
    FieldTrace.Csup_mono_mu d q hmu hle P.s hr
  have hC0 : (0 : ℝ) ≤ FieldTrace.Csup d q mu P.s (P.sigma + P.b + 5) :=
    (FieldTrace.Csup_pos d q hq mu P.s (P.sigma + P.b + 5)).le
  have hpow : (0 : ℝ) < 2 ^ ((P.sigma + P.b + 5) / 2) := Real.rpow_pos_of_pos two_pos _
  rw [CinPt, CinPtAt, CinPtAt]
  have h1 : 2 ^ ((P.sigma + P.b + 5) / 2) * FieldTrace.GammaStar d (P.sigma + P.b + 5) mu P.s
      ≤ 2 ^ ((P.sigma + P.b + 5) / 2)
        * FieldTrace.GammaStar d (P.sigma + P.b + 5) P.lam1 P.s :=
    mul_le_mul_of_nonneg_left hG hpow.le
  have hG1 : (0 : ℝ) ≤ FieldTrace.GammaStar d (P.sigma + P.b + 5) P.lam1 P.s :=
    le_trans zero_le_one
      (FieldTrace.one_le_GammaStar hr (Density.lam1_pos P).le hp0 hp2)
  exact mul_le_mul h1 hC hC0 (mul_nonneg hpow.le hG1)

/-- **Item 2 — the initial-data term, pointwise in time** (BMM `ineq:rhoPtID`, lines 1815-1819).

    ∑_{k≠0} (⟨t⟩^b 𝒜(t;k,kt)‖Ĥ^in(t,k)‖)² ≤ (C^pt_in·ε₀)² ,   every `t ≥ 0`,

the `H^{d/2+}↪C⁰` step being `FieldTrace.tsum_fiber_sup_le` (which is
`FieldTrace.sobolev_sup_embedding` summed over modes) and the "λ(t) is decreasing" step being
`Density.jbr_rpow_mul_streamSymbolA_le_sharp`. This is `Density.Nb_Hin_le`'s own pointwise heart:
the same two steps, stopping before the time integral.

`hHin` is a naming hypothesis, exactly as in `Density.Nb_Hin_le`, so the statement is independent
of whether the regularizer `m` is `σ_ε` or `Π_ε`. -/
theorem rhoPtSq_Hin_le (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {lam' mu : ℝ} (hlamlo : lam P 0 ≤ lam') (hlamhi : lam' ≤ mu)
    (hmuhi : mu ≤ P.lam1)
    (fin : (Fin d → ℕ) → FieldTrace.MixedCoeffField d d) {eps0 : ℝ}
    (hsmall : SmallDataAt P mu (fun α => mixedCoeffUncurry (fin α)) eps0)
    (hvel : FieldTrace.IsVelocityMomentFamily fin)
    (hreg : ∀ k : LatticeVec d, FieldTrace.S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * fin 0 k (xToEuclidean ζ)))
    (hL2 : ∀ (k : LatticeVec d), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin α k ξ‖) ^ 2))
    (hint : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        FieldTrace.thetaepsHeat ε (η - ξ) * ‖fin 0 k ξ‖) volume)
    (hbdd : ∀ k : LatticeVec d, BddAbove (Set.range (fun ξ : EuclideanSpace ℝ (Fin d) =>
      sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin 0 k ξ‖)))
    (m : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (hm : ∀ k ξ, |m k ξ| ≤ 1)
    (Hin : ℝ → LatticeVec d → ℂ)
    (hHin : ∀ (t : ℝ) (k : LatticeVec d), Hin t k
      = ∫ ξ : EuclideanSpace ℝ (Fin d),
          (FieldTrace.thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * (m k ξ : ℂ)
            * fin 0 k ξ)
    {t : ℝ} (ht : 0 ≤ t) (heps0 : 0 ≤ eps0) :
    rhoPtSq P Hin t
      ≤ ENNReal.ofReal ((CinPt d (Nat.floor P.m) P * eps0) ^ 2) := by
  classical
  have hr : (0 : ℝ) ≤ P.sigma + P.b + 5 := Density.zero_le_sigma_add_b_add_five P
  have hmu : (0 : ℝ) ≤ lam' := le_trans (lam_pos P 0).le hlamlo
  have hp0 : (0 : ℝ) < P.s := s_pos P
  have hp1 : P.s ≤ 1 := s_le_one P
  set cc : ℝ := 2 ^ ((P.sigma + P.b + 5) / 2)
    * FieldTrace.GammaStar d (P.sigma + P.b + 5) lam' P.s with hcc
  set Y : LatticeVec d → ℝ := fun k => ⨆ ξ : EuclideanSpace ℝ (Fin d),
    (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin 0 k ξ‖) with hY
  set Ksup : LatticeVec d → ℝ≥0∞ := fun k => ⨆ η : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k η
      * ‖fin 0 k η‖) with hKsup
  have hcc0 : (0 : ℝ) ≤ cc := by
    rw [hcc]
    have hG : (0 : ℝ) ≤ FieldTrace.GammaStar d (P.sigma + P.b + 5) lam' P.s :=
      le_trans zero_le_one
        (FieldTrace.one_le_GammaStar hr hmu hp0 (by linarith [s_le_one P] : P.s < 2))
    have hpow : (0 : ℝ) < 2 ^ ((P.sigma + P.b + 5) / 2) := Real.rpow_pos_of_pos two_pos _
    positivity
  have hY0 : ∀ k : LatticeVec d, 0 ≤ Y k := by
    intro k
    rw [hY]
    exact Real.iSup_nonneg fun ξ => mul_nonneg
      (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)
  -- Steps 1+2 of `thm:P11-initial`, at a fixed time and without the `⟨t⟩^{-5}` gain
  have hpt : ∀ k : LatticeVec d, k ≠ 0 →
      Volterra.Resolvent.wAbs P Hin k t ^ 2 ≤ (cc * Y k) ^ 2 := by
    intro k hk
    have h13 := Density.jbr_rpow_mul_streamSymbolA_le_sharp_time P t ht
      (le_trans (lam_le_lam_zero P ht) hlamlo) hk
    have h12 := Density.sup_conv_le_of_symbol_le hε0 hε1 hmu hp0 hp1 hr m hm (fin 0) hint k
      (hbdd k) (t • latticeToEuclidean k)
    rw [← hHin t k] at h12
    have hjbr5nn : (0 : ℝ) ≤ jbr t ^ (-5 : ℝ) := Real.rpow_nonneg (jbr_pos t).le _
    have hjbr5 : jbr t ^ (-5 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_jbr t) (by norm_num)
    have hmid : Volterra.Resolvent.wAbs P Hin k t ≤ jbr t ^ (-5 : ℝ) * (cc * Y k) := by
      rw [Volterra.Resolvent.wAbs_def]
      have h1 : jbr t ^ P.b * streamSymbolA P t k * ‖Hin t k‖
          ≤ (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k
                (t • latticeToEuclidean k) * jbr t ^ (-5 : ℝ)) * ‖Hin t k‖ :=
        mul_le_mul_of_nonneg_right h13 (norm_nonneg _)
      refine le_trans h1 ?_
      have h2 : (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k
              (t • latticeToEuclidean k) * jbr t ^ (-5 : ℝ)) * ‖Hin t k‖
          = jbr t ^ (-5 : ℝ) * (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k
              (t • latticeToEuclidean k) * ‖Hin t k‖) := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left h12 hjbr5nn
    have hccY : (0 : ℝ) ≤ cc * Y k := mul_nonneg hcc0 (hY0 k)
    have hmid2 : Volterra.Resolvent.wAbs P Hin k t ≤ cc * Y k := by
      refine le_trans hmid ?_
      nlinarith [hjbr5, hccY]
    exact pow_le_pow_left₀ (Volterra.Resolvent.wAbs_nonneg _ _ _ _) hmid2 2
  -- pass to `ℝ≥0∞` and to the `ℝ≥0∞` supremum
  have hmode : ∀ k : {k : LatticeVec d // k ≠ 0},
      ENNReal.ofReal (Volterra.Resolvent.wAbs P Hin k.1 t ^ 2)
        ≤ (ENNReal.ofReal cc * Ksup k.1) ^ 2 := by
    intro k
    refine le_trans (ENNReal.ofReal_le_ofReal (hpt k.1 k.2)) ?_
    rw [ENNReal.ofReal_pow (mul_nonneg hcc0 (hY0 k.1))]
    refine pow_le_pow_left' ?_ 2
    rw [ENNReal.ofReal_mul hcc0]
    exact mul_le_mul' le_rfl (Density.ofReal_iSup_le _)
  have hsum : rhoPtSq P Hin t
      ≤ ENNReal.ofReal cc ^ 2 * ∑' k : LatticeVec d, Ksup k ^ 2 := by
    calc rhoPtSq P Hin t
        ≤ ∑' k : {k : LatticeVec d // k ≠ 0}, (ENNReal.ofReal cc * Ksup k.1) ^ 2 :=
          ENNReal.tsum_le_tsum hmode
      _ = ∑' k : {k : LatticeVec d // k ≠ 0}, ENNReal.ofReal cc ^ 2 * Ksup k.1 ^ 2 :=
          tsum_congr fun k => by rw [mul_pow]
      _ ≤ ∑' k : LatticeVec d, ENNReal.ofReal cc ^ 2 * Ksup k ^ 2 :=
          Density.tsum_kstar_le_tsum (fun k => ENNReal.ofReal cc ^ 2 * Ksup k ^ 2)
      _ = ENNReal.ofReal cc ^ 2 * ∑' k : LatticeVec d, Ksup k ^ 2 := ENNReal.tsum_mul_left
  -- item 11b with `SmallData`, exactly as in `Density.Nb_Hin_le`
  have h11b := FieldTrace.tsum_fiber_sup_le (d := d) (Nat.floor P.m) hq hmu hp1 fin hvel hreg hL2
  have hbudget : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s)
          (mixedCoeffUncurry (fin α)) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal eps0 := by
    have hdrop : ∀ α : Fin d → ℕ,
        weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s)
            (mixedCoeffUncurry (fin α)) ^ ((1 : ℝ) / 2)
          ≤ weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) mu P.s)
            (mixedCoeffUncurry (fin α)) ^ ((1 : ℝ) / 2) := by
      intro α
      refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0:ℝ) ≤ (1:ℝ)/2)
      exact weightedCoeffSq_mono_weight
        (fun k η => sobolevGevreyWeight_mono_lam hlamhi (P.sigma + P.b + 5) P.s k η) _
    refine le_trans (Finset.sum_le_sum fun α _ => hdrop α) ?_
    have hnn : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        0 ≤ gevreyNormSharpAt P mu (mixedCoeffUncurry (fin α)) := fun α _ => Real.sqrt_nonneg _
    have hrw : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) mu P.s)
            (mixedCoeffUncurry (fin α)) ^ ((1 : ℝ) / 2)
        = ENNReal.ofReal (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            gevreyNormSharpAt P mu (mixedCoeffUncurry (fin α))) := by
      rw [ENNReal.ofReal_sum_of_nonneg hnn]
      exact Finset.sum_congr rfl fun α hα =>
        (FieldTrace.ofReal_sqrt_toReal _ (hsmall.finite α hα)).symm
    rw [hrw]
    exact ENNReal.ofReal_le_ofReal hsmall.budget
  have hCsup0 : (0 : ℝ)
      ≤ FieldTrace.Csup d (Nat.floor P.m) lam' P.s (P.sigma + P.b + 5) :=
    (FieldTrace.Csup_pos d (Nat.floor P.m) hq lam' P.s (P.sigma + P.b + 5)).le
  have hroot : (∑' k : LatticeVec d, Ksup k ^ 2) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal (FieldTrace.Csup d (Nat.floor P.m) lam' P.s (P.sigma + P.b + 5))
          * ENNReal.ofReal eps0 :=
    le_trans h11b (mul_le_mul' le_rfl hbudget)
  have hid : ((∑' k : LatticeVec d, Ksup k ^ 2) ^ ((1 : ℝ) / 2)) ^ 2
      = ∑' k : LatticeVec d, Ksup k ^ 2 := by
    rw [← FieldTrace.enn_rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hsq2 : (∑' k : LatticeVec d, Ksup k ^ 2)
      ≤ (ENNReal.ofReal (FieldTrace.Csup d (Nat.floor P.m) lam' P.s (P.sigma + P.b + 5))
          * ENNReal.ofReal eps0) ^ 2 := by
    have h := pow_le_pow_left' hroot 2
    rwa [hid] at h
  calc rhoPtSq P Hin t
      ≤ ENNReal.ofReal cc ^ 2 * ∑' k : LatticeVec d, Ksup k ^ 2 := hsum
    _ ≤ ENNReal.ofReal cc ^ 2
          * (ENNReal.ofReal (FieldTrace.Csup d (Nat.floor P.m) lam' P.s (P.sigma + P.b + 5))
              * ENNReal.ofReal eps0) ^ 2 := mul_le_mul' le_rfl hsq2
    _ = ENNReal.ofReal ((CinPtAt d (Nat.floor P.m) P lam' * eps0) ^ 2) := by
        have hscal : cc * FieldTrace.Csup d (Nat.floor P.m) lam' P.s (P.sigma + P.b + 5) * eps0
            = CinPtAt d (Nat.floor P.m) P lam' * eps0 := by
          rw [CinPtAt, hcc]
        rw [← mul_pow, ← mul_assoc, ← ENNReal.ofReal_mul hcc0,
          ← ENNReal.ofReal_mul (mul_nonneg hcc0 hCsup0),
          ← ENNReal.ofReal_pow (mul_nonneg (mul_nonneg hcc0 hCsup0) heps0), hscal]
    _ ≤ ENNReal.ofReal ((CinPt d (Nat.floor P.m) P * eps0) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ ?_ 2)
        · exact mul_nonneg (CinPtAt_pos d (Nat.floor P.m) P hq hmu).le heps0
        · exact mul_le_mul_of_nonneg_right
            (CinPtAt_le_CinPt d (Nat.floor P.m) P hq hmu (hlamhi.trans hmuhi)) heps0

end

end Limit

end LandauDamping
