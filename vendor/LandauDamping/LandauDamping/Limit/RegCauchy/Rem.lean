import AnalysisBase.Analysis.PolyExpSharp
import LandauDamping.Limit.RegCauchy.Lin
import LandauDamping.Limit.RegCauchy.FieldDiffMode
import LandauDamping.Limit.MomentShift
import LandauDamping.Limit.RegularizerError.Combined

/-!
# P15 Layer D-E — the regularized remainder rate

This module records the modulus that an honest full-`X_low` remainder estimate must use.
The low-moment `J^flat_epsilon - J^flat_epsilon'` contribution has the general-order rate
`jModulus P q0 (max epsilon epsilon')`.  At the top moment order the available `S_epsilon -
S_epsilon'` estimate has the slower rate `varpi d P q0 epsilon epsilon'`.  Consequently the full
remainder modulus is their sum; neither term uniformly absorbs the other under `q0Admissible`
alone.

The one-extra-moment parameter shift this module runs on used to be a `private` definition here.
It is now `Limit.extraMomentParameters` (`Limit/MomentShift.lean`), public because a second
consumer appeared at the other end of the tree —
`Limit.exists_regProfileSolution_globalData13_extraMoment` reads the construction's Gevrey clauses
one moment higher by exactly this device.

## One-extra-moment repair

The source regularizer estimate consumes `alpha + e_j`.  Therefore controlling the full retained
range `|alpha| <= floor P.m` requires input through `floor P.m + 1`; the previous one-moment-lower
statement cannot supply the top trace.  The human gate approved carrying exactly this one additional
velocity moment.  Internally, `Jeps_sub_xlow_le_of_extra_moment` applies the existing theorem to an
auxiliary parameter whose moment budget is `floor P.m + 1`.  The original dimensional hypothesis
already implies the auxiliary one, and every analytic parameter and rate is unchanged.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-- The one-extra-moment fibre integrability descends to every lower Sobolev exponent. -/
theorem RegClass.hL2Top_descend {P : LDParameters d} {eps : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S : RegProfileSolution P eps W}
    (C : RegClass P eps W q0 T M C_W gamma N S) (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ))
    {r : ℝ} (hr : r ≤ pmidOf q0 d) (k : LatticeVec d)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2))) :
    Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      (sobolevWeight r k eta * ‖S.a t alpha k eta‖) ^ 2) := by
  have hm : AEStronglyMeasurable (fun eta : EuclideanSpace ℝ (Fin d) =>
      (sobolevWeight r k eta * ‖S.a t alpha k eta‖) ^ 2) volume :=
    (((measurable_sobolevWeight r k).aestronglyMeasurable.mul
      (C.hmeasfib t ht alpha k).norm).pow 2)
  have htop : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      (sobolevWeight (pmidOf q0 d) k eta * ‖S.a t alpha k eta‖) ^ 2) := by
    simpa only [sobolevGevreyWeight_zero_zero] using C.hL2Top t ht k alpha halpha
  refine Integrable.mono' htop hm ?_
  filter_upwards with eta
  have hs : 0 ≤ sobolevWeight r k eta * ‖S.a t alpha k eta‖ :=
    mul_nonneg (sobolevWeight_pos _ _ _).le (norm_nonneg _)
  have hw : sobolevWeight r k eta ≤ sobolevWeight (pmidOf q0 d) k eta :=
    Real.rpow_le_rpow_of_exponent_le (one_le_mixedBracket k eta) hr
  have hle := mul_le_mul_of_nonneg_right hw (norm_nonneg (S.a t alpha k eta))
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hs]
  nlinarith

private theorem RegClass.hfinTop_descend {P : LDParameters d} {eps : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma r : ℝ} {N : ℕ}
    {S : RegProfileSolution P eps W}
    (C : RegClass P eps W q0 T M C_W gamma N S) (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ))
    (hr : r ≤ P.sigma + 1) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2))) :
    weightedCoeffSq (sobolevWeight r) (mixedCoeffUncurry (S.a t alpha)) ≠ ⊤ :=
  ne_top_of_le_ne_top (C.hfinTop t ht alpha halpha)
    (weightedCoeffSq_mono_weight
      (fun k eta => sobolevWeight_le_sobolevGevreyWeight P t hr k eta)
      (mixedCoeffUncurry (S.a t alpha)))

/-- The direct cross-scale field estimate supplied by the one-extra-moment part of `RegClass`.
The displayed `R` is intentionally the unsimplified finite-family expression; the remainder
assembly below charges its two sums respectively to `henerTop` and `hboundMid`. -/
theorem regFieldDiff_modeBounds (P : LDParameters d) {eps eps' : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S' : RegProfileSolution P eps' W}
    (C' : RegClass P eps' W q0 T M C_W gamma N S')
    (heps : 0 < eps) (hepsMax : max eps eps' ≤ 1)
    (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) (j : Fin d) :
    let K := multiIndexLeDeg d (d / 2 + 1)
    let I := multiIndexLeDeg d (d / 2 + 2)
    let A := FunctionSpaces.heatMomentConst d 0 * (eps + eps') *
      Csup d (d / 2 + 1) 0 0 0 * K.card * d
    let B := (eps ^ (pmidOf q0 d - q0) + eps' ^ (pmidOf q0 d - q0)) *
      Csup d (d / 2 + 1) 0 0 (pmidOf q0 d)
    let R := A * Real.sqrt (I.card : ℝ) *
          (∑ alpha ∈ I, sobolevNormQ q0 (mixedCoeffUncurry (S'.a t alpha))) +
        B * Real.sqrt (K.card : ℝ) *
          (∑ alpha ∈ K, sobolevNormQ (pmidOf q0 d)
            (mixedCoeffUncurry (S'.a t alpha)))
    Summable (fun k : LatticeVec d =>
        ‖(fieldCoeff eps W (S'.a t 0) t - fieldCoeff eps' W (S'.a t 0) t) k j‖) ∧
      (∑' k : LatticeVec d,
        ‖(fieldCoeff eps W (S'.a t 0) t - fieldCoeff eps' W (S'.a t 0) t) k j‖)
          ≤ latticeBracketConst d q0 * (C_W * 2 ^ (gamma / 2) * R) ∧
      Summable (fun k : LatticeVec d =>
        (latticeBracket k ^ q0 *
          ‖(fieldCoeff eps W (S'.a t 0) t - fieldCoeff eps' W (S'.a t 0) t) k j‖) ^ 2) ∧
      Real.sqrt (∑' k : LatticeVec d,
        (latticeBracket k ^ q0 *
          ‖(fieldCoeff eps W (S'.a t 0) t - fieldCoeff eps' W (S'.a t 0) t) k j‖) ^ 2)
          ≤ C_W * 2 ^ (gamma / 2) * R := by
  classical
  dsimp only
  have hqd : d < 2 * (d / 2 + 1) := by omega
  have hqm : d / 2 + 1 ≤ Nat.floor P.m := by have := C'.hq; omega
  let K := multiIndexLeDeg d (d / 2 + 1)
  let I := multiIndexLeDeg d (d / 2 + 2)
  let A := FunctionSpaces.heatMomentConst d 0 * (eps + eps') *
    Csup d (d / 2 + 1) 0 0 0 * K.card * d
  let B := (eps ^ (pmidOf q0 d - q0) + eps' ^ (pmidOf q0 d - q0)) *
    Csup d (d / 2 + 1) 0 0 (pmidOf q0 d)
  let X : LatticeVec d → ℝ := fun k =>
    A * ∑ alpha ∈ I, Real.sqrt (fibreSq q0 (S'.a t alpha) k) +
    B * ∑ alpha ∈ K, Real.sqrt (fibreSq (pmidOf q0 d) (S'.a t alpha) k)
  have hIq : ∀ alpha ∈ I, ∀ k : LatticeVec d, Integrable
      (fun eta : EuclideanSpace ℝ (Fin d) =>
        (sobolevWeight q0 k eta * ‖S'.a t alpha k eta‖) ^ 2) := by
    intro alpha ha k
    exact C'.hL2Top_descend t ht (q0_lt_pmidOf q0 d).le k (by dsimp [I] at ha; rw [mem_multiIndexLeDeg] at ha ⊢; omega)
  have hIfin : ∀ alpha ∈ I,
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (S'.a t alpha)) ≠ ⊤ := by
    intro alpha ha
    exact C'.hfinTop_descend t ht C'.hq0.2.le (by dsimp [I] at ha; rw [mem_multiIndexLeDeg] at ha ⊢; omega)
  have hKr : ∀ alpha ∈ K, ∀ k : LatticeVec d, Integrable
      (fun eta : EuclideanSpace ℝ (Fin d) =>
        (sobolevWeight (pmidOf q0 d) k eta * ‖S'.a t alpha k eta‖) ^ 2) := by
    intro alpha ha k
    apply C'.hL2Top_descend t ht le_rfl k
    dsimp [K] at ha
    rw [mem_multiIndexLeDeg] at ha ⊢
    omega
  have hKfin : ∀ alpha ∈ K,
      weightedCoeffSq (sobolevWeight (pmidOf q0 d))
        (mixedCoeffUncurry (S'.a t alpha)) ≠ ⊤ := by
    intro alpha ha
    exact (C'.hfin t ht alpha (by dsimp [K] at ha; rw [mem_multiIndexLeDeg] at ha ⊢; omega)).1
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (FunctionSpaces.heatMomentConst_pos d 0).le
            (add_nonneg heps.le C'.heps.le))
          (Csup_pos d (d / 2 + 1) hqd 0 0 0).le)
        (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have hB0 : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg
      (add_nonneg (Real.rpow_nonneg heps.le _) (Real.rpow_nonneg C'.heps.le _))
      (Csup_pos d (d / 2 + 1) hqd 0 0 (pmidOf q0 d)).le
  have hagg := two_fibreSqrtSum_trace_majorant hA0 hB0 (S'.a t) (S'.a t)
    hIq hIfin hKr hKfin
  have hdr : (d : ℝ) < pmidOf q0 d := by
    rw [pmidOf]
    linarith [C'.hq0.pos]
  have htopmem : ∀ alpha ∈ multiIndexLeDeg d (d / 2 + 1 + 1),
      alpha ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2)) := by
    intro alpha ha
    rw [mem_multiIndexLeDeg] at ha ⊢
    omega
  -- `X` is shadowed by the local majorant `let X : LatticeVec d → ℝ` above, so the fibre's
  -- domain type must be written out as `Geometry.X d`.
  have hregTrace : ∀ k : LatticeVec d, S3RegX (d / 2 + 1) (fun zeta : Geometry.X d =>
      ((sobolevGevreyWeight (pmidOf q0 d) 0 0 k (xToEuclidean zeta) : ℝ) : ℂ) *
        S'.a t 0 k (xToEuclidean zeta)) := by
    intro k
    have H := C'.hS3mid t ht k
    refine ⟨CoordSobolev.contDiff_of_natLe H.1 (by omega), ?_, ?_⟩
    · intro beta hb
      exact H.2.1 beta (by omega)
    · intro beta hb
      exact H.2.2 beta (by omega)
  have htraceRaw := latticeBracket_rpow_mul_norm_Jeps_sub_Jeps_le
    (d / 2 + 1) hqd C'.hq0.pos.le hdr (q0_lt_pmidOf q0 d).le
    heps C'.heps (le_trans (le_max_left _ _) hepsMax)
    (le_trans (le_max_right _ _) hepsMax) (S'.a t)
    (fun alpha ha => C'.hvelTop t ht alpha (htopmem alpha ha))
    (C'.hareg t ht) hregTrace (C'.hmeasfib t ht)
    (fun k alpha ha => C'.hL2Top_descend t ht le_rfl k (htopmem alpha ha))
    (fun k alpha ha => C'.hL2Top_descend t ht (q0_lt_pmidOf q0 d).le k (htopmem alpha ha))
    (C'.hint_zero_at heps t ht) (C'.hint_zero_at C'.heps t ht)
  have htrace : ∀ k, latticeBracket k ^ q0 *
      ‖bareTrace (Jeps eps (S'.a t 0) - Jeps eps' (S'.a t 0)) t k‖ ≤ X k := by
    intro k
    have h := htraceRaw k (t • latticeToEuclidean k)
    have hheat : ∑ l : Fin d, ∑ beta ∈ K,
          Real.sqrt (fibreSq q0 (S'.a t (Pi.single l 1 + beta)) k)
        ≤ (d : ℝ) * (K.card : ℝ) *
            ∑ alpha ∈ I, Real.sqrt (fibreSq q0 (S'.a t alpha) k) := by
      calc
        ∑ l : Fin d, ∑ beta ∈ K,
            Real.sqrt (fibreSq q0 (S'.a t (Pi.single l 1 + beta)) k)
          ≤ ∑ _l : Fin d, ∑ _beta ∈ K, ∑ alpha ∈ I,
              Real.sqrt (fibreSq q0 (S'.a t alpha) k) := by
            refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun beta hbeta => ?_
            have hi : Pi.single l 1 + beta ∈ I := by
              dsimp [K] at hbeta
              dsimp [I]
              rw [mem_multiIndexLeDeg] at hbeta ⊢
              simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply,
                Finset.sum_ite_eq', Finset.mem_univ, if_true]
              omega
            exact Finset.single_le_sum
              (fun alpha _ => Real.sqrt_nonneg (fibreSq q0 (S'.a t alpha) k)) hi
        _ = (d : ℝ) * (K.card : ℝ) * ∑ alpha ∈ I,
              Real.sqrt (fibreSq q0 (S'.a t alpha) k) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    dsimp only [bareTrace, Pi.sub_apply, X]
    calc
      _ ≤ FunctionSpaces.heatMomentConst d 0 * (eps + eps') *
            Csup d (d / 2 + 1) 0 0 0 *
              (∑ l : Fin d, ∑ beta ∈ K,
                Real.sqrt (fibreSq q0 (S'.a t (Pi.single l 1 + beta)) k)) +
          B * ∑ alpha ∈ K, Real.sqrt (fibreSq (pmidOf q0 d) (S'.a t alpha) k) := by
            simpa only [B, K] using h
      _ ≤ A * ∑ alpha ∈ I, Real.sqrt (fibreSq q0 (S'.a t alpha) k) +
          B * ∑ alpha ∈ K, Real.sqrt (fibreSq (pmidOf q0 d) (S'.a t alpha) k) := by
            refine add_le_add ?_ le_rfl
            calc
              FunctionSpaces.heatMomentConst d 0 * (eps + eps') *
                    Csup d (d / 2 + 1) 0 0 0 *
                    (∑ l : Fin d, ∑ beta ∈ K,
                      Real.sqrt (fibreSq q0 (S'.a t (Pi.single l 1 + beta)) k))
                ≤ FunctionSpaces.heatMomentConst d 0 * (eps + eps') *
                    Csup d (d / 2 + 1) 0 0 0 *
                    ((d : ℝ) * (K.card : ℝ) *
                      ∑ alpha ∈ I, Real.sqrt (fibreSq q0 (S'.a t alpha) k)) := by
                      exact mul_le_mul_of_nonneg_left hheat
                        (mul_nonneg
                          (mul_nonneg (FunctionSpaces.heatMomentConst_pos d 0).le
                            (add_nonneg heps.le C'.heps.le))
                          (Csup_pos d (d / 2 + 1) hqd 0 0 0).le)
              _ = A * ∑ alpha ∈ I, Real.sqrt (fibreSq q0 (S'.a t alpha) k) := by
                    dsimp [A]
                    ring
      _ = _ := rfl
  have hmode := bareFieldCoeff_mode_bounds_of_trace_majorant
    (by linarith [C'.hq0.lt_of_dim]) C'.hCW (by linarith [C'.hgam]) W C'.hW
    (Jeps eps (S'.a t 0) - Jeps eps' (S'.a t 0)) t j X hagg.1 htrace
    hagg.2.1 hagg.2.2
  have hfield : fieldCoeff eps W (S'.a t 0) t - fieldCoeff eps' W (S'.a t 0) t =
      bareFieldCoeff W (Jeps eps (S'.a t 0) - Jeps eps' (S'.a t 0)) t := by
    rw [fieldCoeff_eq_bareFieldCoeff, fieldCoeff_eq_bareFieldCoeff,
      bareFieldCoeff_sub_fun]
  rw [hfield]
  simpa only [A, B, I, K, X] using hmode

/-- The scale-dependent coefficient in the direct field-difference estimate. -/
noncomputable def regFieldDiffAmp (d : ℕ) (P : LDParameters d)
    (q0 C_W gamma eps eps' : ℝ) : ℝ :=
  C_W * 2 ^ (gamma / 2) *
    (FunctionSpaces.heatMomentConst d 0 * (eps + eps') *
        Csup d (d / 2 + 1) 0 0 0 *
        ((multiIndexLeDeg d (d / 2 + 1)).card : ℝ) * d *
        Real.sqrt ((multiIndexLeDeg d (d / 2 + 2)).card : ℝ) +
      (eps ^ (pmidOf q0 d - q0) + eps' ^ (pmidOf q0 d - q0)) *
        Csup d (d / 2 + 1) 0 0 (pmidOf q0 d) *
        Real.sqrt ((multiIndexLeDeg d (d / 2 + 1)).card : ℝ))

theorem regFieldDiff_modeBounds_M (P : LDParameters d) {eps eps' : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S' : RegProfileSolution P eps' W}
    (C' : RegClass P eps' W q0 T M C_W gamma N S')
    (heps : 0 < eps) (hepsMax : max eps eps' ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (j : Fin d) :
    Summable (fun k : LatticeVec d =>
        ‖(fieldCoeff eps W (S'.a t 0) t - fieldCoeff eps' W (S'.a t 0) t) k j‖) ∧
      (∑' k : LatticeVec d,
        ‖(fieldCoeff eps W (S'.a t 0) t - fieldCoeff eps' W (S'.a t 0) t) k j‖)
          ≤ latticeBracketConst d q0 *
            (regFieldDiffAmp d P q0 C_W gamma eps eps' * M) ∧
      Summable (fun k : LatticeVec d =>
        (latticeBracket k ^ q0 *
          ‖(fieldCoeff eps W (S'.a t 0) t - fieldCoeff eps' W (S'.a t 0) t) k j‖) ^ 2) ∧
      Real.sqrt (∑' k : LatticeVec d,
        (latticeBracket k ^ q0 *
          ‖(fieldCoeff eps W (S'.a t 0) t - fieldCoeff eps' W (S'.a t 0) t) k j‖) ^ 2)
          ≤ regFieldDiffAmp d P q0 C_W gamma eps eps' * M := by
  classical
  have hqd : d < 2 * (d / 2 + 1) := by omega
  have hqm : d / 2 + 1 ≤ Nat.floor P.m := by have := C'.hq; omega
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht.1
  have hraw := regFieldDiff_modeBounds P C' heps hepsMax t htI j
  let K := multiIndexLeDeg d (d / 2 + 1)
  let I := multiIndexLeDeg d (d / 2 + 2)
  let A := FunctionSpaces.heatMomentConst d 0 * (eps + eps') *
    Csup d (d / 2 + 1) 0 0 0 * K.card * d
  let B := (eps ^ (pmidOf q0 d - q0) + eps' ^ (pmidOf q0 d - q0)) *
    Csup d (d / 2 + 1) 0 0 (pmidOf q0 d)
  have htop : ∑ alpha ∈ I, sobolevNormQ q0
        (mixedCoeffUncurry (S'.a t alpha)) ≤ M := by
    calc
      _ ≤ ∑ alpha ∈ I, gevreyNormB P t (mixedCoeffUncurry (S'.a t alpha)) :=
        Finset.sum_le_sum fun alpha ha => sobolevNormQ_le_gevreyNormB P t
          C'.hq0.2.le (C'.hfinTop t htI alpha (by dsimp [I] at ha; rw [mem_multiIndexLeDeg] at ha ⊢; omega))
      _ ≤ M := by simpa only [I] using C'.henerTop t ht
  have hmid : ∑ alpha ∈ K, sobolevNormQ (pmidOf q0 d)
        (mixedCoeffUncurry (S'.a t alpha)) ≤ M := by
    calc
      _ ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ (pmidOf q0 d) (mixedCoeffUncurry (S'.a t alpha)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro alpha ha
          dsimp [K] at ha
          rw [mem_multiIndexLeDeg] at ha ⊢
          omega
        · intro alpha _ _
          exact sobolevNormQ_nonneg _ _
      _ ≤ M := C'.hboundMid t ht
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (FunctionSpaces.heatMomentConst_pos d 0).le
            (add_nonneg heps.le C'.heps.le))
          (Csup_pos d (d / 2 + 1) hqd 0 0 0).le)
        (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have hB0 : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg
      (add_nonneg (Real.rpow_nonneg heps.le _) (Real.rpow_nonneg C'.heps.le _))
      (Csup_pos d (d / 2 + 1) hqd 0 0 (pmidOf q0 d)).le
  have hR : A * Real.sqrt (I.card : ℝ) *
          (∑ alpha ∈ I, sobolevNormQ q0 (mixedCoeffUncurry (S'.a t alpha))) +
        B * Real.sqrt (K.card : ℝ) *
          (∑ alpha ∈ K, sobolevNormQ (pmidOf q0 d)
            (mixedCoeffUncurry (S'.a t alpha)))
      ≤ (A * Real.sqrt (I.card : ℝ) + B * Real.sqrt (K.card : ℝ)) * M := by
    calc
      _ ≤ A * Real.sqrt (I.card : ℝ) * M + B * Real.sqrt (K.card : ℝ) * M :=
        add_le_add
          (mul_le_mul_of_nonneg_left htop (mul_nonneg hA0 (Real.sqrt_nonneg _)))
          (mul_le_mul_of_nonneg_left hmid (mul_nonneg hB0 (Real.sqrt_nonneg _)))
      _ = _ := by ring
  have hC0 : 0 ≤ C_W * 2 ^ (gamma / 2) :=
    mul_nonneg C'.hCW.le (Real.rpow_nonneg (by norm_num) _)
  refine ⟨hraw.1, hraw.2.1.trans ?_, hraw.2.2.1, hraw.2.2.2.trans ?_⟩
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hC0)
      (latticeBracketConst_pos (by linarith [C'.hq0.lt_of_dim])).le |>.trans_eq ?_
    simp only [regFieldDiffAmp, A, B, I, K]
    ring
  · refine (mul_le_mul_of_nonneg_left hR hC0).trans_eq ?_
    simp only [regFieldDiffAmp, A, B, I, K]
    ring

/-- Ordinary regularized-field mode bounds when the cutoff scale is not the scale indexing the
profile solution.  Positivity of the requested cutoff is enough; the profile licences come from
`RegClass` and are independent of that choice. -/
theorem reg_fieldModeBounds_at (P : LDParameters d) {eps eps' : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S' : RegProfileSolution P eps' W}
    (C' : RegClass P eps' W q0 T M C_W gamma N S') (heps : 0 < eps)
    (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) (j : Fin d) :
    Summable (fun k : LatticeVec d => ‖fieldCoeff eps W (S'.a t 0) t k j‖)
      ∧ (∑' k : LatticeVec d, ‖fieldCoeff eps W (S'.a t 0) t k j‖)
          ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma
            * xlowNorm P q0 (fun alpha => mixedCoeffUncurry (S'.a t alpha))
      ∧ Summable (fun k : LatticeVec d =>
          (latticeBracket k ^ q0 * ‖fieldCoeff eps W (S'.a t 0) t k j‖) ^ 2)
      ∧ Real.sqrt (∑' k : LatticeVec d,
          (latticeBracket k ^ q0 * ‖fieldCoeff eps W (S'.a t 0) t k j‖) ^ 2)
          ≤ fieldL2Const d (Nat.floor P.m) q0 C_W gamma
            * xlowNorm P q0 (fun alpha => mixedCoeffUncurry (S'.a t alpha)) := by
  have hL2 : ∀ k : LatticeVec d, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight q0 0 0 k eta * ‖S'.a t alpha k eta‖) ^ 2) := by
    intro k alpha halpha
    simpa only [sobolevGevreyWeight_zero_zero] using
      C'.hL2Top_descend t ht (q0_lt_pmidOf q0 d).le k (by
        rw [mem_multiIndexLeDeg] at halpha ⊢
        omega)
  have hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (S'.a t alpha)) ≠ ⊤ :=
    fun alpha halpha => weightedCoeffSq_ne_top_of_exponent_le
      (q0_lt_pmidOf q0 d).le _ (C'.hfin t ht alpha halpha).1
  have h1 := fieldCoeff_l1_le_xlowNorm P C'.hq C'.hq0 C'.hCW C'.hgam W C'.hW
    (S'.a t) (fun alpha halpha => S'.hvel t alpha halpha) (C'.hS3 t ht)
    hL2 hfin heps (C'.hint_zero_at heps t ht) t j
  have h2 := fieldCoeff_l2_weighted_le_xlowNorm P C'.hq C'.hq0 C'.hCW C'.hgam W C'.hW
    (S'.a t) (fun alpha halpha => S'.hvel t alpha halpha) (C'.hS3 t ht)
    hL2 hfin heps (C'.hint_zero_at heps t ht) t j
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- The `X_low` norm does not see the shift: `xlowNormLo` reads the moment budget one below the
parameter set's own, which at `Limit.extraMomentParameters P` is `P`'s. -/
private theorem xlowNormLo_extraMomentParameters (P : LDParameters d) (q : ℝ)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    xlowNormLo (extraMomentParameters P) q a = xlowNorm P q a := by
  simp only [xlowNormLo, xlowNorm, floor_extraMomentParameters, Nat.add_sub_cancel]

/-- The full-range heat-regularizer difference estimate obtained from one additional velocity
moment.  Compared with `Jeps_sub_xlowLo_le`, only the three data hypotheses involving the finite
moment range are widened: the derivative input reaches `floor P.m`, while Gevrey finiteness and
the uniform energy sum reach `floor P.m + 1`.  The conclusion, dimensional threshold, and modulus
are all stated for the original `P`. -/
theorem Jeps_sub_xlow_le_of_extra_moment (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0) (hq : d < 2 * Nat.floor P.m)
    {eps eps' eps1 t M : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps')
    (h1 : eps ≤ eps1) (h1' : eps' ≤ eps1) (heps1 : eps1 ≤ 1) (ht : 0 ≤ t)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily b)
    (hreg : ∀ k : LatticeVec d,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b 0 k))
    (hmem : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∀ (j : Fin d) (k : LatticeVec d), MemLp
        (fun eta : EuclideanSpace ℝ (Fin d) =>
          sobolevWeight q0 k eta * ‖b (alpha + Pi.single j 1) k eta‖) 2 volume)
    (hint : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
        Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
          (thetaepsHeat eps (eta - xi) : ℂ) * b alpha k xi) volume)
    (hint' : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
        Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
          (thetaepsHeat eps' (eta - xi) : ℂ) * b alpha k xi) volume)
    (hfin : ∀ beta ∈ multiIndexLeDeg d (Nat.floor P.m + 1),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b beta)) ≠ ⊤)
    (hM : ∑ beta ∈ multiIndexLeDeg d (Nat.floor P.m + 1),
      gevreyNormB P t (mixedCoeffUncurry (b beta)) ≤ M) :
    xlowNorm P q0 (fun alpha => mixedCoeffUncurry (fun k eta =>
      Jeps eps (b alpha) k eta - Jeps eps' (b alpha) k eta))
      ≤ 2 * jRate d P q0 * jModulus P q0 (max eps eps') * M := by
  let Ptop := extraMomentParameters P
  have hq0top : q0Admissible Ptop q0 := hq0
  have hqtop : d < 2 * Nat.floor Ptop.m := extraMomentParameters_two_mul_floor_lt P hq
  have hmemtop : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor Ptop.m - 1),
      ∀ (j : Fin d) (k : LatticeVec d), MemLp
        (fun eta : EuclideanSpace ℝ (Fin d) =>
          sobolevWeight q0 k eta * ‖b (alpha + Pi.single j 1) k eta‖) 2 volume := by
    simpa only [Ptop, floor_extraMomentParameters, Nat.add_sub_cancel] using hmem
  have hfinTop : ∀ beta ∈ multiIndexLeDeg d (Nat.floor Ptop.m),
      weightedCoeffSq (sobolevGevreyWeight (Ptop.sigma + 1) (lam Ptop t) Ptop.s)
        (mixedCoeffUncurry (b beta)) ≠ ⊤ := by
    simpa only [Ptop, floor_extraMomentParameters, extraMomentParameters_sigma,
      lam_extraMomentParameters, extraMomentParameters_s] using hfin
  have hMTop : ∑ beta ∈ multiIndexLeDeg d (Nat.floor Ptop.m),
      gevreyNormB Ptop t (mixedCoeffUncurry (b beta)) ≤ M := by
    simpa only [Ptop, floor_extraMomentParameters, gevreyNormB, extraMomentParameters_sigma,
      lam_extraMomentParameters, extraMomentParameters_s] using hM
  have h := Jeps_sub_xlowLo_le Ptop hq0top hqtop heps heps'
    h1 h1' heps1 ht b hvel hreg hmemtop
    (by simpa only [Ptop, floor_extraMomentParameters, Nat.add_sub_cancel] using hint)
    (by simpa only [Ptop, floor_extraMomentParameters, Nat.add_sub_cancel] using hint')
    hfinTop hMTop
  simpa only [Ptop, xlowNormLo_extraMomentParameters, jRate, jModulus, nuOf,
    extraMomentParameters_sigma] using h

/-- The field difference across two regularization scales is the bare field of the corresponding
`J^flat` trace difference.  Unlike `fieldCoeff_sub_fun`, no Bochner-integral splitting hypotheses
are needed here: each regularized field is first rewritten by the definitional bare-field bridge,
and subtraction is then taken only at the bare trace. -/
theorem fieldCoeff_sub_eps_eq_bareFieldCoeff_Jeps_sub
    (eps eps' : ℝ) (W : LatticeVec d → ℂ) (a : MixedCoeffField d d) (t : ℝ) :
    fieldCoeff eps W a t - fieldCoeff eps' W a t
      = bareFieldCoeff W (Jeps eps a - Jeps eps' a) t := by
  rw [fieldCoeff_eq_bareFieldCoeff, fieldCoeff_eq_bareFieldCoeff,
    bareFieldCoeff_sub_fun]

/-! ## Gevrey reserve for the cross-scale streaming term -/

/-- The nonnegative surplus polynomial order left after the `B`-side Gevrey weight pays for
`D_t(S_eps-S_eps')`: the streaming symbol costs one bracket and the Gaussian difference costs
two. -/
noncomputable def sepsDtReserveOrder (P : LDParameters d) (q0 : ℝ) : ℝ :=
  max (q0 + 2 - P.sigma) 0

/-- The sharp constant which absorbs `sepsDtReserveOrder` brackets into the fixed positive
Gevrey radius `P.lamInf`. -/
noncomputable def sepsDtReserveConst (P : LDParameters d) (q0 : ℝ) : ℝ :=
  (sepsDtReserveOrder P q0 / P.s / P.lamInf) ^ (sepsDtReserveOrder P q0 / P.s)
    * Real.exp (-(sepsDtReserveOrder P q0 / P.s))

theorem sepsDtReserveConst_nonneg (P : LDParameters d) (q0 : ℝ) :
    0 ≤ sepsDtReserveConst P q0 := by
  have hp : 0 ≤ sepsDtReserveOrder P q0 := by
    rw [sepsDtReserveOrder]
    exact le_max_right _ _
  have hs : 0 < P.s := by linarith [P.hs_lo]
  have hlam : 0 < P.lamInf := lamInf_pos P
  rw [sepsDtReserveConst]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

/-- **Gevrey reserve pays for the cross-scale streaming symbol at every Sobolev order.**

The mean-value estimate for the two Gaussian symbols contributes two brackets, and `D_t`
contributes one.  Any excess of `q0 + 3` over the `B`-weight's polynomial order `sigma + 1` is
absorbed by the fixed radius `lamInf`; `lamInf_lt_lam` then upgrades the exponential to the live
radius.  Consequently no hypothesis `q0 < sigma` is needed.  The constant is independent of
`t`, `eps`, and `eps'`; all scale dependence is the quadratic modulus `max eps eps' ^ 2`. -/
theorem sobolevWeight_mul_norm_dtSymbol_mul_abs_sepsSymbol_sub_le_gevrey
    (P : LDParameters d) (q0 t : ℝ) {eps eps' : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps') (j : Fin d)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    sobolevWeight q0 k eta * ‖Nonlinear.dtSymbol t k eta j‖
        * |sepsSymbol eps k eta - sepsSymbol eps' k eta|
      ≤ (1 + |t|) * max eps eps' ^ 2 * sepsDtReserveConst P q0
          * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta := by
  let X := mixedBracket k eta
  let p := sepsDtReserveOrder P q0
  let A := sepsDtReserveConst P q0
  have hX1 : (1 : ℝ) ≤ X := one_le_mixedBracket k eta
  have hX0 : 0 ≤ X := le_trans zero_le_one hX1
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hp0 : 0 ≤ p := by
    dsimp [p, sepsDtReserveOrder]
    exact le_max_right _ _
  have hs : 0 < P.s := by linarith [P.hs_lo]
  have hlam : 0 < P.lamInf := lamInf_pos P
  have hlamle : P.lamInf ≤ lam P t := (lamInf_lt_lam P t).le
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact sepsDtReserveConst_nonneg P q0
  have hemax : 0 < max eps eps' := lt_of_lt_of_le heps (le_max_left _ _)
  have hepsq : |eps ^ 2 - eps' ^ 2| ≤ max eps eps' ^ 2 := by
    have h1 : eps ≤ max eps eps' := le_max_left _ _
    have h2 : eps' ≤ max eps eps' := le_max_right _ _
    rw [abs_le]
    constructor <;> nlinarith [heps.le, heps'.le]
  have hpowOrder : q0 + 3 ≤ P.sigma + 1 + p := by
    dsimp [p, sepsDtReserveOrder]
    have := le_max_left (q0 + 2 - P.sigma) 0
    linarith
  have hpow : X ^ (q0 + 3) ≤ X ^ (P.sigma + 1 + p) :=
    Real.rpow_le_rpow_of_exponent_le hX1 hpowOrder
  have hsharp : X ^ p * Real.exp (-(P.lamInf * X ^ P.s)) ≤ A := by
    dsimp [A, sepsDtReserveConst]
    exact Analysis.rpow_mul_exp_neg_rpow_le hp0 hlam hs hX0
  have habsInf : X ^ p ≤ A * Real.exp (P.lamInf * X ^ P.s) := by
    calc
      X ^ p = (X ^ p * Real.exp (-(P.lamInf * X ^ P.s)))
          * Real.exp (P.lamInf * X ^ P.s) := by
            rw [mul_assoc, ← Real.exp_add]
            simp
      _ ≤ A * Real.exp (P.lamInf * X ^ P.s) :=
        mul_le_mul_of_nonneg_right hsharp (Real.exp_pos _).le
  have hexp : Real.exp (P.lamInf * X ^ P.s) ≤ Real.exp (lam P t * X ^ P.s) := by
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hlamle (Real.rpow_nonneg hX0 _))
  have habs : X ^ p ≤ A * Real.exp (lam P t * X ^ P.s) :=
    habsInf.trans (mul_le_mul_of_nonneg_left hexp hA0)
  have hgev : X ^ (q0 + 3)
      ≤ A * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta := by
    calc
      X ^ (q0 + 3) ≤ X ^ (P.sigma + 1 + p) := hpow
      _ = X ^ (P.sigma + 1) * X ^ p := by rw [Real.rpow_add hXpos]
      _ ≤ X ^ (P.sigma + 1) * (A * Real.exp (lam P t * X ^ P.s)) :=
        mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg hX0 _)
      _ = A * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta := by
        rw [sobolevGevreyWeight]
        ring
  have hdt := norm_dtSymbol_le t k eta j
  have hdiff := abs_sepsSymbol_sub_le eps eps' k eta
  have houter0 : 0 ≤ sobolevWeight q0 k eta * ((1 + |t|) * X) :=
    mul_nonneg (sobolevWeight_pos q0 k eta).le
      (mul_nonneg (by positivity) hX0)
  have hpowid : X ^ q0 * X * X ^ 2 = X ^ (q0 + 3) := by
    rw [← Real.rpow_add_one hXpos.ne' q0, ← Real.rpow_natCast X 2,
      ← Real.rpow_add hXpos]
    congr 1
    ring
  have hraw : sobolevWeight q0 k eta * ‖Nonlinear.dtSymbol t k eta j‖
        * |sepsSymbol eps k eta - sepsSymbol eps' k eta|
      ≤ (1 + |t|) * max eps eps' ^ 2 * X ^ (q0 + 3) := by
    calc
      sobolevWeight q0 k eta * ‖Nonlinear.dtSymbol t k eta j‖
          * |sepsSymbol eps k eta - sepsSymbol eps' k eta|
        ≤ sobolevWeight q0 k eta * ((1 + |t|) * X)
            * (|eps ^ 2 - eps' ^ 2| * X ^ 2) := by
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left hdt (sobolevWeight_pos q0 k eta).le)
                hdiff (abs_nonneg _) houter0
      _ ≤ sobolevWeight q0 k eta * ((1 + |t|) * X)
            * (max eps eps' ^ 2 * X ^ 2) := by
              gcongr
      _ = (1 + |t|) * max eps eps' ^ 2 * X ^ (q0 + 3) := by
              change X ^ q0 * ((1 + |t|) * X) * (max eps eps' ^ 2 * X ^ 2)
                = (1 + |t|) * max eps eps' ^ 2 * X ^ (q0 + 3)
              rw [← hpowid]
              ring
  have hcoef : 0 ≤ (1 + |t|) * max eps eps' ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  calc
    _ ≤ (1 + |t|) * max eps eps' ^ 2 * X ^ (q0 + 3) := hraw
    _ ≤ (1 + |t|) * max eps eps' ^ 2
        * (A * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta) :=
      mul_le_mul_of_nonneg_left hgev hcoef
    _ = (1 + |t|) * max eps eps' ^ 2 * sepsDtReserveConst P q0
        * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta := by
      dsimp [A]
      ring

/-- The norm-level form of the Gevrey-reserve estimate.  It includes finiteness of the output,
which downstream shear estimates require in addition to the numerical bound. -/
theorem sobolevNormQ_dtMul_Seps_sub_le_gevrey
    (P : LDParameters d) (q0 t : ℝ) {eps eps' : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps') (g : MixedCoeffField d d) (j : Fin d)
    (hfin : weightedCoeffSq
      (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry g) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (dtMul t (Seps eps g - Seps eps' g) j)) ≠ ⊤
      ∧ sobolevNormQ q0
          (mixedCoeffUncurry (dtMul t (Seps eps g - Seps eps' g) j))
        ≤ ((1 + |t|) * max eps eps' ^ 2 * sepsDtReserveConst P q0)
            * gevreyNormB P t (mixedCoeffUncurry g) := by
  let C := (1 + |t|) * max eps eps' ^ 2 * sepsDtReserveConst P q0
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (sepsDtReserveConst_nonneg P q0)
  have htransfer : weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (dtMul t (Seps eps g - Seps eps' g) j))
      ≤ weightedCoeffSq
          (fun k eta => C
            * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta)
          (mixedCoeffUncurry g) := by
    refine weightedCoeffSq_le_of_weight_norm_le
      (fun k eta => (sobolevWeight_pos q0 k eta).le)
      (fun k eta => mul_nonneg hC0
        (sobolevGevreyWeight_pos (P.sigma + 1) (lam P t) P.s k eta).le)
      (fun k eta => ?_)
    have hfield : ‖mixedCoeffUncurry
          (dtMul t (Seps eps g - Seps eps' g) j) (k, eta)‖
        = ‖Nonlinear.dtSymbol t k eta j‖
            * |sepsSymbol eps k eta - sepsSymbol eps' k eta| * ‖g k eta‖ := by
      simp only [mixedCoeffUncurry_apply, dtMul_apply, Pi.sub_apply, Seps_apply]
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      ring
    rw [hfield]
    simp only [mixedCoeffUncurry_apply]
    calc
      sobolevWeight q0 k eta
          * (‖Nonlinear.dtSymbol t k eta j‖
            * |sepsSymbol eps k eta - sepsSymbol eps' k eta| * ‖g k eta‖)
        = (sobolevWeight q0 k eta * ‖Nonlinear.dtSymbol t k eta j‖
            * |sepsSymbol eps k eta - sepsSymbol eps' k eta|) * ‖g k eta‖ := by ring
      _ ≤ (C * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta) * ‖g k eta‖ :=
        mul_le_mul_of_nonneg_right
          (sobolevWeight_mul_norm_dtSymbol_mul_abs_sepsSymbol_sub_le_gevrey
            P q0 t heps heps' j k eta)
          (norm_nonneg _)
  have hmajorant : weightedCoeffSq
        (fun k eta => C
          * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta)
        (mixedCoeffUncurry g) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_
      (weightedCoeffSq_le_of_le_mul hC0 (fun _ _ => le_rfl) (mixedCoeffUncurry g))
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfin
  have houtfin : weightedCoeffSq (sobolevWeight q0)
      (mixedCoeffUncurry (dtMul t (Seps eps g - Seps eps' g) j)) ≠ ⊤ :=
    ne_top_of_le_ne_top hmajorant htransfer
  refine ⟨houtfin, ?_⟩
  calc
    sobolevNormQ q0 (mixedCoeffUncurry (dtMul t (Seps eps g - Seps eps' g) j))
      ≤ Real.sqrt (weightedCoeffSq
          (fun k eta => C
            * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta)
          (mixedCoeffUncurry g)).toReal := by
        rw [sobolevNormQ_def]
        exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hmajorant htransfer)
    _ ≤ C * gevreyNormB P t (mixedCoeffUncurry g) :=
      coeffNorm_const_mul_gevrey P t hC0 _ hfin
    _ = ((1 + |t|) * max eps eps' ^ 2 * sepsDtReserveConst P q0)
          * gevreyNormB P t (mixedCoeffUncurry g) := by rfl

/-- The `X_low` form, for one streaming component.  This is the exact shape supplied by the
existing `RegClass.hfin` and `RegClass.hener` fields; no additional moment range is involved. -/
theorem xlowNorm_dtMul_Seps_sub_le_gevrey
    (P : LDParameters d) (q0 t : ℝ) {eps eps' M : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps')
    (b : (Fin d → ℕ) → MixedCoeffField d d) (j : Fin d)
    (hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b alpha)) ≠ ⊤)
    (hM : ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (b alpha)) ≤ M) :
    xlowNorm P q0 (fun alpha => mixedCoeffUncurry
        (dtMul t (Seps eps (b alpha) - Seps eps' (b alpha)) j))
      ≤ ((1 + |t|) * max eps eps' ^ 2 * sepsDtReserveConst P q0) * M := by
  let C := (1 + |t|) * max eps eps' ^ 2 * sepsDtReserveConst P q0
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (sepsDtReserveConst_nonneg P q0)
  rw [xlowNorm_def]
  calc
    ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q0 (mixedCoeffUncurry
          (dtMul t (Seps eps (b alpha) - Seps eps' (b alpha)) j))
      ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          C * gevreyNormB P t (mixedCoeffUncurry (b alpha)) := by
        exact Finset.sum_le_sum fun alpha halpha =>
          (sobolevNormQ_dtMul_Seps_sub_le_gevrey
            P q0 t heps heps' (b alpha) j (hfin alpha halpha)).2
    _ = C * ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t (mixedCoeffUncurry (b alpha)) := by
        rw [Finset.mul_sum]
    _ ≤ C * M := mul_le_mul_of_nonneg_left hM hC0
    _ = ((1 + |t|) * max eps eps' ^ 2 * sepsDtReserveConst P q0) * M := by rfl

/-- Horizon-uniform version of `xlowNorm_dtMul_Seps_sub_le_gevrey`.  Its constant depends on the
horizon only through `1 + T`, and its two-scale modulus is exactly `max eps eps' ^ 2`. -/
theorem xlowNorm_dtMul_Seps_sub_le_gevrey_Icc
    (P : LDParameters d) (q0 : ℝ) {T eps eps' t M : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps') (ht : t ∈ Set.Icc (0 : ℝ) T)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (j : Fin d)
    (hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b alpha)) ≠ ⊤)
    (hM : ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (b alpha)) ≤ M) :
    xlowNorm P q0 (fun alpha => mixedCoeffUncurry
        (dtMul t (Seps eps (b alpha) - Seps eps' (b alpha)) j))
      ≤ ((1 + T) * max eps eps' ^ 2 * sepsDtReserveConst P q0) * M := by
  have hbase := xlowNorm_dtMul_Seps_sub_le_gevrey
    P q0 t heps heps' b j hfin hM
  have hsum0 : 0 ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (b alpha)) :=
    Finset.sum_nonneg fun _ _ => gevreyNormB_nonneg _ _ _
  have hM0 : 0 ≤ M := hsum0.trans hM
  have htcoeff : (1 + |t|) * max eps eps' ^ 2 * sepsDtReserveConst P q0
      ≤ (1 + T) * max eps eps' ^ 2 * sepsDtReserveConst P q0 := by
    rw [abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [ht.2]) (sq_nonneg _))
      (sepsDtReserveConst_nonneg P q0)
  exact hbase.trans (mul_le_mul_of_nonneg_right htcoeff hM0)

/-- All streaming components, summed in the form used by `shearDot`.  The finite vector sum costs
exactly `d`; the scale modulus and the horizon-uniform constant are unchanged. -/
theorem sum_xlowNorm_dtMul_Seps_sub_le_gevrey_Icc
    (P : LDParameters d) (q0 : ℝ) {T eps eps' t M : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps') (ht : t ∈ Set.Icc (0 : ℝ) T)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b alpha)) ≠ ⊤)
    (hM : ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (b alpha)) ≤ M) :
    ∑ j : Fin d, xlowNorm P q0 (fun alpha => mixedCoeffUncurry
        (dtMul t (Seps eps (b alpha) - Seps eps' (b alpha)) j))
      ≤ (d : ℝ) * (((1 + T) * max eps eps' ^ 2 * sepsDtReserveConst P q0) * M) := by
  calc
    ∑ j : Fin d, xlowNorm P q0 (fun alpha => mixedCoeffUncurry
        (dtMul t (Seps eps (b alpha) - Seps eps' (b alpha)) j))
      ≤ ∑ _j : Fin d,
          ((1 + T) * max eps eps' ^ 2 * sepsDtReserveConst P q0) * M :=
        Finset.sum_le_sum fun j _ =>
          xlowNorm_dtMul_Seps_sub_le_gevrey_Icc
            P q0 heps heps' ht b j hfin hM
    _ = (d : ℝ) * (((1 + T) * max eps eps' ^ 2 * sepsDtReserveConst P q0) * M) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The bare inner transport -/

/-- The Sobolev bound for the inner family which occurs before the outer `sepsMoment` in the
regularized transport.  The corresponding calculation was previously local to
`xlowNorm_regTransportRemainder_le`; this public form is what the cross-scale remainder needs.
The datum is charged at `q0 + 1`, exactly once, by `dtMoment`. -/
theorem xlowNorm_shearDot_dtMoment_sepsMoment_le (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0) {eps t M A B : ℝ} (heps : 0 < eps) (ht : 0 ≤ t)
    (E : LatticeVec d → Fin d → ℂ)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hE1 : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hE2 : ∀ j : Fin d,
      Summable fun l : LatticeVec d => (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
    (hmeas : ∀ alpha : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b alpha)) (coeffMeasure d d))
    (hmeasfib : ∀ (alpha : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (b alpha k) volume)
    (hfin1 : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1))
        (mixedCoeffUncurry (b alpha)) ≠ ⊤)
    (hbound : xlowNorm P (q0 + 1)
      (fun alpha => mixedCoeffUncurry (b alpha)) ≤ M)
    (hsum : ∀ u : Fin d → MixedCoeffField d d, ShearSummable t E u)
    (hB0 : 0 ≤ B)
    (hA : ∀ j : Fin d, (∑' l : LatticeVec d, ‖E l j‖) ≤ A)
    (hB : ∀ j : Fin d,
      Real.sqrt (∑' l : LatticeVec d,
        (latticeBracket l ^ q0 * ‖E l j‖) ^ 2) ≤ B)
    (hM0 : 0 ≤ M) :
    xlowNorm P q0 (fun alpha => mixedCoeffUncurry
        (shearDot t E (dtMoment t (sepsMoment eps b) alpha)))
      ≤ peetreConst q0
          * (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
          * ((1 + t) * uniqMomentCount d P
            * (((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
              * Nonlinear.GammaConst d (Nat.floor P.m) * M)) := by
  classical
  let c : (Fin d → ℕ) → MixedCoeffField d d := sepsMoment eps b
  let K : ℝ := ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
    * Nonlinear.GammaConst d (Nat.floor P.m)
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _)
    (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le
  have hcmeas : ∀ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (c alpha)) (coeffMeasure d d) :=
    fun alpha => aestronglyMeasurable_sepsMoment eps b alpha hmeas
  have hcfib : ∀ alpha k, AEStronglyMeasurable (c alpha k) volume :=
    fun alpha k => aestronglyMeasurable_sepsMoment_fibre eps b alpha k
      (fun beta => hmeasfib beta k)
  have hcfin1 : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1))
        (mixedCoeffUncurry (c alpha)) ≠ ⊤ := by
    intro alpha halpha
    exact (sobolevNormQ_sepsMoment_le heps (q0 + 1) b alpha hmeas
      (fun gamma _ => hfin1 _ (Nonlinear.mem_multiIndexLeDeg_sub gamma halpha))).1
  have hcbound : xlowNorm P (q0 + 1)
      (fun alpha => mixedCoeffUncurry (c alpha)) ≤ K * M := by
    exact le_trans (xlowNorm_sepsMoment_le P heps (q0 + 1) b hmeas hfin1)
      (mul_le_mul_of_nonneg_left hbound hK0)
  have hKM0 : 0 ≤ K * M := mul_nonneg hK0 hM0
  have hudfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (dtMoment t c alpha j)) ≠ ⊤ := by
    intro alpha halpha j
    have hsub : alpha - Pi.single j 1 ∈ multiIndexLeDeg d (Nat.floor P.m) :=
      Nonlinear.mem_multiIndexLeDeg_sub _ halpha
    have hcfin0 := weightedCoeffSq_ne_top_of_exponent_le (by linarith)
      (mixedCoeffUncurry (c (alpha - Pi.single j 1))) (hcfin1 _ hsub)
    exact (sobolevNormQ_dtMoment_le q0 t c alpha j (hcmeas alpha)
      (hcmeas _) (hcfin1 alpha halpha) hcfin0).1
  have hudmeas : ∀ alpha j k,
      AEStronglyMeasurable (dtMoment t c alpha j k) volume :=
    fun alpha j k => aestronglyMeasurable_dtMoment_fibre t c alpha j k
      (hcfib alpha k) (hcfib _ k)
  have hdt := sum_sobolevNormQ_dtMoment_le P ht c hcmeas hcfin1 hcbound hKM0
  have hshear := xlowNorm_shearDot_le_of_field_bounds P hq0 ht E
    (fun alpha => dtMoment t c alpha) hE1 hE2 hudmeas hudfin
    (fun alpha halpha => hsum (dtMoment t c alpha)) hB0 hA hB
  refine le_trans hshear ?_
  exact mul_le_mul_of_nonneg_left hdt (mul_nonneg (peetreConst_nonneg q0) (by
    have hA0 : 0 ≤ A := le_trans (tsum_nonneg fun _ => norm_nonneg _)
      (hA (Classical.choice (Fin.pos_iff_nonempty.mp P.hd)))
    have hz0 : 0 ≤ (Real.sqrt 2 * jbr t) ^ q0 :=
      Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (jbr_pos t).le) _
    have hl0 : 0 ≤ latticeBracketConst d q0 :=
      (latticeBracketConst_pos (by linarith [hq0.lt_of_dim])).le
    exact add_nonneg hA0 (mul_nonneg (mul_nonneg hz0 hB0) hl0)))

/-- The valid general-order modulus for the full regularized remainder.

The first term is the one-moment-lower `J^flat` rate.  The second is forced at the top moment
order by `Seps_sub_xlow_le`.  In particular, replacing this definition by either the blueprint's
linear `max epsilon epsilon'` or by `jModulus` alone is not valid for arbitrary admissible `q0`. -/
noncomputable def regRemModulus (d : ℕ) (P : LDParameters d)
    (q0 eps eps' : ℝ) : ℝ :=
  jModulus P q0 (max eps eps') + varpi d P q0 eps eps' + max eps eps' ^ 2

theorem regRemModulus_pos (d : ℕ) {P : LDParameters d} {q0 eps eps' : ℝ}
    (hq0 : q0Admissible P q0) (heps : 0 < eps) (_heps' : 0 < eps') :
    0 < regRemModulus d P q0 eps eps' := by
  rw [regRemModulus]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg
      (jModulus_pos hq0 (lt_of_lt_of_le heps (le_max_left eps eps')))
      (varpi_nonneg d P heps))
    (sq_nonneg _)

end

end Limit

end LandauDamping
