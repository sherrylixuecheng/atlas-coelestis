import LandauDamping.Gevrey.Density.Reaction.Main
import LandauDamping.Gevrey.Density.Reaction.Remainder.ColPtwise
import LandauDamping.Limit.GlobalData.PtwiseDensity

/-!
# The reaction term, **pointwise in time** — `lem:Ptwise`'s item 4

`Density.Nb_THL_le` (`thm:P12-main`) is the `L²`-in-time reaction estimate

    N_b[T_HL](T) ≤ (C⁽⁰⁾ + εC⁽¹⁾)·N_b[ρ̂](T)·Ener_ε(T) .

BMM's pointwise density bound (`lem:Ptwise`, `ineq:rhoPtReac`) needs the same estimate at **one
fixed time**, at the cost of one power of `⟨t⟩`.  This module proves it:

    ‖A·T̂_HL(t)‖²_{ℓ²_k} ≤ ⟨t⟩·((C⁽⁰⁾ + εC⁽¹⁾)·N_b[ρ̂](T)·Ener_ε(T))² ,   t ∈ (0,T] ,

`Limit.rhoPtSq_THL_le` — the exact pointwise analogue of `thm:P12-main`, squared (because
`Limit.rhoPtSq` is a squared `ℓ²_k` mass while `N_b` is a norm) and with the source's single
`⟨t⟩` loss.  The constants are the same two existentials, bound outside every piece of data.

## What changes, and what does not

Steps 1, 2, 4 and 5 of `thm:P12-main` are reused **verbatim**: the pointwise-in-`(t,k)` majorant
`Density.THL_majorant_le`, the factoring of the `w`-integral (`Density.lintegral_wfactor`), the two
heat integrals, and `Density.Phiinfty_le_Ener`.  Only Step 3 changes, and that is the whole content
of this port: where `thm:P12-main` integrates the carrier majorant over `t` and applies the
`L²`-in-time Schur test `SchurTest.lintegral_TKbarE_sq_le`, this proof evaluates it at the fixed
`t` and applies `SchurTest.tsum_TKbarE_sq_le`, whose second factor is the **pointwise-in-time**
column mass supplied by `Echo.exists_colBoundPt_SchC` and `Density.exists_colBoundPt_RemK`.

The `⟨t⟩` enters in exactly one place: the reaction kernel's pointwise column mass is `C·⟨t⟩`
(`Echo.exists_colBoundPt_Sch`, BMM `lem:ptwiseTimeResponse`).  The remainder kernel's is a
constant, and is padded to `C·⟨t⟩` only so that one factor covers both.

The `ℓ²_k` triangle inequality of Step 3 is replaced by the cruder `(a+b)² ≤ 4(a²+b²)`
(`Limit.enn_add_sq_le`); the resulting `4` is absorbed into the two existential constants, so the
statement's shape is unaffected.  Minkowski would give `2` instead and buy nothing here.

## Interval and regime

`t ∈ (0,T]`, `0 < ε ≤ 1`, `0 < T`.  Standing parameter hypotheses `hd`, `hq`, `hathr` and the P11
regularity bundle are `Density.Nb_THL_le`'s, verbatim.  Both constants depend only on
`(d, P, C_W')`.

## Source

BMM arXiv:1311.2870 `lem:Ptwise` item `ineq:rhoPtReac` (`:1843-1850`), whose two inputs are the row
mass (landed) and `lem:ptwiseTimeResponse` (now landed too); register entry
`_formalization/deferrals.yaml#MATH-R6R7-ptwise-column`.

## Main theorems

* `Limit.enn_add_sq_le` — `(a+b)² ≤ 4(a²+b²)` on `[0,∞]`.
* `Limit.rhoPtSq_le_tsum_sq` — the fixed-time carrier bridge (`Density.Nb_le_lintegral_nu_sq`'s
  pointwise twin).
* `Limit.rhoPtSq_THL_le` — `thm:P12-main`, pointwise in time.
* `Limit.hreac_of_bounds` — its conclusion in `Limit.ptwise_density_bound`'s own `hreac` shape,
  given the two bootstrap inputs `N_b[ρ̂](T) ≤ B·ε₀` and `Ener_ε(T) ≤ E`.
-/

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open PeriodicBox
open scoped ENNReal

namespace LandauDamping

namespace Limit

variable {d : ℕ}

/-! ## Two elementary steps -/

/-- `(a+b)² ≤ 4(a²+b²)` on `[0,∞]`.  Route: `a + b ≤ 2·max a b` and `max a b ^ 2 ≤ a² + b²`, both
by cases on `a ≤ b`.  (Minkowski would give the constant `2`; the `4` is absorbed into an
existential constant downstream, so the sharper form buys nothing.) -/
theorem enn_add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  rcases le_total a b with h | h
  · have h1 : a + b ≤ 2 * b := by
      rw [two_mul]
      exact add_le_add h le_rfl
    calc (a + b) ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left' h1 2
      _ = 4 * b ^ 2 := by ring
      _ ≤ 4 * (a ^ 2 + b ^ 2) := by gcongr; exact le_add_self
  · have h1 : a + b ≤ 2 * a := by
      rw [two_mul]
      exact add_le_add le_rfl h
    calc (a + b) ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left' h1 2
      _ = 4 * a ^ 2 := by ring
      _ ≤ 4 * (a ^ 2 + b ^ 2) := by gcongr; exact le_self_add

/-- **The fixed-time carrier bridge** — `Density.Nb_le_lintegral_nu_sq`'s pointwise twin.  A
pointwise majorant of the weighted density coefficient at time `t` bounds `rhoPtSq` by that
function's squared `ℓ²_k` mass on the same time slice.  No integration, hence no measurability
hypothesis. -/
theorem rhoPtSq_le_tsum_sq (P : LDParameters d) {t : ℝ} (u : ℝ → LatticeVec d → ℂ)
    {F : SchurTest.X d → ℝ≥0∞}
    (h : ∀ k : SchurTest.Lat d,
      ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k.1) * ‖u t k.1‖ₑ ≤ F (t, k)) :
    rhoPtSq P u t ≤ ∑' k : SchurTest.Lat d, F (t, k) ^ 2 := by
  refine ENNReal.tsum_le_tsum fun k => ?_
  have hv : ENNReal.ofReal (Volterra.Resolvent.wAbs P u k.1 t)
      = ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k.1) * ‖u t k.1‖ₑ := by
    rw [Volterra.Resolvent.wAbs_def, ← ofReal_norm_eq_enorm,
      ← ENNReal.ofReal_mul (Volterra.Resolvent.jbr_rpow_mul_streamSymbolA_pos P t k.1).le]
  have hsq : ENNReal.ofReal (Volterra.Resolvent.wAbs P u k.1 t ^ 2)
      = (ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k.1) * ‖u t k.1‖ₑ) ^ 2 := by
    rw [← hv, ← ENNReal.ofReal_pow (Volterra.Resolvent.wAbs_nonneg _ _ _ _)]
  rw [hsq]
  exact pow_le_pow_left' (h k) 2

/-! ## `thm:P12-main`, pointwise in time -/

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in
/-- **`thm:P12-main` at a fixed time** — BMM `lem:Ptwise`'s reaction item `ineq:rhoPtReac`.

`‖A·T̂_HL(t)‖²_{ℓ²_k} ≤ ⟨t⟩·((C⁽⁰⁾ + εC⁽¹⁾)·N_b[ρ̂](T)·Ener_ε(T))²` for every `t ∈ (0,T]`.

Term for term this is `Density.Nb_THL_le` with `N_b` replaced by its time slice, squared, and one
factor of `⟨t⟩` paid — the source's own linear-in-`t` loss.  The quantifier order is
`Density.Nb_THL_le`'s and carries the same content: `C⁽⁰⁾` and `C⁽¹⁾` are functions of
`(d, P, C_W')` alone, independent of `ε ∈ (0,1]`, of `T`, of `t`, of `ρ̂`, of `A`, of `Ŵ` beyond
`C_W'`, and of `r`.

The proof reuses `Density.THL_majorant_le` and the `w`-integral bookkeeping of `thm:P12-main`
unchanged, and differs only in Step 3: `SchurTest.tsum_TKbarE_sq_le` (row mass × **pointwise**
column mass at the fixed `t`) in place of `SchurTest.lintegral_TKbarE_sq_le`.  The two pointwise
column masses are `Echo.exists_colBoundPt_SchC` (which carries the `⟨t⟩`) and
`Density.exists_colBoundPt_RemK` (which does not). -/
theorem rhoPtSq_THL_le (P : LDParameters d) (hd : 0 < d) (hq : d < 2 * Nat.floor P.m)
    (hathr : P.a < (3 * P.s - 1) / 2) (C_W' : ℝ) :
    ∃ C0 C1 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      ∀ (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
        (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
        (r : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ),
        (∀ l : LatticeVec d, l ≠ 0 → latticeNorm l ^ 2 * ‖W l‖ ≤ C_W') →
        (∀ (k' : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)), ‖r k' xi‖ ≤ 1) →
      ∀ T : ℝ, 0 < T →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, IsVelocityMomentFamily (A tau)) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ k' : LatticeVec d,
          S3RegX (Nat.floor P.m) (fun ζ : Geometry.X d =>
            ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k' (xToEuclidean ζ) : ℝ) : ℂ)
              * A tau 0 k' (xToEuclidean ζ))) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ (k' : LatticeVec d),
          ∀ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m), Integrable
            (fun ξ : EuclideanSpace ℝ (Fin d) =>
              (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k' ξ * ‖A tau α k' ξ‖) ^ 2)) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
          weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
            (mixedCoeffUncurry (A tau α)) ≠ ⊤) →
        BddAbove ((fun t' => ∑ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t' (mixedCoeffUncurry (A t' α))) '' Set.Icc 0 T) →
        (∀ l : LatticeVec d, Measurable fun tau : ℝ => rho tau l) →
        ∀ t ∈ Set.Ioc (0 : ℝ) T,
        rhoPtSq P (Density.THL P eps W rho (fun tau => A tau 0) r) t
          ≤ ENNReal.ofReal (jbr t)
              * ((ENNReal.ofReal C0 + ENNReal.ofReal (eps * C1))
                  * Volterra.Resolvent.Nb P T rho
                  * ENNReal.ofReal
                      (Ener_eps P (fun t' α => mixedCoeffUncurry (A t' α)) T)) ^ 2 := by
  classical
  -- parameter facts (`rem:P12-ledger`), verbatim from `Nb_THL_le`
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hs1lt : P.s < 1 := Density.s_lt_one P
  have hsle1 : P.s ≤ 1 := s_le_one P
  have hs2 : P.s < 2 := Density.s_lt_two P
  have has : P.a < P.s := by linarith
  have hs13 : (1 : ℝ) / 3 < P.s := by linarith [P.ha_lo]
  have hth0 : (0 : ℝ) < Density.thetazero P.s := Density.thetazero_pos P.s
  have hth1 : Density.thetazero P.s ≤ 1 := Density.thetazero_le_one hs0.le
  have hcs0 : (0 : ℝ) < Density.cstar P.s := Density.cstar_pos hs0 hs1lt
  have hlam00 : (0 : ℝ) ≤ lam P 0 := Density.lam_zero_nonneg P
  have hmus0 : (0 : ℝ) ≤ (1 + Density.cstar P.s + Density.thetazero P.s) * lam P 0 :=
    mul_nonneg (by linarith) hlam00
  have hsig0 : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  -- Step 3's four Schur masses: two rows (landed) and two **pointwise** columns (new)
  obtain ⟨AS, hAS0, hASrow⟩ := Echo.exists_rowBound_SchC
    (P.scaleRadius (Density.thetazero_pos P.s) (Density.thetazero_le_one (s_pos P).le)) hd
    (div_pos hcs0 hth0) hs13 hsle1 (by rw [scaleRadius_a]; exact hathr)
  obtain ⟨BS, hBS0, hBScol⟩ := Echo.exists_colBoundPt_SchC
    (P.scaleRadius (Density.thetazero_pos P.s) (Density.thetazero_le_one (s_pos P).le))
    (div_pos hcs0 hth0) hs0 hsle1
  obtain ⟨AR, hAR0, hARrow⟩ := Density.exists_rowBound_RemK P hd has
  obtain ⟨BR, hBR0, hBRcol⟩ := Density.exists_colBoundPt_RemK P (s := P.s) (c := Density.cstar P.s)
    (theta := Density.thetazero P.s) hcs0 hs0 hsle1 hth0.le
  -- the four named constants of `thm:P12-main`
  set Cabs : ℝ := |2 ^ (P.sigma / 2) * (3 / 2 : ℝ) ^ P.sigma * C_W'| with hCabs
  have hCabs0 : (0 : ℝ) ≤ Cabs := abs_nonneg _
  set Csupv : ℝ := Csup d (Nat.floor P.m) (lam P 0) P.s (P.sigma + 1) with hCsupv
  have hCsupv0 : (0 : ℝ) ≤ Csupv := (Csup_pos d (Nat.floor P.m) hq _ _ _).le
  set Gam : ℝ :=
    GammaStar d P.sigma ((1 + Density.cstar P.s + Density.thetazero P.s) * lam P 0) P.s
    with hGamd
  have hGam0 : (0 : ℝ) ≤ Gam := (GammaStar_pos hsig0 hmus0 hs0 hs2).le
  set Gam1 : ℝ :=
    GammaStarMoment d 1 P.sigma
      ((1 + Density.cstar P.s + Density.thetazero P.s) * lam P 0) P.s
    with hGam1d
  have hGam10 : (0 : ℝ) ≤ Gam1 := by
    rw [hGam1d, GammaStarMoment]
    exact integral_nonneg fun y => gaussMomentIntegrand_nonneg 1 _ _ _ y
  refine ⟨2 * (Cabs * Csupv * Gam) * Real.sqrt (AS * BS),
    2 * (Cabs * Csupv * Gam1) * Real.sqrt (AR * BR),
    by positivity, by positivity, ?_⟩
  intro eps heps0 heps1 W rho A r hW hr T hT hvel hreg hL2 hfin hbddE hrho t ht
  obtain ⟨ht0, htT⟩ := ht
  have hjt1 : (1 : ℝ) ≤ jbr t := one_le_jbr t
  have hjt0 : (0 : ℝ) ≤ jbr t := by linarith
  have hPhi : Density.Phiinfty P A T
      ≤ ENNReal.ofReal (Csupv * Ener_eps P (fun t' α => mixedCoeffUncurry (A t' α)) T) := by
    rw [hCsupv]
    exact Density.Phiinfty_le_Ener P hq A hvel hreg hL2 hfin hbddE
  set Ener : ℝ := Ener_eps P (fun t' α => mixedCoeffUncurry (A t' α)) T with hEnerd
  have hEner0 : (0 : ℝ) ≤ Ener := Ener_eps_nonneg P _ T
  -- the two kernels, the density, and the two Schur images (all as in `thm:P12-main`)
  set KS : ℝ → ℝ → SchurTest.Lat d → SchurTest.Lat d → ℝ :=
    Echo.SchC (P.scaleRadius (Density.thetazero_pos P.s)
        (Density.thetazero_le_one (s_pos P).le)) P.s
      (Density.cstar P.s / Density.thetazero P.s) with hKS
  set KR : ℝ → ℝ → SchurTest.Lat d → SchurTest.Lat d → ℝ :=
    Density.RemK P P.s (Density.cstar P.s) (Density.thetazero P.s) with hKR
  set G : SchurTest.X d → ℝ≥0∞ := Density.varrhoT P rho T with hG
  have hGmeas : Measurable G := by rw [hG]; exact Density.measurable_varrhoT P hrho
  set SS : SchurTest.X d → ℝ≥0∞ := SchurTest.TKbarE KS G with hSS
  set RR : SchurTest.X d → ℝ≥0∞ := SchurTest.TKbarE KR G with hRR
  set Wb : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (thetaepsHeat eps w
      * Real.exp ((1 + Density.cstar P.s + Density.thetazero P.s) * lam P 0 * jbr w ^ P.s)
      * jbr w ^ P.sigma) with hWb
  have hWbmeas : Measurable Wb := by rw [hWb]; exact Density.measurable_wblockHL P eps
  -- Step 1 + Step 2 + Step 4: the carrier majorant at the fixed `t`
  have hfac : ∀ S0 R0 : ℝ≥0∞,
      (∫⁻ w : EuclideanSpace ℝ (Fin d), Wb w * (S0 + ENNReal.ofReal ‖w‖ * R0))
        = (∫⁻ w : EuclideanSpace ℝ (Fin d), Wb w) * S0
          + (∫⁻ w : EuclideanSpace ℝ (Fin d), Wb w * ENNReal.ofReal ‖w‖) * R0 :=
    fun S0 R0 => Density.lintegral_wfactor Wb hWbmeas S0 R0
  have hI0 : (∫⁻ w : EuclideanSpace ℝ (Fin d), Wb w) ≤ ENNReal.ofReal Gam := by
    rw [hGamd]
    simp only [hWb]
    exact Density.lintegral_thetaepsHeat_gevrey_le heps0 heps1 hsig0 hmus0 hs0 hs2
  have hI1 : (∫⁻ w : EuclideanSpace ℝ (Fin d), Wb w * ENNReal.ofReal ‖w‖)
      ≤ ENNReal.ofReal (eps * Gam1) := by
    rw [hGam1d]
    simp only [hWb]
    exact Density.lintegral_thetaepsHeat_moment_le heps0 heps1 hsig0 hmus0 hs0 hs2
  set cE : ℝ≥0∞ := ENNReal.ofReal Cabs * ENNReal.ofReal (Csupv * Ener) with hcE
  have hptw : ∀ kk : SchurTest.Lat d,
      ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t kk.1)
          * ‖Density.THL P eps W rho (fun tau => A tau 0) r t kk.1‖ₑ
        ≤ cE * (ENNReal.ofReal Gam * SS (t, kk)
            + ENNReal.ofReal (eps * Gam1) * RR (t, kk)) := by
    intro kk
    have hmaj := Density.THL_majorant_le P hd hq hathr heps0 heps1 W rho A r hW hr hvel hreg
      hL2 hfin hbddE hrho (⟨ht0, htT⟩ : t ∈ Set.Ioc (0 : ℝ) T) kk.2
    simp only [← hSS, ← hRR, ← hKS, ← hKR, ← hG] at hmaj
    refine le_trans hmaj ?_
    rw [hfac (SS (t, kk)) (RR (t, kk)), hcE]
    gcongr
    · rw [hCabs]
      exact le_abs_self _
  -- Step 3, the one step that changes: the **fixed-time** Schur test
  have hGsq : (∫⁻ q, G q ^ 2 ∂(SchurTest.ν d)) = Volterra.Resolvent.Nb P T rho ^ 2 := by
    have h := Density.lintegral_varrhoT_sq (T := T) P rho hrho
    rw [hG, ← h, ← FieldTrace.enn_rpow_two, ← ENNReal.rpow_mul]
    norm_num
  set NB : ℝ≥0∞ := Volterra.Resolvent.Nb P T rho with hNB
  have hS : (∑' k : SchurTest.Lat d, SS (t, k) ^ 2)
      ≤ ENNReal.ofReal (AS * (BS * jbr t)) * NB ^ 2 := by
    have h := SchurTest.tsum_TKbarE_sq_le (K := KS) (G := G) (A := AS) (B := BS * jbr t) (t := t)
      (Echo.measurable_SchC _ _ _) hGmeas (fun k => hASrow t k) (hBScol t)
    rw [ENNReal.ofReal_mul hAS0, ← hGsq]
    exact h
  have hR : (∑' k : SchurTest.Lat d, RR (t, k) ^ 2)
      ≤ ENNReal.ofReal (AR * (BR * jbr t)) * NB ^ 2 := by
    have h := SchurTest.tsum_TKbarE_sq_le (K := KR) (G := G) (A := AR) (B := BR) (t := t)
      (Density.measurable_RemK _ _ _ _) hGmeas (fun k => hARrow t k) (hBRcol t)
    have hpad : ENNReal.ofReal AR * ENNReal.ofReal BR
        ≤ ENNReal.ofReal (AR * (BR * jbr t)) := by
      rw [← ENNReal.ofReal_mul hAR0]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [mul_nonneg (mul_nonneg hAR0 hBR0) (by linarith : (0 : ℝ) ≤ jbr t - 1)]
    rw [← hGsq]
    exact le_trans h (mul_le_mul' hpad le_rfl)
  -- the `l^2_k` split, with the crude constant `4`
  have hSSsum : (∑' k : SchurTest.Lat d, (ENNReal.ofReal Gam * SS (t, k)) ^ 2)
      = ENNReal.ofReal Gam ^ 2 * ∑' k : SchurTest.Lat d, SS (t, k) ^ 2 := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun k => mul_pow _ _ 2
  have hRRsum : (∑' k : SchurTest.Lat d, (ENNReal.ofReal (eps * Gam1) * RR (t, k)) ^ 2)
      = ENNReal.ofReal (eps * Gam1) ^ 2 * ∑' k : SchurTest.Lat d, RR (t, k) ^ 2 := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun k => mul_pow _ _ 2
  have hsplit : (∑' k : SchurTest.Lat d,
        (ENNReal.ofReal Gam * SS (t, k) + ENNReal.ofReal (eps * Gam1) * RR (t, k)) ^ 2)
      ≤ 4 * (ENNReal.ofReal Gam ^ 2 * (∑' k : SchurTest.Lat d, SS (t, k) ^ 2)
          + ENNReal.ofReal (eps * Gam1) ^ 2 * ∑' k : SchurTest.Lat d, RR (t, k) ^ 2) := by
    calc (∑' k : SchurTest.Lat d,
          (ENNReal.ofReal Gam * SS (t, k) + ENNReal.ofReal (eps * Gam1) * RR (t, k)) ^ 2)
        ≤ ∑' k : SchurTest.Lat d, 4 * ((ENNReal.ofReal Gam * SS (t, k)) ^ 2
            + (ENNReal.ofReal (eps * Gam1) * RR (t, k)) ^ 2) :=
          ENNReal.tsum_le_tsum fun k => enn_add_sq_le _ _
      _ = 4 * ∑' k : SchurTest.Lat d, ((ENNReal.ofReal Gam * SS (t, k)) ^ 2
            + (ENNReal.ofReal (eps * Gam1) * RR (t, k)) ^ 2) := ENNReal.tsum_mul_left
      _ = 4 * ((∑' k : SchurTest.Lat d, (ENNReal.ofReal Gam * SS (t, k)) ^ 2)
            + ∑' k : SchurTest.Lat d, (ENNReal.ofReal (eps * Gam1) * RR (t, k)) ^ 2) := by
          rw [ENNReal.tsum_add]
      _ = 4 * (ENNReal.ofReal Gam ^ 2 * (∑' k : SchurTest.Lat d, SS (t, k) ^ 2)
            + ENNReal.ofReal (eps * Gam1) ^ 2 * ∑' k : SchurTest.Lat d, RR (t, k) ^ 2) := by
          rw [hSSsum, hRRsum]
  -- the two existential constants, as reals
  set C0R : ℝ := 2 * (Cabs * Csupv * Gam) * Real.sqrt (AS * BS) with hC0R
  set C1R : ℝ := eps * (2 * (Cabs * Csupv * Gam1) * Real.sqrt (AR * BR)) with hC1R
  have hC0R0 : (0 : ℝ) ≤ C0R := by rw [hC0R]; positivity
  have hC1R0 : (0 : ℝ) ≤ C1R := by rw [hC1R]; positivity
  -- the real constant inequality behind the final regrouping
  have hASBS : (0 : ℝ) ≤ AS * BS := mul_nonneg hAS0 hBS0
  have hARBR : (0 : ℝ) ≤ AR * BR := mul_nonneg hAR0 hBR0
  have hreal : (Cabs * (Csupv * Ener)) ^ 2
        * (4 * (Gam ^ 2 * (AS * (BS * jbr t)) + (eps * Gam1) ^ 2 * (AR * (BR * jbr t))))
      ≤ jbr t * (C0R + C1R) ^ 2 * Ener ^ 2 := by
    have e1 : C0R ^ 2 = 4 * (Cabs * Csupv * Gam) ^ 2 * (AS * BS) := by
      rw [hC0R, mul_pow, Real.sq_sqrt hASBS]
      ring
    have e2 : C1R ^ 2 = 4 * (Cabs * Csupv * Gam1) ^ 2 * eps ^ 2 * (AR * BR) := by
      rw [hC1R, mul_pow, mul_pow, Real.sq_sqrt hARBR]
      ring
    have hEq : (Cabs * (Csupv * Ener)) ^ 2
          * (4 * (Gam ^ 2 * (AS * (BS * jbr t)) + (eps * Gam1) ^ 2 * (AR * (BR * jbr t))))
        = jbr t * (C0R ^ 2 + C1R ^ 2) * Ener ^ 2 := by
      rw [e1, e2]
      ring
    have hcross : (0 : ℝ) ≤ 2 * C0R * C1R := by positivity
    have hexp : jbr t * (C0R + C1R) ^ 2 * Ener ^ 2
        = jbr t * (C0R ^ 2 + C1R ^ 2) * Ener ^ 2
          + jbr t * (2 * C0R * C1R) * Ener ^ 2 := by ring
    rw [hEq, hexp]
    linarith [mul_nonneg (mul_nonneg hjt0 hcross) (sq_nonneg Ener)]
  -- the `ENNReal` regrouping, one `ENNReal.ofReal` step at a time
  have hnn1 : (0 : ℝ) ≤ Gam ^ 2 * (AS * (BS * jbr t)) := by positivity
  have hnn2 : (0 : ℝ) ≤ (eps * Gam1) ^ 2 * (AR * (BR * jbr t)) := by positivity
  have hx1 : ENNReal.ofReal Gam ^ 2 * ENNReal.ofReal (AS * (BS * jbr t))
      = ENNReal.ofReal (Gam ^ 2 * (AS * (BS * jbr t))) := by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Gam ^ 2), ENNReal.ofReal_pow hGam0]
  have hx2 : ENNReal.ofReal (eps * Gam1) ^ 2 * ENNReal.ofReal (AR * (BR * jbr t))
      = ENNReal.ofReal ((eps * Gam1) ^ 2 * (AR * (BR * jbr t))) := by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (eps * Gam1) ^ 2),
      ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ eps * Gam1)]
  have hfour : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
  have hcE2 : cE ^ 2 = ENNReal.ofReal ((Cabs * (Csupv * Ener)) ^ 2) := by
    rw [hcE, ← ENNReal.ofReal_mul hCabs0, ← ENNReal.ofReal_pow (by positivity)]
  have hconst : cE ^ 2 * (4 * (ENNReal.ofReal Gam ^ 2 * ENNReal.ofReal (AS * (BS * jbr t))
        + ENNReal.ofReal (eps * Gam1) ^ 2 * ENNReal.ofReal (AR * (BR * jbr t))))
      ≤ ENNReal.ofReal (jbr t) * (ENNReal.ofReal C0R + ENNReal.ofReal C1R) ^ 2
          * ENNReal.ofReal Ener ^ 2 := by
    rw [hx1, hx2, ← ENNReal.ofReal_add hnn1 hnn2, hfour,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), hcE2,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hC0R0 hC1R0, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow hEner0, ← ENNReal.ofReal_mul hjt0,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal
  calc rhoPtSq P (Density.THL P eps W rho (fun tau => A tau 0) r) t
      ≤ ∑' k : SchurTest.Lat d,
          (cE * (ENNReal.ofReal Gam * SS (t, k)
            + ENNReal.ofReal (eps * Gam1) * RR (t, k))) ^ 2 :=
        rhoPtSq_le_tsum_sq P _
          (F := fun q => cE * (ENNReal.ofReal Gam * SS q + ENNReal.ofReal (eps * Gam1) * RR q))
          hptw
    _ = cE ^ 2 * ∑' k : SchurTest.Lat d,
          (ENNReal.ofReal Gam * SS (t, k) + ENNReal.ofReal (eps * Gam1) * RR (t, k)) ^ 2 := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun k => mul_pow _ _ 2
    _ ≤ cE ^ 2 * (4 * (ENNReal.ofReal Gam ^ 2 * (∑' k : SchurTest.Lat d, SS (t, k) ^ 2)
          + ENNReal.ofReal (eps * Gam1) ^ 2 * ∑' k : SchurTest.Lat d, RR (t, k) ^ 2)) :=
        mul_le_mul' le_rfl hsplit
    _ ≤ cE ^ 2 * (4 * (ENNReal.ofReal Gam ^ 2
            * (ENNReal.ofReal (AS * (BS * jbr t)) * NB ^ 2)
          + ENNReal.ofReal (eps * Gam1) ^ 2
            * (ENNReal.ofReal (AR * (BR * jbr t)) * NB ^ 2))) := by
        gcongr
    _ = cE ^ 2 * (4 * (ENNReal.ofReal Gam ^ 2 * ENNReal.ofReal (AS * (BS * jbr t))
            + ENNReal.ofReal (eps * Gam1) ^ 2 * ENNReal.ofReal (AR * (BR * jbr t))))
          * NB ^ 2 := by ring
    _ ≤ ENNReal.ofReal (jbr t) * (ENNReal.ofReal C0R + ENNReal.ofReal C1R) ^ 2
          * ENNReal.ofReal Ener ^ 2 * NB ^ 2 := mul_le_mul' hconst le_rfl
    _ = ENNReal.ofReal (jbr t)
          * ((ENNReal.ofReal C0R + ENNReal.ofReal C1R) * NB * ENNReal.ofReal Ener) ^ 2 := by
        rw [mul_pow, mul_pow]
        ring

/-! ## The bridge to `ptwise_density_bound`'s `hreac` -/

/-- **`rhoPtSq_THL_le`'s conclusion, in `ptwise_density_bound`'s `hreac` shape.**

`Limit.ptwise_density_bound` asks its reaction hypothesis in the bootstrap's own vocabulary,
`rhoPtSq P THL t ≤ ENNReal.ofReal (K·⟨t⟩·ε₀²)`.  Given the two bootstrap inputs that the caller
always has — a density bound `N_b[ρ̂](T) ≤ B·ε₀` (`ctrl:Mid`, here `Rho_eps`) and an energy bound
`Ener_ε(T) ≤ E` — this lemma converts `rhoPtSq_THL_le`'s output into exactly that shape, with
`K = ((C⁽⁰⁾+C⁽¹⁾)·B·E)²`.

The `ε` of the two-constant form is collapsed here by `ε ≤ 1`, exactly as
`Density.assembly_flat_of_P12` collapses it in the `L²`-in-time route; the two-constant form is
kept upstream in `rhoPtSq_THL_le` so that the `ε → 0` reading survives there.

Purely arithmetic: no hypothesis on `t`, on the kernel, or on the solution beyond the two bounds. -/
theorem hreac_of_bounds {C0 C1 eps Brho Enr E eps0 t : ℝ}
    (hC00 : 0 ≤ C0) (hC10 : 0 ≤ C1) (heps1 : eps ≤ 1)
    (hBrho : 0 ≤ Brho) (hEnr : 0 ≤ Enr) (hEnrE : Enr ≤ E) (heps00 : 0 ≤ eps0)
    {NB : ℝ≥0∞} (hNB : NB ≤ ENNReal.ofReal (Brho * eps0)) :
    ENNReal.ofReal (jbr t)
        * ((ENNReal.ofReal C0 + ENNReal.ofReal (eps * C1)) * NB * ENNReal.ofReal Enr) ^ 2
      ≤ ENNReal.ofReal (((C0 + C1) * Brho * E) ^ 2 * jbr t * eps0 ^ 2) := by
  have hE0 : (0 : ℝ) ≤ E := le_trans hEnr hEnrE
  have hjt0 : (0 : ℝ) ≤ jbr t := (jbr_pos t).le
  -- the three factors, bounded one at a time
  have h1 : ENNReal.ofReal C0 + ENNReal.ofReal (eps * C1) ≤ ENNReal.ofReal (C0 + C1) := by
    rw [ENNReal.ofReal_add hC00 hC10]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by nlinarith))
  have h3 : ENNReal.ofReal Enr ≤ ENNReal.ofReal E := ENNReal.ofReal_le_ofReal hEnrE
  have hprod : (ENNReal.ofReal C0 + ENNReal.ofReal (eps * C1)) * NB * ENNReal.ofReal Enr
      ≤ ENNReal.ofReal ((C0 + C1) * (Brho * eps0) * E) := by
    refine le_trans (mul_le_mul' (mul_le_mul' h1 hNB) h3) (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (C0 + C1) * (Brho * eps0)),
      ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ C0 + C1)]
  calc ENNReal.ofReal (jbr t)
        * ((ENNReal.ofReal C0 + ENNReal.ofReal (eps * C1)) * NB * ENNReal.ofReal Enr) ^ 2
      ≤ ENNReal.ofReal (jbr t) * ENNReal.ofReal ((C0 + C1) * (Brho * eps0) * E) ^ 2 :=
        mul_le_mul' le_rfl (pow_le_pow_left' hprod 2)
    _ = ENNReal.ofReal (((C0 + C1) * Brho * E) ^ 2 * jbr t * eps0 ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hjt0]
        congr 1
        ring

end Limit

end LandauDamping
