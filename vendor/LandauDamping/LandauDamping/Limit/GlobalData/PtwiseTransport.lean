import LandauDamping.Base.SchurTestPtwise
import LandauDamping.Gevrey.Density.EasyBound
import LandauDamping.Limit.GlobalData.PtwiseReaction

/-!
# The transport/remainder term, **pointwise in time** — `lem:Ptwise`'s item 5

`Density.Nb_easy_le` (`thm:P11-easy`) is the `L²`-in-time transport estimate

    N_b[T_nl](T) ≤ C_nl·N_b[ρ̂](T)·Ener_ε(T) .

BMM's pointwise density bound (`lem:Ptwise`, items `ineq:rhoPtTrans` and `ineq:rhoPtRemainder`)
needs the same estimate at **one fixed time**.  `Limit.rhoPtSq_Tnl_le` proves it:

    ‖A·T̂_nl(t)‖²_{ℓ²_k} ≤ K·(N_b[ρ̂](T)·Ener_ε(T))² ,   t ∈ (0,T] ,

with `K` bound outside every piece of data.

## Why there is **no `⟨t⟩` loss** here either

`thm:P11-easy`'s two Schur factors are **`k`-diagonal** scalar time kernels, `N₁ = timeKernel1`
and `N₂ = tk2base` (the mode is a spectator, `SchurTest.diagKernel`).  For a diagonal kernel the
pointwise-in-time column mass collapses to the kernel value itself
(`SchurTest.colSumPt_diagKernel`), so the second Schur factor is the plain sup

    sup_τ N(t,τ) ,

and both kernels are bounded by a constant uniformly in `(t,τ)`: `N₁ ≤ 5^{b/2}` and `N₂ ≤ C_gap`,
since each carries `⟨τ⟩^{-ν}` with `ν > 1` (and `N₂` also `⟨t⟩^{-2} ≤ 1`).  Only the reaction
term's kernel, which is not diagonal and carries a `t − τ` factor, pays BMM's `⟨t⟩`.

Everything else in `thm:P11-easy`'s proof is reused unchanged: the pointwise-in-`(t,k)` majorant
`Density.ofReal_wAbs_Tnl_le`, the two `w`-integrals `Density.lintegral_wblock_le` and
`Density.lintegral_wblock_mul_jbr_le`, and the density norm
`Density.rpow_lintegral_easyDensity_le` fed by `Density.Phiflat_le_Ener`.  Only the Schur step
changes: `SchurTest.tsum_diagKernel_sq_le` at the fixed `t` in place of
`SchurTest.lintegral_diagKernel_sq_le`.  As in `Limit.rhoPtSq_THL_le`, the `ℓ²_k` triangle
inequality is replaced by `Limit.enn_add_sq_le`'s cruder `(a+b)² ≤ 4(a²+b²)`, the `4` being
absorbed into the existential constant.

## Interval and regime

`t ∈ (0,T]`, `0 < ε ≤ 1`, `0 < T` is not needed.  Hypotheses are `Density.Nb_easy_le`'s, with one
addition: `0 ≤ C_W` is assumed rather than derived, because the constant `K` is chosen before the
data `W` is introduced and `Density.zero_le_C_W` needs `W`.  That costs nothing at any call site —
`Density.zero_le_C_W P W hW` supplies it from the same `hW` the theorem already takes.

## Source

BMM arXiv:1311.2870 `lem:Ptwise`, items `ineq:rhoPtTrans` (`:1879`) and `ineq:rhoPtRemainder`
(`:1908`), which this repository's single `T_nl` covers together; register entry
`_formalization/deferrals.yaml#MATH-R6R7-ptwise-column`.

## Main theorems

* `Density.colBoundPtE_timeKernel1`, `Density.colBoundPtE_tk2base` — the two diagonal kernels'
  pointwise-in-time column masses, both constant.
* `Limit.rhoPtSq_Tnl_le` — `thm:P11-easy` at a fixed time.
* `Limit.htr_of_bounds` — its conclusion in `Limit.ptwise_density_bound`'s own `htr` shape.
-/

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open MultiIndex
open PeriodicBox
open scoped ENNReal

namespace LandauDamping

namespace Density

variable {d : ℕ}

/-- **`N₁`'s pointwise-in-time column mass.**  `timeKernel1 P t τ ≤ 5^{b/2}` for every `(t,τ)`:
on the support the kernel is `5^{b/2}⟨τ⟩^{-ν}` and `⟨τ⟩ ≥ 1` with `ν > 1 > 0`.  Constant — no
`⟨t⟩`, because the kernel is `k`-diagonal and carries no `t − τ` factor. -/
theorem colBoundPtE_timeKernel1 (P : LDParameters d) (t τ : ℝ) :
    ENNReal.ofReal (timeKernel1 P t τ) ≤ ENNReal.ofReal (5 ^ (P.b / 2)) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : (0 : ℝ) ≤ (5 : ℝ) ^ (P.b / 2) := Real.rpow_nonneg (by norm_num) _
  have hnu : (0 : ℝ) < nuP P := lt_trans zero_lt_one (one_lt_nuP P)
  have htau : jbr τ ^ (-(nuP P)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_jbr τ) (by linarith)
  have htau0 : (0 : ℝ) ≤ jbr τ ^ (-(nuP P)) := Real.rpow_nonneg (jbr_pos τ).le _
  rw [timeKernel1]
  split
  · nlinarith [mul_nonneg h5 (sub_nonneg.mpr htau)]
  · exact h5

/-- **`N₂`'s pointwise-in-time column mass.**  `tk2base P t τ ≤ C_gap` for every `(t,τ)`: on the
support the kernel is `C_gap⟨t⟩^{-2}⟨τ⟩^{-ν}` and both brackets are `≥ 1`.  Constant, as for
`N₁`. -/
theorem colBoundPtE_tk2base (P : LDParameters d) (has : P.a < P.s) (t τ : ℝ) :
    ENNReal.ofReal (tk2base P t τ) ≤ ENNReal.ofReal (Cgap P) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have hCg : (0 : ℝ) ≤ Cgap P := (Cgap_pos P has).le
  have hnu : (0 : ℝ) < nuP P := lt_trans zero_lt_one (one_lt_nuP P)
  have htau : jbr τ ^ (-(nuP P)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_jbr τ) (by linarith)
  have htau0 : (0 : ℝ) ≤ jbr τ ^ (-(nuP P)) := Real.rpow_nonneg (jbr_pos τ).le _
  have ht2 : jbr t ^ (-2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_jbr t) (by norm_num)
  have ht20 : (0 : ℝ) ≤ jbr t ^ (-2 : ℝ) := Real.rpow_nonneg (jbr_pos t).le _
  rw [tk2base]
  split
  · nlinarith [mul_nonneg (mul_nonneg hCg ht20) (sub_nonneg.mpr htau),
      mul_nonneg hCg (sub_nonneg.mpr ht2)]
  · exact hCg

end Density

namespace Limit

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in
/-- **`thm:P11-easy` at a fixed time** — BMM `lem:Ptwise`'s transport and remainder items.

`‖A·T̂_nl(t)‖²_{ℓ²_k} ≤ K·(N_b[ρ̂](T)·Ener_ε(T))²` for every `t ∈ (0,T]`, with `K` a function of
`(d, P, C_W)` alone: independent of `ε ∈ (0,1]`, of `T`, of `t`, of `ρ̂`, of the coefficient family
`A`, of `Ŵ` beyond its decay constant `C_W`, and of the outer regularizer `m`.

The squared, fixed-time counterpart of `Density.Nb_easy_le`, and — unlike the reaction term —
with **no `⟨t⟩` loss**: `thm:P11-easy`'s two Schur factors are `k`-diagonal scalar time kernels,
whose pointwise-in-time column mass is the kernel value itself, and both kernels are bounded by a
constant (`Density.colBoundPtE_timeKernel1`, `Density.colBoundPtE_tk2base`).

Only the Schur step differs from `Nb_easy_le`: `SchurTest.tsum_diagKernel_sq_le` at the fixed `t`
in place of `SchurTest.lintegral_diagKernel_sq_le`. -/
theorem rhoPtSq_Tnl_le (P : LDParameters d) (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    {C_W : ℝ} (hCW : 0 ≤ C_W) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      ∀ (T : ℝ) (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ),
        (∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W) →
      ∀ A : ℝ → (Fin d → ℕ) → MixedCoeffField d d,
        (∀ tau ∈ Set.Icc (0 : ℝ) T, IsVelocityMomentFamily (A tau)) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ k : LatticeVec d,
          S3RegX (Nat.floor P.m) (fun ζ : Geometry.X d =>
            ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
              * A tau 0 k (xToEuclidean ζ))) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ (k : LatticeVec d),
          ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
            (fun ξ : EuclideanSpace ℝ (Fin d) =>
              (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k ξ * ‖A tau α k ξ‖) ^ 2)) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
            (mixedCoeffUncurry (A tau α)) ≠ ⊤) →
        BddAbove ((fun t => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t (mixedCoeffUncurry (A t α))) '' Set.Icc 0 T) →
        (∀ l : LatticeVec d, Measurable fun tau : ℝ => rho tau l) →
        (∀ k : LatticeVec d,
          Measurable fun tau : ℝ => Density.Vsum P (fun t => A t 0) rho tau k) →
      ∀ (m : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ), (∀ k' xi, |m k' xi| ≤ 1) →
      ∀ Tnl : ℝ → LatticeVec d → ℂ,
        (∀ (t' : ℝ) (k' : LatticeVec d), Tnl t' k'
          = -∫ tau in Set.Ioc (0 : ℝ) t', ∫ xi : EuclideanSpace ℝ (Fin d),
              (thetaepsHeat eps (t' • latticeToEuclidean k' - xi) : ℂ)
                * ((m k' xi : ℝ) : ℂ)
                * ∑' l : {l : LatticeVec d // l ≠ 0},
                    Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ Density.HLregion k' l.1 tau p}
                        (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                      * Density.cdot ((Complex.I : ℂ)
                          • Density.cvec (xi - tau • latticeToEuclidean k'))
                          (fieldSymbol W (rho tau) l.1)
                      * ((sepsSymbol eps (k' - l.1)
                          (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                      * (fun t => A t 0) tau (k' - l.1) (xi - tau • latticeToEuclidean l.1)) →
      ∀ t ∈ Set.Ioc (0 : ℝ) T,
        rhoPtSq P Tnl t
          ≤ ENNReal.ofReal K
              * (Volterra.Resolvent.Nb P T rho
                  * ENNReal.ofReal
                      (Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T)) ^ 2 := by
  classical
  set q : ℕ := Nat.floor P.m with hqdef
  -- the eight constants, all bound outside every piece of data
  set cR : ℝ := Density.Cstar P C_W with hcR
  have hcR0 : (0 : ℝ) ≤ cR := Density.Cstar_nonneg P hCW
  set Gam1 : ℝ := GammaStar d P.sigma (lam P 0) P.s with hGam1
  set Gam2 : ℝ := GammaStar d (P.sigma + P.s * Density.alphaP11 P) (lam P 0) P.s with hGam2
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hs2 : P.s < 2 := Density.s_lt_two P
  have hsig0 : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  have hlam00 : (0 : ℝ) ≤ lam P 0 := Density.lam_zero_nonneg P
  have hGam10 : (0 : ℝ) ≤ Gam1 := (GammaStar_pos hsig0 hlam00 hs0 hs2).le
  have hGam20 : (0 : ℝ) ≤ Gam2 := by
    have hal : (0 : ℝ) < Density.alphaP11 P := Density.alphaP11_pos P has
    exact (GammaStar_pos (by positivity) hlam00 hs0 hs2).le
  set A1 : ℝ := 5 ^ (P.b / 2) * Density.cnu P with hA1
  set B1 : ℝ := 5 ^ (P.b / 2) with hB1
  set A2 : ℝ := Density.Cgap P * Density.cnu P with hA2
  set B2 : ℝ := Density.Cgap P with hB2
  have h50 : (0 : ℝ) ≤ (5 : ℝ) ^ (P.b / 2) := Real.rpow_nonneg (by norm_num) _
  have hcnu0 : (0 : ℝ) ≤ Density.cnu P := Density.cnu_nonneg P
  have hCgap0 : (0 : ℝ) ≤ Density.Cgap P := (Density.Cgap_pos P has).le
  have hA10 : (0 : ℝ) ≤ A1 := by rw [hA1]; positivity
  have hB10 : (0 : ℝ) ≤ B1 := by rw [hB1]; exact h50
  have hA20 : (0 : ℝ) ≤ A2 := by rw [hA2]; positivity
  have hB20 : (0 : ℝ) ≤ B2 := by rw [hB2]; exact hCgap0
  set LBC : ℝ := latticeBracketConst d (((d : ℝ) + 1) / 2) with hLBC
  have hLBC0 : (0 : ℝ) ≤ LBC :=
    (latticeBracketConst_pos (d := d) (by linarith : (d : ℝ) / 2 < ((d : ℝ) + 1) / 2)).le
  set Cs : ℝ := Csup d q (lam P 0) P.s (P.sigma + 1) with hCs
  have hCs0 : (0 : ℝ) ≤ Cs := (Csup_pos d q hq _ _ _).le
  refine ⟨4 * cR ^ 2 * (Gam1 ^ 2 * (A1 * B1) + Gam2 ^ 2 * (A2 * B2)) * (LBC * Cs) ^ 2,
    by positivity, ?_⟩
  intro eps heps0 heps1 T W rho hW A hvel hreg hL2 hfin hbddE hrho hV m hm Tnl hsplit t ht
  set a : ℝ → MixedCoeffField d d := fun t => A t 0 with hadef
  set Ener : ℝ := Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T with hEner
  have hEner0 : (0 : ℝ) ≤ Ener := Ener_eps_nonneg P _ T
  set Gd : SchurTest.X d → ℝ≥0∞ := Density.easyDensity P a rho T with hGd
  have hGdmeas : Measurable Gd := Density.measurable_easyDensity P a rho T hV
  set G1 : ℝ≥0∞ := ∫⁻ w : EuclideanSpace ℝ (Fin d), Density.wblock P eps w with hG1
  set G2 : ℝ≥0∞ := ∫⁻ w : EuclideanSpace ℝ (Fin d),
    Density.wblock P eps w * ENNReal.ofReal (jbr w ^ (P.s * Density.alphaP11 P)) with hG2
  have hG1le : G1 ≤ ENNReal.ofReal Gam1 := Density.lintegral_wblock_le P heps0 heps1
  have hG2le : G2 ≤ ENNReal.ofReal Gam2 := Density.lintegral_wblock_mul_jbr_le P has heps0 heps1
  set XA : SchurTest.X d → ℝ≥0∞ := fun p =>
    ∫⁻ tau in Set.Ici (0 : ℝ), ENNReal.ofReal (Density.timeKernel1 P p.1 tau) * Gd (tau, p.2)
    with hXA
  set XB : SchurTest.X d → ℝ≥0∞ := fun p =>
    ∫⁻ tau in Set.Ici (0 : ℝ), ENNReal.ofReal (Density.tk2base P p.1 tau) * Gd (tau, p.2)
    with hXB
  -- Step 1: the pointwise-in-`(t,k)` majorant, unchanged
  have hptw : ∀ k : SchurTest.Lat d,
      ENNReal.ofReal (Volterra.Resolvent.wAbs P Tnl k.1 t)
        ≤ ENNReal.ofReal cR * (G1 * XA (t, k) + G2 * XB (t, k)) := by
    intro k
    exact Density.ofReal_wAbs_Tnl_le P has heps0 W rho hW a m hm Tnl hsplit hV ht k
  -- Step 2: the fixed-time diagonal Schur test, twice
  have hSA : (∑' k : SchurTest.Lat d, XA (t, k) ^ 2)
      ≤ ENNReal.ofReal A1 * ENNReal.ofReal B1 * ∫⁻ p, Gd p ^ 2 ∂(SchurTest.ν d) :=
    SchurTest.tsum_diagKernel_sq_le (Density.measurable_uncurry_timeKernel1 P)
      (Density.rowBoundE_timeKernel1 P t) (Density.colBoundPtE_timeKernel1 P t) hGdmeas
  have hSB : (∑' k : SchurTest.Lat d, XB (t, k) ^ 2)
      ≤ ENNReal.ofReal A2 * ENNReal.ofReal B2 * ∫⁻ p, Gd p ^ 2 ∂(SchurTest.ν d) :=
    SchurTest.tsum_diagKernel_sq_le (Density.measurable_uncurry_tk2base P)
      (Density.rowBoundE_tk2base P has t) (Density.colBoundPtE_tk2base P has t) hGdmeas
  -- Step 3: the density's `L²(ν)` norm (item 20 + item 19), unchanged
  have hDle : (∫⁻ p, Gd p ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal LBC * ENNReal.ofReal (Cs * Ener) * Volterra.Resolvent.Nb P T rho := by
    refine Density.rpow_lintegral_easyDensity_le P a rho T (Cs * Ener) hrho hV fun tau htau => ?_
    have hmem : tau ∈ Set.Icc (0 : ℝ) T := ⟨htau.1.le, htau.2⟩
    have hPh := Density.Phiflat_le_Ener P hq hmem.1 hmem.2 A (hvel tau hmem) (hreg tau hmem)
      (hL2 tau hmem) (hfin tau hmem) hbddE
    rw [hadef, hCs, hEner]
    exact hPh
  have hGd2 : (∫⁻ p, Gd p ^ 2 ∂(SchurTest.ν d))
      ≤ (ENNReal.ofReal LBC * ENNReal.ofReal (Cs * Ener)
          * Volterra.Resolvent.Nb P T rho) ^ 2 := by
    have hid : (((∫⁻ p, Gd p ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)) ^ 2)
        = ∫⁻ p, Gd p ^ 2 ∂(SchurTest.ν d) := by
      rw [← FieldTrace.enn_rpow_two, ← ENNReal.rpow_mul]
      norm_num
    have h := pow_le_pow_left' hDle 2
    rwa [hid] at h
  -- assemble
  set NB : ℝ≥0∞ := Volterra.Resolvent.Nb P T rho with hNB
  set Q : ℝ≥0∞ := ENNReal.ofReal LBC * ENNReal.ofReal (Cs * Ener) * NB with hQ
  have hstep1 : rhoPtSq P Tnl t
      ≤ ∑' k : SchurTest.Lat d,
          (ENNReal.ofReal cR * (G1 * XA (t, k) + G2 * XB (t, k))) ^ 2 := by
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [ENNReal.ofReal_pow (Volterra.Resolvent.wAbs_nonneg P Tnl k.1 t)]
    exact pow_le_pow_left' (hptw k) 2
  have hstep2 : (∑' k : SchurTest.Lat d,
        (ENNReal.ofReal cR * (G1 * XA (t, k) + G2 * XB (t, k))) ^ 2)
      = ENNReal.ofReal cR ^ 2
          * ∑' k : SchurTest.Lat d, (G1 * XA (t, k) + G2 * XB (t, k)) ^ 2 := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun k => mul_pow _ _ 2
  have hAsum : (∑' k : SchurTest.Lat d, (G1 * XA (t, k)) ^ 2)
      = G1 ^ 2 * ∑' k : SchurTest.Lat d, XA (t, k) ^ 2 := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun k => mul_pow _ _ 2
  have hBsum : (∑' k : SchurTest.Lat d, (G2 * XB (t, k)) ^ 2)
      = G2 ^ 2 * ∑' k : SchurTest.Lat d, XB (t, k) ^ 2 := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun k => mul_pow _ _ 2
  have hstep3 : (∑' k : SchurTest.Lat d, (G1 * XA (t, k) + G2 * XB (t, k)) ^ 2)
      ≤ 4 * (G1 ^ 2 * (∑' k : SchurTest.Lat d, XA (t, k) ^ 2)
          + G2 ^ 2 * ∑' k : SchurTest.Lat d, XB (t, k) ^ 2) := by
    calc (∑' k : SchurTest.Lat d, (G1 * XA (t, k) + G2 * XB (t, k)) ^ 2)
        ≤ ∑' k : SchurTest.Lat d,
            4 * ((G1 * XA (t, k)) ^ 2 + (G2 * XB (t, k)) ^ 2) :=
          ENNReal.tsum_le_tsum fun k => enn_add_sq_le _ _
      _ = 4 * ∑' k : SchurTest.Lat d, ((G1 * XA (t, k)) ^ 2 + (G2 * XB (t, k)) ^ 2) :=
          ENNReal.tsum_mul_left
      _ = 4 * ((∑' k : SchurTest.Lat d, (G1 * XA (t, k)) ^ 2)
            + ∑' k : SchurTest.Lat d, (G2 * XB (t, k)) ^ 2) := by rw [ENNReal.tsum_add]
      _ = 4 * (G1 ^ 2 * (∑' k : SchurTest.Lat d, XA (t, k) ^ 2)
            + G2 ^ 2 * ∑' k : SchurTest.Lat d, XB (t, k) ^ 2) := by rw [hAsum, hBsum]
  -- the real constant, collected into a single `ENNReal.ofReal`
  have hconst : ENNReal.ofReal cR ^ 2
        * (4 * (ENNReal.ofReal Gam1 ^ 2 * (ENNReal.ofReal A1 * ENNReal.ofReal B1)
            + ENNReal.ofReal Gam2 ^ 2 * (ENNReal.ofReal A2 * ENNReal.ofReal B2)))
        * (ENNReal.ofReal LBC * ENNReal.ofReal Cs) ^ 2
      = ENNReal.ofReal (4 * cR ^ 2 * (Gam1 ^ 2 * (A1 * B1) + Gam2 ^ 2 * (A2 * B2))
          * (LBC * Cs) ^ 2) := by
    rw [← ENNReal.ofReal_mul hA10, ← ENNReal.ofReal_mul hA20,
      ← ENNReal.ofReal_pow hGam10, ← ENNReal.ofReal_pow hGam20,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Gam1 ^ 2),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Gam2 ^ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ← ENNReal.ofReal_pow hcR0,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ cR ^ 2),
      ← ENNReal.ofReal_mul hLBC0, ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ LBC * Cs),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hQsplit : Q ^ 2
      = (ENNReal.ofReal LBC * ENNReal.ofReal Cs) ^ 2 * (NB * ENNReal.ofReal Ener) ^ 2 := by
    rw [hQ, ENNReal.ofReal_mul hCs0]
    rw [mul_pow, mul_pow, mul_pow]
    ring
  calc rhoPtSq P Tnl t
      ≤ ∑' k : SchurTest.Lat d,
          (ENNReal.ofReal cR * (G1 * XA (t, k) + G2 * XB (t, k))) ^ 2 := hstep1
    _ = ENNReal.ofReal cR ^ 2
          * ∑' k : SchurTest.Lat d, (G1 * XA (t, k) + G2 * XB (t, k)) ^ 2 := hstep2
    _ ≤ ENNReal.ofReal cR ^ 2
          * (4 * (G1 ^ 2 * (∑' k : SchurTest.Lat d, XA (t, k) ^ 2)
              + G2 ^ 2 * ∑' k : SchurTest.Lat d, XB (t, k) ^ 2)) :=
        mul_le_mul' le_rfl hstep3
    _ ≤ ENNReal.ofReal cR ^ 2
          * (4 * (ENNReal.ofReal Gam1 ^ 2
                * (ENNReal.ofReal A1 * ENNReal.ofReal B1 * ∫⁻ p, Gd p ^ 2 ∂(SchurTest.ν d))
              + ENNReal.ofReal Gam2 ^ 2
                * (ENNReal.ofReal A2 * ENNReal.ofReal B2
                    * ∫⁻ p, Gd p ^ 2 ∂(SchurTest.ν d)))) := by
        gcongr
    _ ≤ ENNReal.ofReal cR ^ 2
          * (4 * (ENNReal.ofReal Gam1 ^ 2
                * (ENNReal.ofReal A1 * ENNReal.ofReal B1 * Q ^ 2)
              + ENNReal.ofReal Gam2 ^ 2
                * (ENNReal.ofReal A2 * ENNReal.ofReal B2 * Q ^ 2))) := by
        gcongr
    _ = ENNReal.ofReal cR ^ 2
          * (4 * (ENNReal.ofReal Gam1 ^ 2 * (ENNReal.ofReal A1 * ENNReal.ofReal B1)
              + ENNReal.ofReal Gam2 ^ 2 * (ENNReal.ofReal A2 * ENNReal.ofReal B2)))
          * ((ENNReal.ofReal LBC * ENNReal.ofReal Cs) ^ 2
              * (NB * ENNReal.ofReal Ener) ^ 2) := by
        rw [hQsplit]; ring
    _ = ENNReal.ofReal (4 * cR ^ 2 * (Gam1 ^ 2 * (A1 * B1) + Gam2 ^ 2 * (A2 * B2))
          * (LBC * Cs) ^ 2) * (NB * ENNReal.ofReal Ener) ^ 2 := by
        rw [← hconst]; ring

/-- **`rhoPtSq_Tnl_le`'s conclusion, in `ptwise_density_bound`'s `htr` shape.**  Given the two
bootstrap inputs `N_b[ρ̂](T) ≤ B·ε₀` and `Ener_ε(T) ≤ E`, the transport term satisfies
`rhoPtSq P T_nl t ≤ K_tr·⟨t⟩·ε₀²` with `K_tr = K·B²·E²`.  The `⟨t⟩` is free — it is only there
because `htr`'s shape carries one, and `⟨t⟩ ≥ 1` is all that is used. -/
theorem htr_of_bounds {K Brho Enr E eps0 t : ℝ} (hK : 0 ≤ K) (hBrho : 0 ≤ Brho)
    (hEnr : 0 ≤ Enr) (hEnrE : Enr ≤ E) (heps00 : 0 ≤ eps0)
    {NB : ℝ≥0∞} (hNB : NB ≤ ENNReal.ofReal (Brho * eps0)) :
    ENNReal.ofReal K * (NB * ENNReal.ofReal Enr) ^ 2
      ≤ ENNReal.ofReal (K * Brho ^ 2 * E ^ 2 * jbr t * eps0 ^ 2) := by
  have hE0 : (0 : ℝ) ≤ E := le_trans hEnr hEnrE
  have hjt1 : (1 : ℝ) ≤ jbr t := one_le_jbr t
  have hfac : NB * ENNReal.ofReal Enr ≤ ENNReal.ofReal (Brho * eps0 * E) := by
    refine le_trans (mul_le_mul' hNB (ENNReal.ofReal_le_ofReal hEnrE)) (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Brho * eps0)]
  calc ENNReal.ofReal K * (NB * ENNReal.ofReal Enr) ^ 2
      ≤ ENNReal.ofReal K * ENNReal.ofReal (Brho * eps0 * E) ^ 2 :=
        mul_le_mul' le_rfl (pow_le_pow_left' hfac 2)
    _ = ENNReal.ofReal (K * (Brho * eps0 * E) ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hK]
    _ ≤ ENNReal.ofReal (K * Brho ^ 2 * E ^ 2 * jbr t * eps0 ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hK (sq_nonneg Brho)) (sq_nonneg E))
          (sq_nonneg eps0), sub_nonneg.mpr hjt1]

end Limit

end LandauDamping
