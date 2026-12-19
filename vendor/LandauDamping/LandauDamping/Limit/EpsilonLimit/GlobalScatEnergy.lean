import LandauDamping.Limit.EpsilonLimit.GlobalScatCoeff

/-!
# R11 Part B — `eq:P15-limit-bounds`' energy half at the global carrier

`Limit.ScatteringData` asks the energy budget twice: `enerPointwise`, at one time, and
`enerBound`, as the running supremum `LandauDamping.Ener_eps` over `[0,T]`.  Both are supplied
here at `Limit.GlobalEquationFamily.scatCoeff`.

## Why the `L²` branch of the carrier is what makes this work

`EnergyBootstrap.enerFun` sums over `multiIndexLeDeg d ⌊P.m⌋` — the **full** retained range, fixed
by the parameter set and untouchable by any structure parameter of `Limit.ScatteringData`.  The
pointwise `ε`-limit is only known to exist on `|α| + q ≤ ⌊m⌋`, so an energy statement about it
alone is not available at the top `q` orders.  `scatCoeff` is `globalMoment` there, and
`gevreyNormB` sees only the almost-everywhere class, so the sum is the one
`Limit.EpsilonLimitSetup.limit_enerFun_le_card_mul` already bounds.

The cardinality factor is that landed theorem's own: it bounds each of the `#{|α| ≤ ⌊m⌋}` terms by
the `ε`-uniform bound on the whole sum, which is the non-sharp-constant convention this project
works under.

## Interval and regime

Every `t ≥ 0` for `enerPointwise`; every `T ≥ 0` for `enerBound`; `d < 2q`.

## Source

`cleanLD.tex` `eq:P15-limit-bounds`, energy half, at the `ε → 0` limit.

## Main results

* `Limit.GlobalEquationFamily.enerFun_globalMoment_le`
* `Limit.GlobalEquationFamily.enerFun_scatCoeff_le` — `Limit.ScatteringData.enerPointwise`
* `Limit.GlobalEquationFamily.Ener_eps_scatCoeff_le` — `Limit.ScatteringData.enerBound`
-/

namespace LandauDamping

namespace Limit

open CylinderFourier EnergyBootstrap FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

namespace GlobalEquationFamily

variable {P : LDParameters d}

/-- **The retained energy of the global `L²`-selected moment family, at one time.**

`Limit.EpsilonLimitSetup.limit_enerFun_le_card_mul` read at the covering horizon; the pinning
`hHS` is what makes the `ε`-uniform hypothesis a statement about the *given* family rather than
about whichever one the horizon happens to carry.

Interval and regime: every `t ≥ 0`.

Faithfulness: exact. -/
theorem enerFun_globalMoment_le (H : GlobalEquationFamily P)
    {W : LatticeVec d → ℂ} {S : ∀ eps : ℝ, RegProfileSolution P eps W}
    (hHS : ∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
      ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
    {BE : ℝ} (hBE : 0 ≤ BE)
    (hener : ∀ tau : ℝ, 0 ≤ tau → ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      enerFun P (fun s alpha => mixedCoeffUncurry ((S eps).a s alpha)) tau ≤ BE)
    {t : ℝ} (ht : 0 ≤ t) :
    enerFun P (fun s alpha => mixedCoeffUncurry (H.globalMoment s alpha)) t
      ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * BE := by
  classical
  set n : ℕ := Nat.ceil t + 1 with hn
  set D := (H.horizon n).toEpsilonLimitSetup with hD
  have htn : t ∈ Set.Icc (0 : ℝ) D.T := H.mem_Icc_horizonCeil ht
  have hbase := D.limit_enerFun_le_card_mul ⟨t, htn⟩ BE hBE (by
    filter_upwards [hener t ht] with eps h
    have hfun : (fun s alpha => mixedCoeffUncurry ((D.S eps).a s alpha))
        = fun (s : ℝ) (alpha : Fin d → ℕ) => mixedCoeffUncurry ((S eps).a s alpha) := by
      funext s alpha
      rw [hD, hHS n eps s alpha]
    rw [hfun]
    exact h)
  have hmom : ∀ alpha : Fin d → ℕ, H.globalMoment t alpha = D.limitMomentReal t alpha :=
    fun alpha => H.globalMoment_eq_horizon ht n htn alpha
  rw [enerFun]
  rw [enerFun] at hbase
  simpa only [hmom] using hbase

/-- **`Limit.ScatteringData.enerPointwise` at the scattering carrier.**

The carrier is almost everywhere the `L²`-selected moment at every index, and `gevreyNormB` sees
only the almost-everywhere class. -/
theorem enerFun_scatCoeff_le (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    {W : LatticeVec d → ℂ} {S : ∀ eps : ℝ, RegProfileSolution P eps W}
    (hHS : ∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
      ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
    {BE : ℝ} (hBE : 0 ≤ BE)
    (hener : ∀ tau : ℝ, 0 ≤ tau → ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      enerFun P (fun s alpha => mixedCoeffUncurry ((S eps).a s alpha)) tau ≤ BE)
    {t : ℝ} (ht : 0 ≤ t) :
    enerFun P (fun s alpha => mixedCoeffUncurry (H.scatCoeff q s alpha)) t
      ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * BE := by
  have hterm : ∀ alpha : Fin d → ℕ,
      gevreyNormB P t (mixedCoeffUncurry (H.scatCoeff q t alpha))
        = gevreyNormB P t (mixedCoeffUncurry (H.globalMoment t alpha)) := by
    intro alpha
    rw [gevreyNormB, gevreyNormB,
      weightedCoeffSq_congr_ae _ (H.scatCoeff_ae_eq_globalMoment hq ht alpha)]
  rw [enerFun]
  simp only [hterm]
  have h := H.enerFun_globalMoment_le hHS hBE hener ht
  rw [enerFun] at h
  exact h

/-- **`Limit.ScatteringData.enerBound` at the scattering carrier.**

`LandauDamping.Ener_eps` is the supremum of `EnergyBootstrap.enerFun` over `[0,T]`
(`LandauDamping.Ener_eps_eq_sSup_enerFun` is `rfl`), so the pointwise bound at every time of the
window is exactly what `Real.sSup_le` consumes — and the junk value `0` that Mathlib's real
supremum returns on an unbounded set is harmless here, since the set is bounded by the same
constant. -/
theorem Ener_eps_scatCoeff_le (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    {W : LatticeVec d → ℂ} {S : ∀ eps : ℝ, RegProfileSolution P eps W}
    (hHS : ∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
      ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
    {BE : ℝ} (hBE : 0 ≤ BE)
    (hener : ∀ tau : ℝ, 0 ≤ tau → ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      enerFun P (fun s alpha => mixedCoeffUncurry ((S eps).a s alpha)) tau ≤ BE)
    (T : ℝ) :
    Ener_eps P (fun s alpha => mixedCoeffUncurry (H.scatCoeff q s alpha)) T
      ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * BE := by
  rw [Ener_eps_eq_sSup_enerFun]
  refine Real.sSup_le ?_ (mul_nonneg (Nat.cast_nonneg _) hBE)
  rintro x ⟨tau, htau, rfl⟩
  exact H.enerFun_scatCoeff_le hq hHS hBE hener htau.1

end GlobalEquationFamily

end

end Limit

end LandauDamping
