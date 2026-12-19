import LandauDamping.Limit.EpsilonLimit.GlobalContinuity
import LandauDamping.Limit.RetainedIncrement.FieldLimit

/-!
# R10 item 12 — the retained Duhamel increment at the global carrier

`Limit.EpsilonLimitEquationSetup.retained_increment_le_envelope`
(`Limit/RetainedIncrement/FieldLimit.lean`) is flag F5's re-contracted statement at a fixed
horizon: the `X_scat` distance between two retained endpoints, bounded by the time integral of
the mode-sum field envelope `Limit.streamFieldEnvelope`.  It is character-for-character
`Limit.ScatteringData.duhamelIncrement`, restricted to one horizon.

Every positive time pair `0 ≤ t ≤ t'` sits inside the horizon `⌈t'⌉ + 1`, and on that horizon the
global carrier's objects *are* that horizon's own
(`Limit.GlobalEquationFamily.globalMoment_eq_horizon`,
`Limit.GlobalEquationFamily.globalCoeff_eq_limitCoeffRep`), so the estimate transports with no
horizon binder and with the constant chosen before `t, t'`.

## What is still carried, and why

Two hypotheses travel with the fixed-horizon statement and are **not** discharged here.

* `hs` — summability of the `σ`-weighted density trace at the *pointwise* Gevrey radius
  `lam P τ`.  This is exactly `Limit.ScatteringData.hstream`.  It does **not** follow from the
  landed `ε`-limit Gevrey bound `Limit.EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon`,
  whose radius is the horizon-uniform `lam P T ≤ lam P τ`: the product of that bound with
  `sobolevGevreyWeight P.sigma (lam P τ) P.s` is `⟨k,τk⟩^σ · exp((lam P τ − lam P T)⟨k,τk⟩^s)`,
  which grows.  Deriving it needs the retained *energy* bound plus the velocity-moment trace
  embedding, not the pointwise sup bound — see `MATH-R10-global-scatteringdata`.
* `henv` — integrability of the envelope on the window, which is the same fact in integrated
  form.

Both are `ScatteringData` fields in their own right, so carrying them here costs the eventual
bundle construction nothing: they are obligations it must discharge anyway.

## Interval and regime

`0 ≤ t ≤ t'`, every decay rate `0 ≤ g ≤ λ_∞`, the retained range `|α| ≤ N` with `N + 1 ≤ ⌊m⌋`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex
open EnergyBootstrap PeriodicBox PeriodicSynthesis Set

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

namespace GlobalEquationFamily

variable {P : LDParameters d}

/-- **R10 item 12 — `rem:P15-duhamel-standing` at the global carrier.**

The `X_scat` increment of the global retained moment family between any two forward times,
bounded by the time integral of the mode-sum field envelope of the *global* zeroth coefficient,
at a constant chosen before `t`, `t'` and the horizon.

Interval and regime: `0 ≤ t ≤ t'`; `0 ≤ g ≤ λ_∞`; `N + 1 ≤ ⌊m⌋` and `d < 2q`, `q ≤ ⌊m⌋`.

label: `rem:P15-duhamel-standing`

Faithfulness: **partial** exactly as the landed contracted coefficient-`L²` consequence — the
right-hand side is the mode-sum envelope of `Limit.streamFieldEnvelope`, not the source's
physical-space `W^{1,∞}` norm; the output range is the source's own retained range and is not
reduced. -/
theorem globalDuhamelIncrement (H : GlobalEquationFamily P) {q N : ℕ}
    (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m) (hN : N + 1 ≤ Nat.floor P.m)
    {BE g t t' : ℝ} (hBE : 0 ≤ BE)
    (hener : ∀ (n : ℕ) (eps : ℝ), 0 < eps →
      ∀ tau ∈ Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T,
        enerFun P (fun s alpha =>
          mixedCoeffUncurry (((H.horizon n).toEpsilonLimitSetup.S eps).a s alpha)) tau ≤ BE)
    (ht : 0 ≤ t) (htt : t ≤ t') (hg0 : 0 ≤ g) (hg : g ≤ P.lamInf)
    (hs : ∀ tau : ℝ, 0 ≤ tau →
      Summable fun k : LatticeVec d =>
        (sobolevGevreyWeight P.sigma (lam P tau) P.s k (tau • latticeToEuclidean k) *
          ‖bareTrace (H.globalCoeff tau) tau k‖) ^ 2)
    (henv : IntegrableOn (fun tau => streamFieldEnvelope P H.potentialConst
      (H.globalCoeff tau) g tau) (Set.Ioc t t')) :
    xscatNorm N (fun alpha => mixedCoeffUncurry (H.globalMoment t' alpha) -
        mixedCoeffUncurry (H.globalMoment t alpha)) ≤
      retainedEnvelopeConst d N (retainedSobNorm N 1 H.equilibrium) BE *
        ∫ tau in Set.Ioc t t',
          streamFieldEnvelope P H.potentialConst (H.globalCoeff tau) g tau := by
  classical
  set n : ℕ := Nat.ceil t' + 1 with hn
  set D := H.horizon n with hD
  have ht' : 0 ≤ t' := ht.trans htt
  have htT : t' ≤ D.toEpsilonLimitSetup.T := (H.lt_horizonCeil t').le
  have hsub : ∀ tau : ℝ, tau ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T →
      D.toEpsilonLimitSetup.limitCoeffRep tau = H.globalCoeff tau := fun tau htau =>
    (H.globalCoeff_eq_limitCoeffRep hq hq0 n htau.1 htau).symm
  have hCW : D.toEpsilonLimitSetup.C_W = H.potentialConst := H.potentialConst_eq n
  -- the two carried licences, read at this horizon's own representative
  have hs' : ∀ tau ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
      Summable fun k : LatticeVec d =>
        (sobolevGevreyWeight P.sigma (lam P tau) P.s k (tau • latticeToEuclidean k) *
          ‖bareTrace (D.toEpsilonLimitSetup.limitCoeffRep tau) tau k‖) ^ 2 := by
    intro tau htau
    rw [hsub tau htau]
    exact hs tau htau.1
  have henv' : IntegrableOn (fun tau => streamFieldEnvelope P D.toEpsilonLimitSetup.C_W
      (D.toEpsilonLimitSetup.limitCoeffRep tau) g tau) (Set.Ioc t t') := by
    refine henv.congr_fun ?_ measurableSet_Ioc
    intro tau htau
    have htau' : tau ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T :=
      ⟨ht.trans htau.1.le, htau.2.trans htT⟩
    show streamFieldEnvelope P H.potentialConst (H.globalCoeff tau) g tau
      = streamFieldEnvelope P D.toEpsilonLimitSetup.C_W
          (D.toEpsilonLimitSetup.limitCoeffRep tau) g tau
    rw [hsub tau htau', hCW]
  have hbase := D.retained_increment_le_envelope hN hBE (hener n) ht htt htT hg0 hg hs' henv'
  -- transport both sides to the global carrier
  have hmomt : H.globalMoment t = D.toEpsilonLimitSetup.limitMomentReal t := by
    funext alpha
    exact H.globalMoment_eq_horizon ht n ⟨ht, htt.trans htT⟩ alpha
  have hmomt' : H.globalMoment t' = D.toEpsilonLimitSetup.limitMomentReal t' := by
    funext alpha
    exact H.globalMoment_eq_horizon ht' n ⟨ht', htT⟩ alpha
  have hf0 : (D.toEpsilonLimitSetup.S 1).f0 = H.equilibrium := by
    rw [D.toEpsilonLimitSetup.S_f0_eq 1]
    exact H.equilibrium_eq n
  have hintEq : (∫ tau in Set.Ioc t t', streamFieldEnvelope P D.toEpsilonLimitSetup.C_W
        (D.toEpsilonLimitSetup.limitCoeffRep tau) g tau)
      = ∫ tau in Set.Ioc t t',
          streamFieldEnvelope P H.potentialConst (H.globalCoeff tau) g tau := by
    refine setIntegral_congr_fun measurableSet_Ioc fun tau htau => ?_
    have htau' : tau ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T :=
      ⟨ht.trans htau.1.le, htau.2.trans htT⟩
    rw [hsub tau htau', hCW]
  rw [hmomt, hmomt']
  rw [hf0, hintEq] at hbase
  exact hbase

end GlobalEquationFamily

end

end Limit

end LandauDamping
