import LandauDamping.Limit.EpsilonLimit.GlobalScatData
import LandauDamping.Limit.EpsilonLimit.GlobalScatDamping

/-!
# R11 Part B — `Limit.ScatteringData` at the global coefficient carrier

The bundle. Every field is a lemma of `Limit/EpsilonLimit/GlobalScat*.lean`, of
`Limit/EpsilonLimit/GlobalStream.lean`, of `Limit/EpsilonLimit/GlobalDensityTail.lean` or of
`Limit/EpsilonLimit/GlobalIncrement.lean`, read at
`Limit.GlobalEquationFamily.scatCoeff` — so the content of this module is the record literal and
the arithmetic that reconciles the constants.

**This is what `MATH-R6-scatteringdata-unconstructed` and `MATH-R10-global-scatteringdata` ask
for**: a `Limit.ScatteringData` at this project's own solution rather than at the all-zero family,
which is what makes `Limit.weighted_scattering_rate` — hence `thm:MV`'s scattering clause — a
statement about the constructed `ε`-limit.

## What the caller has to supply, and where it comes from

Everything is a conjunct of `Limit.exists_uniform_fieldCoeff_bound_of_classes` or of
`Limit.exists_globalEquationFamily_of_family`, except three arithmetic budgets and `thm:MV`'s own
mean-zero hypothesis:

* the pins `hHS`, `hHM`, `hHW`, `hHCW`, `hHT` — `exists_globalEquationFamily_of_family`;
* the qualitative family data `hSareg`, `hSvel`, `hSgev` — both constructors return them;
* `hener`, `hmeasS`, `hfinS`, `hboundS` — the `ε`-uniform budgets
  `exists_uniform_fieldCoeff_bound_of_classes` now exports;
* `hzero` — `thm:MV`'s `∫ h_in = 0`, in the coefficient reading of `MATH-MAIN-mean-zero`; see
  `Limit/EpsilonLimit/GlobalDensityTail.lean` for why the bundle is **false** without it.

## Interval and regime

`d < 2q`, `q ≤ ⌊m⌋`, `1 + q ≤ ⌊m⌋`, `d/2 + 2 ≤ ⌊m⌋`, `2·mrange + 2 + q ≤ ⌊m⌋`,
`N_scat + 1 ≤ ⌊m⌋`.

## Source

`cleanLD.tex` `prop:P15-scattering`, the hypothesis bundle, at the `ε → 0` limit.

## Main results

* `Limit.GlobalEquationFamily.globalScatteringData`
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

set_option maxHeartbeats 1000000 in
-- Constructing the scattering record elaborates its many dependent field obligations together.
/-- **R11 item B14 — `Limit.ScatteringData` at the global coefficient carrier.**

The carrier is `Limit.GlobalEquationFamily.scatCoeff`: the pointwise `ε`-limit on the retained
pointwise range, the `L²`-selected moment above it. See
`Limit/EpsilonLimit/GlobalScatCoeff.lean` for why neither selection alone inhabits the bundle.

label: `prop:P15-scattering`

Faithfulness: **weaker** — the bundle's two pointwise regularity fields are asked on the retained
range `|α| ≤ mrange` with `2·mrange + 2 + q ≤ ⌊m⌋` and at nonnegative times, and its density-trace
derivative at positive times only, where the source asks all three at every multi-index and every
real time (register `DEC-R11-scatteringdata-scope`); the forward derivative at zero is now
supplied separately by `GlobalTraceEndpoint` and used in the exported P15 damping bound.
The density
half of `eq:P15-limit-bounds` carries `thm:MV`'s own mean-zero hypothesis `hzero`
(`MATH-MAIN-mean-zero`), without which `rhoTail` is false at this carrier.

The conclusion also pins `dtTrace` and exports `thm:P15-damping` whenever
`d < 2*qsup` and `qsup+1 ≤ mrange`. R12's final moment floor supplies that range. -/
theorem globalScatteringData (H : GlobalEquationFamily P)
    {q mrange Nscat : ℕ} (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m) (hq1 : 1 + q ≤ Nat.floor P.m)
    (hmq : d / 2 + 2 ≤ Nat.floor P.m)
    (hbudget : 2 * mrange + 2 + q ≤ Nat.floor P.m)
    (hNscat : Nscat + 1 ≤ Nat.floor P.m)
    {W : LatticeVec d → ℂ} {C_W gamma : ℝ}
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hCW : 0 < C_W) (hgamma : 1 ≤ gamma)
    (hker : H.kernel = W) (hpot : H.potentialConst = C_W)
    {S : ∀ eps : ℝ, RegProfileSolution P eps W} {M : ℝ} (hM0 : 0 ≤ M)
    (hHT : ∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.T = (n : ℝ) + 1)
    (hHS : ∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
      ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
    (hHM : ∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.M = M)
    (hSareg : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta))
    (hSvel : ∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
    (hSgev : ∀ eps : ℝ, 0 < eps → ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
      ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin ((S eps).a t alpha) ∧
          GevBound lwin P.s Gwin (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
    {BEe BEd KRho KEner eps0 : ℝ} (hBEe : 0 ≤ BEe) (hBEd : 0 ≤ BEd)
    (hKRho : 0 ≤ KRho) (hKEner : 0 ≤ KEner) (heps0 : 0 ≤ eps0)
    (henerE : ∀ tau : ℝ, 0 ≤ tau → ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      enerFun P (fun s alpha => mixedCoeffUncurry ((S eps).a s alpha)) tau ≤ BEe)
    (henerD : ∀ eps : ℝ, 0 < eps → ∀ tau : ℝ, 0 ≤ tau →
      enerFun P (fun s alpha => mixedCoeffUncurry ((S eps).a s alpha)) tau ≤ BEd)
    (hKE : ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * BEe ≤ 2 * KEner * eps0)
    (e : ℕ → ℝ) (hepos : ∀ n, 0 < e n) (hele1 : ∀ n, e n ≤ 1)
    (hetend : Tendsto e atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)))
    (hmeasS : ∀ (n : ℕ) (k : LatticeVec d),
      Measurable fun t => FieldTrace.densityTrace (e n) ((S (e n)).a t 0) t k)
    (hfinS : ∀ (n : ℕ) (T : ℝ), 0 ≤ T →
      (∫⁻ t in Set.Ioc (0 : ℝ) T,
        rhoIntegrand P (fun t k => FieldTrace.densityTrace (e n) ((S (e n)).a t 0) t k) t) ≠ ⊤)
    (hboundS : ∀ (n : ℕ) (T : ℝ), 0 ≤ T →
      Rho_eps P (fun t k => FieldTrace.densityTrace (e n) ((S (e n)).a t 0) t k) T
        ≤ 2 * KRho * eps0)
    (hzero : ∀ tau : ℝ, 0 ≤ tau → bareTrace (H.globalCoeff tau) tau 0 = 0) :
    ∃ SD : ScatteringData P W C_W gamma Nscat mrange q KRho KEner eps0
      (retainedEnvelopeConst d Nscat (retainedSobNorm Nscat 1 H.equilibrium) BEd),
      SD.f = H.scatCoeff q ∧ SD.dtTrace = H.globalDtTrace ∧
      ∀ qSob : ℝ, qAdmissible P qSob → ∀ qsup : ℕ, d < 2 * qsup →
        qsup + 1 ≤ mrange → ∀ t : ℝ, 0 ≤ t →
        bareDensityHNorm qSob (SD.f t 0) t + bareFieldHNorm qSob W (SD.f t 0) t
          ≤ dampConst d qsup C_W gamma KRho KEner * eps0 * jbr t ^ (-2 * P.b / 3) := by
  suffices hex : ∃ SD : ScatteringData P W C_W gamma Nscat mrange q KRho KEner eps0
      (retainedEnvelopeConst d Nscat (retainedSobNorm Nscat 1 H.equilibrium) BEd),
      SD.f = H.scatCoeff q ∧ SD.dtTrace = H.globalDtTrace by
    obtain ⟨SD, hf, hdt⟩ := hex
    refine ⟨SD, hf, hdt, fun qSob hqSob qsup hqsup hqm t ht => ?_⟩
    exact H.damping_of_scatteringData SD hf hdt hq0 (by omega) hqSob hqsup hqm ht
  classical
  have hB0 : (0 : ℝ) ≤ 2 * KRho * eps0 := by positivity
  -- the carrier's zeroth moment is the global coefficient
  have hzeroth : ∀ t : ℝ, H.scatCoeff q t 0 = H.globalCoeff t := fun t => H.scatCoeff_zero hq0 t
  have hq0nn : (0 : ℝ) ≤ (H.horizon 0).toEpsilonLimitSetup.q0 :=
    (((H.horizon 0).toEpsilonLimitSetup.C 1 one_pos).hq0.pos).le
  -- the `ε`-uniform energy input, at the horizons
  have henerH : ∀ (n : ℕ) (eps : ℝ), 0 < eps →
      ∀ tau ∈ Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T,
        enerFun P (fun s alpha =>
          mixedCoeffUncurry (((H.horizon n).toEpsilonLimitSetup.S eps).a s alpha)) tau ≤ BEd := by
    intro n eps heps tau htau
    have hfun : (fun (s : ℝ) (alpha : Fin d → ℕ) =>
        mixedCoeffUncurry (((H.horizon n).toEpsilonLimitSetup.S eps).a s alpha))
        = fun (s : ℝ) (alpha : Fin d → ℕ) => mixedCoeffUncurry ((S eps).a s alpha) := by
      funext s alpha
      rw [hHS n eps s alpha]
    rw [hfun]
    exact henerD eps heps tau htau.1
  refine
    ⟨{ f := H.scatCoeff q
       hW := hW
       hCW := hCW
       hgamma := hgamma
       hNscat := hNscat
       hqdim := hq
       hmrange := by omega
       heps0 := heps0
       hKRho := hKRho
       hKEner := hKEner
       hCDuh := retainedEnvelopeConst_nonneg d Nscat (retainedSobNorm_nonneg Nscat 1 _) hBEd
       hvelAll := fun t ht alpha beta hab k => H.velAll_scatCoeff hq hbudget ht hab k
       hreg := fun t ht alpha halpha k => H.s3RegX_scatCoeff hq hbudget ht halpha k
       enerBound := ?_
       enerPointwise := ?_
       rhoBound := ?_
       hstream := ?_
       hstreamMeas := ?_
       rhoTail := ?_
       hpolysumm := ?_
       hfin := fun t alpha => H.scatCoeff_weightedCoeffSq_ne_top hq hq0nn t alpha
       hfinB := fun t alpha => H.scatCoeff_gevrey_weightedCoeffSq_ne_top hq t alpha
       hmeas := fun t alpha => H.scatCoeff_aestronglyMeasurable hq t alpha
       dtTrace := H.globalDtTrace
       hdtTrace := ?_
       hcurrent := ?_
       duhamelIncrement := ?_ }, rfl, rfl⟩
  · -- `enerBound`
    intro T _
    exact le_trans (H.Ener_eps_scatCoeff_le hq hHS hBEe henerE T) hKE
  · -- `enerPointwise`
    intro t ht
    exact le_trans (H.enerFun_scatCoeff_le hq hHS hBEe henerE ht) hKE
  · -- `rhoBound`
    intro T hT
    have hfun : (fun (t : ℝ) (k : LatticeVec d) => bareTrace (H.scatCoeff q t 0) t k)
        = fun (t : ℝ) (k : LatticeVec d) => bareTrace (H.globalCoeff t) t k := by
      funext t k; rw [hzeroth t]
    rw [hfun]
    exact H.rhoBound_le_of_family hq hq0 hmq hHT hHS hB0 e hepos hele1 hetend hmeasS hfinS hboundS T hT
  · -- `hstream`
    intro t
    exact H.summable_weighted_scatCoeff_sq hq hq0 hHS hHM hSareg hSvel hSgev t
  · -- `hstreamMeas`
    have hfun : (fun tau : ℝ => streamDensityNorm P (H.scatCoeff q tau 0) tau)
        = fun tau : ℝ => streamDensityNorm P (H.globalCoeff tau) tau := by
      funext tau; rw [hzeroth tau]
    rw [hfun]
    exact H.measurable_streamDensityNorm hq hq1
  · -- `rhoTail`
    intro t ht
    have hfun : (fun tau : ℝ =>
        ENNReal.ofReal (jbr tau ^ (2 * P.b) *
          streamDensityNorm P (H.scatCoeff q tau 0) tau ^ 2))
        = fun tau : ℝ =>
          ENNReal.ofReal (jbr tau ^ (2 * P.b) *
            streamDensityNorm P (H.globalCoeff tau) tau ^ 2) := by
      funext tau; rw [hzeroth tau]
    rw [hfun]
    exact H.rhoTail_le_of_family hq hq0 hmq hHT hHS hB0 e hepos hele1 hetend hmeasS hfinS hboundS
      (fun tau htau => H.summable_weighted_scatCoeff_sq hq hq0 hHS hHM hSareg hSvel hSgev tau |>.congr
        (fun k => by rw [hzeroth tau])) hzero ht
  · -- `hpolysumm`
    intro t j mpow
    exact H.polysumm_scatCoeff hq hq0 hker t j mpow
  · -- `hdtTrace`
    intro t ht k
    have hfun : (fun s : ℝ => bareTrace (H.scatCoeff q s 0) s k)
        = fun s : ℝ => bareTrace (H.globalCoeff s) s k := by
      funext s; rw [hzeroth s]
    rw [hfun]
    exact H.hasDerivAt_globalTrace hq hq1 ht k
  · -- `hcurrent`
    intro t _ k
    rw [globalDtTrace]
    refine congrArg (fun z : ℂ => Complex.I * z) (Finset.sum_congr rfl fun j _ => ?_)
    rw [H.scatCoeff_of_le (by simpa using hq1) t]
  · -- `duhamelIncrement`
    intro g hg0 hg t t' ht htt
    have hae : ∀ alpha : Fin d → ℕ,
        (mixedCoeffUncurry (H.scatCoeff q t' alpha) - mixedCoeffUncurry (H.scatCoeff q t alpha))
          =ᵐ[coeffMeasure d d]
            (mixedCoeffUncurry (H.globalMoment t' alpha)
              - mixedCoeffUncurry (H.globalMoment t alpha)) := fun alpha =>
      (H.scatCoeff_ae_eq_globalMoment hq (ht.trans htt) alpha).sub
        (H.scatCoeff_ae_eq_globalMoment hq ht alpha)
    have henvfun : (fun tau : ℝ => streamFieldEnvelope P C_W (H.scatCoeff q tau 0) g tau)
        = fun tau : ℝ => streamFieldEnvelope P H.potentialConst (H.globalCoeff tau) g tau := by
      funext tau; rw [hzeroth tau, hpot]
    rw [xscatNorm_congr_ae Nscat hae, henvfun]
    refine H.globalDuhamelIncrement hq hq0 hNscat hBEd henerH ht htt hg0 hg
      (fun tau htau => H.summable_weighted_scatCoeff_sq hq hq0 hHS hHM hSareg hSvel hSgev tau
        |>.congr (fun k => by rw [hzeroth tau])) ?_
    exact H.integrableOn_streamFieldEnvelope (C_W := H.potentialConst) hq hq0 hq1 hM0 hHS hHM
      hSareg hSvel hSgev (by rw [hpot]; exact hCW) hg0 ht

end GlobalEquationFamily

end

end Limit

end LandauDamping
