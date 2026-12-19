import LandauDamping.Limit.EpsilonLimit.GlobalStream
import LandauDamping.Limit.EpsilonLimit.RegTraceLimit
import LandauDamping.Gevrey.Background.Estimate.Pairing

/-!
# R11 Part B — `eq:P15-limit-bounds`' density half at the **global** carrier

`Limit.ScatteringData` carries the density budget twice: as `rhoBound`, a real bound on the
horizon quantity `Rho_eps`, and as `rhoTail`, the junk-free `ℝ≥0∞` form on the tail `(t,∞)`.
The second is the load-bearing one — `Limit.modeWeight_tail_le`'s docstring says so explicitly —
and it implies the first.  This module proves it at
`Limit.GlobalEquationFamily.globalCoeff`.

## The three steps

1. **The two integrands are the same function.**  `Limit.rhoIntegrand` (what `Rho_eps` integrates)
   sums over the *punctured* lattice against `Limit.streamSymbolA`; `rhoTail`'s integrand is
   `⟨τ⟩^{2b}` times the square of `Limit.streamDensityNorm`, which sums over the *full* lattice
   against `CylinderFourier.sobolevGevreyWeight`.  The weights agree
   (`LandauDamping.Background.streamSymbolA_eq_sobolevGevreyWeight`) and the two index sets agree
   **exactly when the zero mode vanishes**.
2. **The horizon bound.**  At each integer horizon the Fatou passage
   `Limit.EpsilonLimitSetup.limit_rhoMass_le_reg` gives
   `rhoMass ≤ (2K_ρ ε₀)²` from the `ε`-uniform P14 bound at the *regularized* trace.
3. **The tail.**  `Set.Ioi 0` is the increasing union of the `Set.Ioc 0 n`, so monotone
   convergence turns step 2 into the tail bound, and `Set.Ioi t ⊆ Set.Ioi 0` for `t ≥ 0`.

## The zero mode is `thm:MV`'s mean-zero hypothesis, and it is not optional

`streamDensityNorm` sums over the full lattice, and at `k = 0` the streaming symbol is the bounded
`e^{λ(τ)}` while the time weight `⟨τ⟩^{2b}` grows.  So if the total-mass mode
`ρ̂(τ,0) = f(τ)(0,0)` were a nonzero constant — and it *is* constant, by
`Limit.EpsilonLimitSetup.limitCoeffRep_totalMass_eq_initial` — the tail integral would be `+∞`
and `rhoTail` would be **false**, at any constant.  `thm:MV` assumes `∫ h_in = 0` precisely to
exclude that, and `Limit.EpsilonLimitSetup.limitCoeffRep_totalMass_eq_zero` is the coefficient-level
reading of that assumption at the `ε` limit (register `MATH-MAIN-mean-zero`).  It is therefore
carried here as the hypothesis `hzero`, and no bundle at this carrier can avoid it.

## Interval and regime

Every `t ≥ 0` for the tail; every integer horizon for step 2; `d < 2q`, `q ≤ ⌊m⌋` and
`d/2 + 2 ≤ ⌊m⌋`.

## Source

`cleanLD.tex` `eq:P15-limit-bounds`, density half, at the `ε → 0` limit.

## Main results

* `Limit.GlobalEquationFamily.rhoIntegrand_eq_of_zeroMode`
* `Limit.GlobalEquationFamily.rhoMass_le_of_family`
* `Limit.GlobalEquationFamily.rhoTail_le_of_family`
* `Limit.GlobalEquationFamily.rhoBound_le_of_family`
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-! ## Step 1 — the two integrands agree at a mean-zero carrier -/

/-- **`Limit.rhoIntegrand` is `⟨τ⟩^{2b}·‖Aρ̂(τ)‖²_{ℓ²_k}` when the total-mass mode vanishes.**

The punctured sum of `Rho_eps` and the full-lattice sum of `Limit.streamDensityNorm` differ by
the `k = 0` term alone, which the hypothesis kills; the two weights are the same function
(`LandauDamping.Background.streamSymbolA_eq_sobolevGevreyWeight`).

Faithfulness: exact. -/
theorem GlobalEquationFamily.rhoIntegrand_eq_of_zeroMode {P : LDParameters d}
    (H : GlobalEquationFamily P) {tau : ℝ}
    (hs : Summable fun k : LatticeVec d =>
      (sobolevGevreyWeight P.sigma (lam P tau) P.s k (tau • latticeToEuclidean k) *
        ‖bareTrace (H.globalCoeff tau) tau k‖) ^ 2)
    (hzero : bareTrace (H.globalCoeff tau) tau 0 = 0) :
    rhoIntegrand P (fun s k => bareTrace (H.globalCoeff s) s k) tau
      = ENNReal.ofReal (jbr tau ^ (2 * P.b) *
          streamDensityNorm P (H.globalCoeff tau) tau ^ 2) := by
  classical
  have hgnn : ∀ k : LatticeVec d,
      (0 : ℝ) ≤ (sobolevGevreyWeight P.sigma (lam P tau) P.s k (tau • latticeToEuclidean k) *
        ‖bareTrace (H.globalCoeff tau) tau k‖) ^ 2 := fun k => sq_nonneg _
  -- the square of the stream norm is the full-lattice sum
  have hsq : streamDensityNorm P (H.globalCoeff tau) tau ^ 2
      = ∑' k : LatticeVec d,
        (sobolevGevreyWeight P.sigma (lam P tau) P.s k (tau • latticeToEuclidean k) *
          ‖bareTrace (H.globalCoeff tau) tau k‖) ^ 2 := by
    rw [streamDensityNorm, Background.streamNormA,
      Real.sq_sqrt (tsum_nonneg fun k => sq_nonneg _)]
  -- the zero mode carries no mass, so the full sum is the punctured one
  have hsupp : Function.support (fun k : LatticeVec d =>
      (sobolevGevreyWeight P.sigma (lam P tau) P.s k (tau • latticeToEuclidean k) *
        ‖bareTrace (H.globalCoeff tau) tau k‖) ^ 2) ⊆ {k : LatticeVec d | k ≠ 0} := by
    intro k hk
    simp only [Set.mem_setOf_eq, ne_eq]
    intro hk0
    apply hk
    rw [hk0]
    simp [hzero]
  have hpunct : ∑' k : {k : LatticeVec d // k ≠ 0},
      (sobolevGevreyWeight P.sigma (lam P tau) P.s k.1 (tau • latticeToEuclidean k.1) *
        ‖bareTrace (H.globalCoeff tau) tau k.1‖) ^ 2
      = ∑' k : LatticeVec d,
        (sobolevGevreyWeight P.sigma (lam P tau) P.s k (tau • latticeToEuclidean k) *
          ‖bareTrace (H.globalCoeff tau) tau k‖) ^ 2 :=
    tsum_subtype_eq_of_support_subset hsupp
  have hsummPunct : Summable fun k : {k : LatticeVec d // k ≠ 0} =>
      (sobolevGevreyWeight P.sigma (lam P tau) P.s k.1 (tau • latticeToEuclidean k.1) *
        ‖bareTrace (H.globalCoeff tau) tau k.1‖) ^ 2 := hs.subtype _
  have hterm : ∀ k : {k : LatticeVec d // k ≠ 0},
      ENNReal.ofReal (streamSymbolA P tau k.1 ^ 2 *
          ‖bareTrace (H.globalCoeff tau) tau k.1‖ ^ 2)
        = ENNReal.ofReal
            ((sobolevGevreyWeight P.sigma (lam P tau) P.s k.1 (tau • latticeToEuclidean k.1) *
              ‖bareTrace (H.globalCoeff tau) tau k.1‖) ^ 2) := by
    intro k
    rw [mul_pow, Background.streamSymbolA_eq_sobolevGevreyWeight]
  rw [rhoIntegrand, hsq, ← hpunct,
    ENNReal.ofReal_mul (Real.rpow_nonneg (jbr_pos tau).le _),
    ENNReal.ofReal_tsum_of_nonneg (fun k : {k : LatticeVec d // k ≠ 0} => hgnn k.1) hsummPunct]
  exact congrArg _ (tsum_congr hterm)

/-! ## Step 2 — the horizon mass bound -/

/-- **The `ℝ≥0∞` density mass of the global carrier, at every horizon.**

`Limit.EpsilonLimitSetup.limit_rhoMass_le_reg` read at the covering horizon and transported to
the global carrier.  The three licences are asked at the *given* scale family `S`, which is the
one the horizon family is built from (`hHS`).

Interval and regime: every `T ≥ 0`; `d < 2q`, `q ≤ ⌊m⌋`, `d/2 + 2 ≤ ⌊m⌋`.

Faithfulness: exact. -/
theorem GlobalEquationFamily.rhoMass_le_of_family {P : LDParameters d}
    (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q) (hqm : q ≤ Nat.floor P.m)
    (hmq : d / 2 + 2 ≤ Nat.floor P.m)
    {W : LatticeVec d → ℂ} {S : ∀ eps : ℝ, RegProfileSolution P eps W}
    (hHT : ∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.T = (n : ℝ) + 1)
    (hHS : ∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
      ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
    {B : ℝ} (hB : 0 ≤ B)
    (e : ℕ → ℝ) (hepos : ∀ n, 0 < e n) (hele1 : ∀ n, e n ≤ 1)
    (hetend : Tendsto e atTop (𝓝[Set.Ioi (0 : ℝ)] 0))
    (hmeasS : ∀ (n : ℕ) (k : LatticeVec d),
      Measurable fun t => FieldTrace.densityTrace (e n) ((S (e n)).a t 0) t k)
    (hfinS : ∀ (n : ℕ) (T : ℝ), 0 ≤ T →
      (∫⁻ t in Set.Ioc (0 : ℝ) T,
        rhoIntegrand P (fun t k => FieldTrace.densityTrace (e n) ((S (e n)).a t 0) t k) t) ≠ ⊤)
    (hboundS : ∀ (n : ℕ) (T : ℝ), 0 ≤ T →
      Rho_eps P (fun t k => FieldTrace.densityTrace (e n) ((S (e n)).a t 0) t k) T ≤ B)
    (T : ℝ) (hT : 0 ≤ T) :
    rhoMass P (fun t k => bareTrace (H.globalCoeff t) t k) T ≤ ENNReal.ofReal (B ^ 2) := by
  classical
  set n : ℕ := Nat.ceil T with hndef
  set D := (H.horizon n).toEpsilonLimitSetup with hDdef
  have hTn : T ≤ D.T := by
    rw [hDdef, hHT n, hndef]
    have h := Nat.le_ceil T
    linarith
  -- the global density and the horizon's limiting density agree inside the horizon
  have hagree : ∀ t ∈ Set.Ioc (0 : ℝ) D.T, ∀ k : LatticeVec d,
      bareTrace (H.globalCoeff t) t k = D.limitDensityCoeff t k := by
    intro t ht k
    have htmem : t ∈ Set.Icc (0 : ℝ) D.T := ⟨ht.1.le, ht.2⟩
    rw [EpsilonLimitSetup.limitDensityCoeff, dif_pos htmem, bareTrace,
      H.globalCoeff_eq_limitCoeffRep hq hqm n ht.1.le htmem, D.limitCoeffRep_of_mem htmem]
  -- the Fatou bound at this horizon, at the regularized trace
  have hkey : rhoMass P D.limitDensityCoeff D.T ≤ ENNReal.ofReal (B ^ 2) := by
    refine D.limit_rhoMass_le_reg hmq B hB e hepos hele1 hetend ?_ ?_ ?_
    · intro j
      have hmeas : ∀ k : LatticeVec d, Measurable fun t =>
          FieldTrace.densityTrace (e j) ((D.S (e j)).a t 0) t k := by
        intro k
        have h := hmeasS j k
        have hfun : (fun t : ℝ => FieldTrace.densityTrace (e j) ((S (e j)).a t 0) t k)
            = fun t : ℝ => FieldTrace.densityTrace (e j) ((D.S (e j)).a t 0) t k := by
          funext t
          rw [hDdef, hHS n (e j) t 0]
        rwa [hfun] at h
      exact (measurable_rhoIntegrand P _ hmeas).aemeasurable
    · intro j
      have h := hfinS j D.T (le_trans hT hTn)
      have hfun : (fun (t : ℝ) (k : LatticeVec d) =>
            FieldTrace.densityTrace (e j) ((S (e j)).a t 0) t k)
          = fun (t : ℝ) (k : LatticeVec d) =>
            FieldTrace.densityTrace (e j) ((D.S (e j)).a t 0) t k := by
        funext t k
        rw [hDdef, hHS n (e j) t 0]
      rwa [hfun] at h
    · intro j
      have h := hboundS j D.T (le_trans hT hTn)
      have hfun : (fun (t : ℝ) (k : LatticeVec d) =>
            FieldTrace.densityTrace (e j) ((S (e j)).a t 0) t k)
          = fun (t : ℝ) (k : LatticeVec d) =>
            FieldTrace.densityTrace (e j) ((D.S (e j)).a t 0) t k := by
        funext t k
        rw [hDdef, hHS n (e j) t 0]
      rwa [hfun] at h
  -- transport: the mass over `Ioc 0 T` is at most the mass over `Ioc 0 D.T`
  have hsubset : Set.Ioc (0 : ℝ) T ⊆ Set.Ioc (0 : ℝ) D.T :=
    Set.Ioc_subset_Ioc_right hTn
  have hmono : rhoMass P (fun t k => bareTrace (H.globalCoeff t) t k) T
      ≤ rhoMass P (fun t k => bareTrace (H.globalCoeff t) t k) D.T := by
    rw [rhoMass, rhoMass]
    exact lintegral_mono_set hsubset
  refine hmono.trans (le_trans (le_of_eq ?_) hkey)
  rw [rhoMass, rhoMass]
  refine setLIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  simp only [hagree t ht]

/-! ## Step 3 — the tail -/

/-- **`Limit.ScatteringData.rhoTail` at the global carrier.**

The infinite-horizon, `ℝ≥0∞` density budget.  `Set.Ioi 0` is the increasing union of the
`Set.Ioc 0 n`, so monotone convergence lifts the horizon bounds of
`Limit.GlobalEquationFamily.rhoMass_le_of_family` to the whole forward half-line, and
`Set.Ioi t ⊆ Set.Ioi 0`.

Interval and regime: every `t ≥ 0`; `d < 2q`, `q ≤ ⌊m⌋`, `d/2 + 2 ≤ ⌊m⌋`; the total-mass mode
vanishes at every nonnegative time.

Faithfulness: exact, given the mean-zero hypothesis `hzero` — which is `thm:MV`'s own
`∫ h_in = 0`, in its coefficient-level reading (`MATH-MAIN-mean-zero`). -/
theorem GlobalEquationFamily.rhoTail_le_of_family {P : LDParameters d}
    (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q) (hqm : q ≤ Nat.floor P.m)
    (hmq : d / 2 + 2 ≤ Nat.floor P.m)
    {W : LatticeVec d → ℂ} {S : ∀ eps : ℝ, RegProfileSolution P eps W}
    (hHT : ∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.T = (n : ℝ) + 1)
    (hHS : ∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
      ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
    {B : ℝ} (hB : 0 ≤ B)
    (e : ℕ → ℝ) (hepos : ∀ n, 0 < e n) (hele1 : ∀ n, e n ≤ 1)
    (hetend : Tendsto e atTop (𝓝[Set.Ioi (0 : ℝ)] 0))
    (hmeasS : ∀ (n : ℕ) (k : LatticeVec d),
      Measurable fun t => FieldTrace.densityTrace (e n) ((S (e n)).a t 0) t k)
    (hfinS : ∀ (n : ℕ) (T : ℝ), 0 ≤ T →
      (∫⁻ t in Set.Ioc (0 : ℝ) T,
        rhoIntegrand P (fun t k => FieldTrace.densityTrace (e n) ((S (e n)).a t 0) t k) t) ≠ ⊤)
    (hboundS : ∀ (n : ℕ) (T : ℝ), 0 ≤ T →
      Rho_eps P (fun t k => FieldTrace.densityTrace (e n) ((S (e n)).a t 0) t k) T ≤ B)
    (hs : ∀ tau : ℝ, 0 ≤ tau → Summable fun k : LatticeVec d =>
      (sobolevGevreyWeight P.sigma (lam P tau) P.s k (tau • latticeToEuclidean k) *
        ‖bareTrace (H.globalCoeff tau) tau k‖) ^ 2)
    (hzero : ∀ tau : ℝ, 0 ≤ tau → bareTrace (H.globalCoeff tau) tau 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ tau in Set.Ioi t,
        ENNReal.ofReal (jbr tau ^ (2 * P.b) *
          streamDensityNorm P (H.globalCoeff tau) tau ^ 2))
      ≤ ENNReal.ofReal (B ^ 2) := by
  classical
  set g : ℝ → ℝ≥0∞ := rhoIntegrand P (fun s k => bareTrace (H.globalCoeff s) s k) with hgdef
  -- rewrite the tail integrand as `rhoIntegrand`
  have hcongr : (∫⁻ tau in Set.Ioi t,
        ENNReal.ofReal (jbr tau ^ (2 * P.b) *
          streamDensityNorm P (H.globalCoeff tau) tau ^ 2))
      = ∫⁻ tau in Set.Ioi t, g tau := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun tau htau => ?_)
    have htau0 : 0 ≤ tau := le_trans ht (le_of_lt htau)
    exact (H.rhoIntegrand_eq_of_zeroMode (hs tau htau0) (hzero tau htau0)).symm
  rw [hcongr]
  -- pass to the whole half-line
  have hsub : Set.Ioi t ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi ht
  refine le_trans (lintegral_mono_set hsub) ?_
  -- monotone convergence over the exhausting family
  have hunion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (0 : ℝ) (n : ℝ) := by
    ext tau
    constructor
    · intro htau
      obtain ⟨n, hn⟩ := exists_nat_ge tau
      exact Set.mem_iUnion.mpr ⟨n, ⟨htau, hn⟩⟩
    · intro htau
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp htau
      exact hn.1
  have hmono : Monotone fun n : ℕ => Set.Ioc (0 : ℝ) (n : ℝ) := by
    intro m n hmn
    exact Set.Ioc_subset_Ioc_right (by exact_mod_cast Nat.cast_le.mpr hmn)
  rw [hunion, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun n => ?_
  have hTn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact H.rhoMass_le_of_family hq hqm hmq hHT hHS hB e hepos hele1 hetend hmeasS hfinS hboundS (n : ℝ) hTn

/-- **`Limit.ScatteringData.rhoBound` at the global carrier**, from the tail.

`Rho_eps` is the square root of the `toReal` of the mass over `Set.Ioc 0 T`, which is dominated
by the tail from `0`. -/
theorem GlobalEquationFamily.rhoBound_le_of_family {P : LDParameters d}
    (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q) (hqm : q ≤ Nat.floor P.m)
    (hmq : d / 2 + 2 ≤ Nat.floor P.m)
    {W : LatticeVec d → ℂ} {S : ∀ eps : ℝ, RegProfileSolution P eps W}
    (hHT : ∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.T = (n : ℝ) + 1)
    (hHS : ∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
      ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
    {B : ℝ} (hB : 0 ≤ B)
    (e : ℕ → ℝ) (hepos : ∀ n, 0 < e n) (hele1 : ∀ n, e n ≤ 1)
    (hetend : Tendsto e atTop (𝓝[Set.Ioi (0 : ℝ)] 0))
    (hmeasS : ∀ (n : ℕ) (k : LatticeVec d),
      Measurable fun t => FieldTrace.densityTrace (e n) ((S (e n)).a t 0) t k)
    (hfinS : ∀ (n : ℕ) (T : ℝ), 0 ≤ T →
      (∫⁻ t in Set.Ioc (0 : ℝ) T,
        rhoIntegrand P (fun t k => FieldTrace.densityTrace (e n) ((S (e n)).a t 0) t k) t) ≠ ⊤)
    (hboundS : ∀ (n : ℕ) (T : ℝ), 0 ≤ T →
      Rho_eps P (fun t k => FieldTrace.densityTrace (e n) ((S (e n)).a t 0) t k) T ≤ B)
    (T : ℝ) (hT : 0 ≤ T) :
    Rho_eps P (fun t k => bareTrace (H.globalCoeff t) t k) T ≤ B := by
  have hmass := H.rhoMass_le_of_family hq hqm hmq hHT hHS hB e hepos hele1 hetend hmeasS hfinS hboundS T hT
  rw [Rho_eps_eq_sqrt_rhoMass_toReal]
  have hreal : (rhoMass P (fun t k => bareTrace (H.globalCoeff t) t k) T).toReal ≤ B ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (sq_nonneg B) hmass
  have hsqrt := Real.sq_sqrt (ENNReal.toReal_nonneg :
    0 ≤ (rhoMass P (fun t k => bareTrace (H.globalCoeff t) t k) T).toReal)
  nlinarith [Real.sqrt_nonneg
    (rhoMass P (fun t k => bareTrace (H.globalCoeff t) t k) T).toReal]

end

end Limit

end LandauDamping
