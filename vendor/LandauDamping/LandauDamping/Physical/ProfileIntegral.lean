import LandauDamping.Physical.ProfileMeasurable
import LandauDamping.Physical.ProfileTimeContinuity

/-!
# The competitor's coefficient is the integral of its own derivative

This is the FTC–Fubini route's conclusion (`MATH-R10-time-derivative-route`):

    a_α(t₁) − a_α(t₀) = ∫_{t₀}^{t₁} ψ_α(σ) dσ ,

with `a_α(σ) = physCompetitorFamily (physProfile f⁰ F σ) α k η` and `ψ_α(σ)` the same functional of
the profile's **time derivative** — which, by
`Limit.physCompetitorFamily_dsProfile`, is `eq:unreg-profile`'s right-hand side.

Nothing here is a dominated-convergence argument.  The two inputs are

* `LandauDamping.integral_sub_integral_eq_intervalIntegral` — FTC on each fibre, then Fubini;
* `Limit.PhysicalCompetitor.exists_bound_integral_dsProfile` — the uniform `L¹` bound that makes
  the derivative integrable on the product `[t₀,t₁] × Q_d × ℝ^d`, which is the *only* thing Fubini
  asks of it.

## Two consequences worth naming

`Limit.PhysicalCompetitor.physCompetitorFamily_sub_le` reads the identity as a **Lipschitz** bound
in time, uniform in `(k, η)`: the integrand is bounded by a constant, so the coefficient moves at
most linearly.  That is what makes the coefficient continuous in time without any further
argument, and it is the input to the continuity of the right-hand side that the second half of the
fundamental theorem of calculus needs.

## Regime

Every `d`, `K`, `L`, `α` with `2 ≤ K`, the class floors `5d + 6 ≤ K`, `2d + 4 ≤ L`, `|α| ≤ L` and
`d < 2(L − |α|)`; every `[t₀,t₁] ⊆ (0,T)` with `t₀ ≤ t₁`; every `k`, `η`.  The kernel hypothesis is
`cleanLD.tex`'s own `|Ŵ(k)| ≤ C_w|k|^{-2}`.  No smallness, no Gevrey, no `ε`.

## Fidelity

Blueprint item 19.25, at the route `MATH-R10-time-derivative-route` prescribes; helpers, no source
`label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## Integrability on the product -/

/-- **The profile's time derivative is integrable on `[t₀,t₁] × Q_d × ℝ^d`.**

Joint measurability is `Limit.PhysicalCompetitor.aestronglyMeasurable_profileIntegrandDeriv`; the
finiteness is Tonelli against the uniform `L¹` bound, the time factor being a bounded interval.
This is the **only** hypothesis Fubini needs, and it is strictly weaker than a dominating
function. -/
theorem PhysicalCompetitor.integrable_profileIntegrandDeriv {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : 2 ≤ K) (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L) {C_W : ℝ}
    (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hT0 : 0 ≤ T) {t₀ t₁ : ℝ} (hsub : Set.Icc t₀ t₁ ⊆ Set.Ico (0 : ℝ) T) (ht₁ : t₁ < T)
    (ht₀ : 0 ≤ t₀) {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun q : ℝ × (X d × EuclideanSpace ℝ (Fin d)) =>
        profileIntegrandDeriv f0 F α k eta q.1 q.2)
      ((volume.restrict (Set.Icc t₀ t₁)).prod (physProdMeasure d)) := by
  classical
  have hLd : d < 2 * L := by
    have := hLf
    rw [physClassFloorL] at this
    omega
  have hmeas := H.aestronglyMeasurable_profileIntegrandDeriv hsub ht₁ ht₀ α k eta
  obtain ⟨Mb, hMb0, hMb⟩ := H.exists_bound_integral_dsProfile hK hKf hLf hCW hW hT0 hα hslack
  refine ⟨hmeas, ?_⟩
  -- the inner integral, for a.e. time in the strip
  have hinner : ∀ σ ∈ Set.Ioc t₀ t₁,
      (∫⁻ p, ‖profileIntegrandDeriv f0 F α k eta σ p‖ₑ ∂(physProdMeasure d))
        ≤ ENNReal.ofReal Mb := by
    intro σ hσ
    have hσIco : σ ∈ Set.Ico (0 : ℝ) T := hsub ⟨le_of_lt hσ.1, hσ.2⟩
    have hσ' : σ ∈ Set.Ioo (0 : ℝ) T := ⟨lt_of_le_of_lt ht₀ hσ.1, hσIco.2⟩
    have hσIcc : σ ∈ Set.Icc (0 : ℝ) T := ⟨hσ'.1.le, hσ'.2.le⟩
    have hE : ∀ j : Fin d, Summable fun l : LatticeVec d =>
        ‖bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ l j‖ := fun j =>
      H.summable_norm_bareFieldCoeff hKf hLf hCW hW hσIcc σ j
    have hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial α p.2 * dsProfile f0 F σ p.1 p.2) (physProdMeasure d) :=
      H.integrable_physMoment_dsProfile hK hLd hσ' hα hslack hE
    have hint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        profileIntegrandDeriv f0 F α k eta σ p) (physProdMeasure d) :=
      integrable_mul_mixedChar (u := fun z v =>
        CylinderFourier.velMonomial α v * dsProfile f0 F σ z v) hu k eta
    have hnorm : (∫ p, ‖profileIntegrandDeriv f0 F α k eta σ p‖ ∂(physProdMeasure d))
        = ∫ p, ‖CylinderFourier.velMonomial α p.2 * dsProfile f0 F σ p.1 p.2‖
            ∂(physProdMeasure d) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [profileIntegrandDeriv_def, norm_mul, norm_mixedChar, mul_one]
    rw [← ofReal_integral_norm_eq_lintegral_enorm hint, hnorm]
    exact ENNReal.ofReal_le_ofReal (hMb σ hσ')
  -- Tonelli
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hmeas.enorm]
  have hmono : (∫⁻ σ, (∫⁻ p, ‖profileIntegrandDeriv f0 F α k eta σ p‖ₑ ∂(physProdMeasure d))
        ∂(volume.restrict (Set.Icc t₀ t₁)))
      ≤ ∫⁻ _σ, ENNReal.ofReal Mb ∂(volume.restrict (Set.Icc t₀ t₁)) := by
    refine lintegral_mono_ae ?_
    have hIoc : ∀ᵐ σ ∂(volume.restrict (Set.Icc t₀ t₁)), σ ∈ Set.Ioc t₀ t₁ := by
      rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := t₀) (b := t₁))]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [hIoc] with σ hσ
    exact hinner σ hσ
  refine lt_of_le_of_lt hmono ?_
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top

/-! ## The integral representation -/

/-- **The competitor's coefficient is the integral of its own derivative** — blueprint item 19.25
at the route `MATH-R10-time-derivative-route` prescribes.

    a_α(t₁) k η − a_α(t₀) k η = ∫_{t₀}^{t₁} physCompetitorFamily (∂_σ g(σ)) α k η dσ .

No dominating function enters: the proof is FTC on each `(z,v)`-fibre followed by Fubini, and the
only estimate it spends is the uniform `L¹` bound.

Regime: every `d`, `K`, `L`, `α` with `2 ≤ K`, `5d + 6 ≤ K`, `2d + 4 ≤ L`, `|α| ≤ L` and
`d < 2(L − |α|)`; every `[t₀,t₁] ⊆ (0,T)` with `t₀ ≤ t₁`; every `k`, `η`. -/
theorem PhysicalCompetitor.physCompetitorFamily_sub_eq_intervalIntegral
    {W : LatticeVec d → ℂ} {T : ℝ} {K L : ℕ} {n0 : ℂ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : 2 ≤ K) (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L) {C_W : ℝ}
    (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hT0 : 0 ≤ T) {t₀ t₁ : ℝ} (hsub : Set.Icc t₀ t₁ ⊆ Set.Ico (0 : ℝ) T) (hle : t₀ ≤ t₁)
    {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCompetitorFamily (physProfile f0 F t₁) α k eta
        - physCompetitorFamily (physProfile f0 F t₀) α k eta
      = ∫ σ in t₀..t₁, physCompetitorFamily (dsProfile f0 F σ) α k eta := by
  classical
  have hLd : d < 2 * L := by
    have := hLf
    rw [physClassFloorL] at this
    omega
  have ht₀mem : t₀ ∈ Set.Ico (0 : ℝ) T := hsub ⟨le_rfl, hle⟩
  have ht₁mem : t₁ ∈ Set.Ico (0 : ℝ) T := hsub ⟨hle, le_rfl⟩
  -- the coefficient as a product integral
  set cc : ℂ := ((fourierModeNormalization d : ℝ) : ℂ) * (-1 : ℂ) ^ (∑ i, α i)
    * ((boxCoeffConst d : ℝ) : ℂ) with hcc
  have hrep : ∀ u : X d → EuclideanSpace ℝ (Fin d) → ℂ,
      Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial α p.2 * u p.1 p.2) (physProdMeasure d) →
      physCompetitorFamily u α k eta
        = cc * ∫ p, (CylinderFourier.velMonomial α p.2 * u p.1 p.2) * mixedChar k eta p
            ∂(physProdMeasure d) := by
    intro u hu
    have hpm : physMomentCoeff u α k eta
        = physCoeff (fun z v => CylinderFourier.velMonomial α v * u z v) k eta := rfl
    rw [physCompetitorFamily_apply, hpm, physCoeff_eq_prodIntegral hu k eta, hcc]
    ring
  -- the class facts at the two endpoints
  have hmemt : ∀ σ ∈ Set.Ico (0 : ℝ) T, Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * physProfile f0 F σ p.1 p.2) (physProdMeasure d) := by
    intro σ hσ
    have hσIcc : σ ∈ Set.Icc (0 : ℝ) T := ⟨hσ.1, hσ.2.le⟩
    exact integrable_physMoment_of_memPhysHkEll hα hslack (H.memPhysHkEll_physProfile hσIcc)
  have hmemd : ∀ σ ∈ Set.Ioo (0 : ℝ) T, Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * dsProfile f0 F σ p.1 p.2) (physProdMeasure d) := by
    intro σ hσ
    have hσIcc : σ ∈ Set.Icc (0 : ℝ) T := ⟨hσ.1.le, hσ.2.le⟩
    exact H.integrable_physMoment_dsProfile hK hLd hσ hα hslack
      (fun j => H.summable_norm_bareFieldCoeff hKf hLf hCW hW hσIcc σ j)
  -- FTC on each fibre, then Fubini
  have hfubini : ((∫ p, profileIntegrand f0 F α k eta t₁ p ∂(physProdMeasure d))
        - ∫ p, profileIntegrand f0 F α k eta t₀ p ∂(physProdMeasure d))
      = ∫ σ in t₀..t₁, (∫ p, profileIntegrandDeriv f0 F α k eta σ p ∂(physProdMeasure d)) := by
    refine integral_sub_integral_eq_intervalIntegral (μ := physProdMeasure d) hle
      (fun p => ?_) (fun p σ hσ => ?_)
      (H.integrable_profileIntegrandDeriv hK hKf hLf hCW hW hT0 hsub ht₁mem.2 ht₀mem.1 hα
        hslack k eta)
      (integrable_mul_mixedChar (u := fun z v =>
        CylinderFourier.velMonomial α v * physProfile f0 F t₀ z v) (hmemt t₀ ht₀mem) k eta)
      (integrable_mul_mixedChar (u := fun z v =>
        CylinderFourier.velMonomial α v * physProfile f0 F t₁ z v) (hmemt t₁ ht₁mem) k eta)
    · -- continuity on the closed interval, where `hC1` reaches the left endpoint
      simp only [profileIntegrand_def]
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) continuousOn_const
      exact (H.continuousOn_physProfile_time p.1 p.2).mono hsub
    · -- the derivative, on the open interval only
      have hσIco : σ ∈ Set.Ico (0 : ℝ) T := hsub ⟨hσ.1.le, hσ.2.le⟩
      have hσ' : σ ∈ Set.Ioo (0 : ℝ) T :=
        ⟨lt_of_le_of_lt ht₀mem.1 hσ.1, hσIco.2⟩
      exact ((hasDerivAt_physProfile_dsProfile H hσ' p.1 p.2).const_mul
        (CylinderFourier.velMonomial α p.2)).mul_const (mixedChar k eta p)
  -- translate both sides
  have hlhs : physCompetitorFamily (physProfile f0 F t₁) α k eta
      - physCompetitorFamily (physProfile f0 F t₀) α k eta
      = cc * ((∫ p, profileIntegrand f0 F α k eta t₁ p ∂(physProdMeasure d))
          - ∫ p, profileIntegrand f0 F α k eta t₀ p ∂(physProdMeasure d)) := by
    simp only [profileIntegrand_def]
    rw [hrep _ (hmemt t₁ ht₁mem), hrep _ (hmemt t₀ ht₀mem)]
    ring
  have hrhs : (∫ σ in t₀..t₁, physCompetitorFamily (dsProfile f0 F σ) α k eta)
      = cc * ∫ σ in t₀..t₁,
          (∫ p, profileIntegrandDeriv f0 F α k eta σ p ∂(physProdMeasure d)) := by
    have hcongr : (∫ σ in t₀..t₁, physCompetitorFamily (dsProfile f0 F σ) α k eta)
        = ∫ σ in t₀..t₁,
            cc * (∫ p, profileIntegrandDeriv f0 F α k eta σ p ∂(physProdMeasure d)) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun σ hσ => ?_)
      have hσ' : σ ∈ Set.Ioo (0 : ℝ) T := by
        rw [Set.uIoc_of_le hle] at hσ
        have hσIco : σ ∈ Set.Ico (0 : ℝ) T := hsub ⟨hσ.1.le, hσ.2⟩
        exact ⟨lt_of_le_of_lt ht₀mem.1 hσ.1, hσIco.2⟩
      have hval := hrep _ (hmemd σ hσ')
      simpa only [profileIntegrandDeriv_def] using hval
    rw [hcongr]
    exact intervalIntegral.integral_const_mul cc
      (fun σ : ℝ => ∫ p, profileIntegrandDeriv f0 F α k eta σ p ∂(physProdMeasure d))
  rw [hlhs, hrhs, hfubini]

/-! ## The Lipschitz bound it yields -/

/-- The competitor's family is bounded by the `L¹` norm of its own moment, uniformly in the
frequency: both characters of the analysis map are unimodular. -/
theorem norm_physCompetitorFamily_le {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (α : Fin d → ℕ)
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * u p.1 p.2) (physProdMeasure d))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖physCompetitorFamily u α k eta‖
      ≤ fourierModeNormalization d * boxCoeffConst d
        * ∫ p, ‖CylinderFourier.velMonomial α p.2 * u p.1 p.2‖ ∂(physProdMeasure d) := by
  have hnu0 : (0 : ℝ) ≤ fourierModeNormalization d := fourierModeNormalization_nonneg d
  have hpm : physMomentCoeff u α k eta
      = physCoeff (fun z v => CylinderFourier.velMonomial α v * u z v) k eta := rfl
  have hbase := norm_physCoeff_le (u := fun z v => CylinderFourier.velMonomial α v * u z v) hu
    k eta
  rw [physCompetitorFamily_apply, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hnu0, norm_pow, norm_neg, norm_one, one_pow, mul_one, hpm]
  calc fourierModeNormalization d
        * ‖physCoeff (fun z v => CylinderFourier.velMonomial α v * u z v) k eta‖
      ≤ fourierModeNormalization d
          * (boxCoeffConst d
            * ∫ p, ‖CylinderFourier.velMonomial α p.2 * u p.1 p.2‖ ∂(physProdMeasure d)) :=
        mul_le_mul_of_nonneg_left hbase hnu0
    _ = fourierModeNormalization d * boxCoeffConst d
          * ∫ p, ‖CylinderFourier.velMonomial α p.2 * u p.1 p.2‖ ∂(physProdMeasure d) := by ring

/-- **The competitor's coefficient is Lipschitz in time, uniformly in the frequency.**

An immediate consequence of the integral representation and the uniform `L¹` bound, and the reason
`Limit.UnregProfileSolutionOn`'s time-continuity is free rather than a separate argument: a
function whose increment is an integral of a bounded integrand moves at most linearly.

Regime: every `d`, `K`, `L`, `α` with `2 ≤ K`, `5d + 6 ≤ K`, `2d + 4 ≤ L`, `|α| ≤ L` and
`d < 2(L − |α|)`; every horizon `0 ≤ T`.  The constant is bound **before** the times and the
frequency. -/
theorem PhysicalCompetitor.exists_lipschitz_physCompetitorFamily {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : 2 ≤ K) (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L) {C_W : ℝ}
    (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hT0 : 0 ≤ T) {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i)) :
    ∃ Lip : ℝ, 0 ≤ Lip ∧ ∀ t₀ t₁ : ℝ, Set.Icc t₀ t₁ ⊆ Set.Ico (0 : ℝ) T → t₀ ≤ t₁ →
      ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
        ‖physCompetitorFamily (physProfile f0 F t₁) α k eta
            - physCompetitorFamily (physProfile f0 F t₀) α k eta‖ ≤ Lip * (t₁ - t₀) := by
  classical
  have hLd : d < 2 * L := by
    have := hLf
    rw [physClassFloorL] at this
    omega
  obtain ⟨Mb, hMb0, hMb⟩ := H.exists_bound_integral_dsProfile hK hKf hLf hCW hW hT0 hα hslack
  have hnu0 : (0 : ℝ) ≤ fourierModeNormalization d := fourierModeNormalization_nonneg d
  have hbc0 : (0 : ℝ) ≤ boxCoeffConst d := boxCoeffConst_nonneg d
  refine ⟨fourierModeNormalization d * boxCoeffConst d * Mb, by positivity, ?_⟩
  intro t₀ t₁ hsub hle k eta
  have hrep := H.physCompetitorFamily_sub_eq_intervalIntegral hK hKf hLf hCW hW hT0 hsub hle
    hα hslack k eta
  have hbound : ∀ σ ∈ Set.uIoc t₀ t₁,
      ‖physCompetitorFamily (dsProfile f0 F σ) α k eta‖
        ≤ fourierModeNormalization d * boxCoeffConst d * Mb := by
    intro σ hσ
    have hσ' : σ ∈ Set.Ioo (0 : ℝ) T := by
      rw [Set.uIoc_of_le hle] at hσ
      have hσIco : σ ∈ Set.Ico (0 : ℝ) T := hsub ⟨hσ.1.le, hσ.2⟩
      have ht₀0 : (0 : ℝ) ≤ t₀ := (hsub ⟨le_rfl, hle⟩).1
      exact ⟨lt_of_le_of_lt ht₀0 hσ.1, hσIco.2⟩
    have hσIcc : σ ∈ Set.Icc (0 : ℝ) T := ⟨hσ'.1.le, hσ'.2.le⟩
    have hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial α p.2 * dsProfile f0 F σ p.1 p.2) (physProdMeasure d) :=
      H.integrable_physMoment_dsProfile hK hLd hσ' hα hslack
        (fun j => H.summable_norm_bareFieldCoeff hKf hLf hCW hW hσIcc σ j)
    refine (norm_physCompetitorFamily_le α hu k eta).trans ?_
    exact mul_le_mul_of_nonneg_left (hMb σ hσ') (by positivity)
  rw [hrep]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t₁ - t₀)] at hnorm

end

end Limit

end LandauDamping
