import LandauDamping.Physical.ProfileDerivBound
import LandauDamping.Physical.FTCFubini

/-!
# The profile and its time derivative are jointly measurable

Fubini on `[t₀,t₁] × Q_d × ℝ^d` — the second half of the FTC–Fubini route
(`MATH-R10-time-derivative-route`) — asks for the integrand and its time derivative to be
**jointly** measurable, and the competitor supplies only `C¹` regularity on `[0,T) × 𝕋^d × ℝ^d`.

This module converts the one into the other.

* `Limit.profileIntegrand` / `Limit.profileIntegrandDeriv` — the integrand whose `p`-integral is
  `Limit.physMomentCoeff` of the profile, and its time derivative.
* `Limit.PhysicalCompetitor.continuousOn_profileIntegrand_shift` — the integrand, **shifted
  forward in time by `a`**, is continuous on `[t₀,t₁] × Q_d × ℝ^d` as long as `t₁ + a < T`.  The
  shift parameter is what `LandauDamping.aestronglyMeasurable_deriv_prod` needs: it recovers the
  derivative as a limit of forward difference quotients, and every quotient must stay inside the
  region where the competitor is known to be `C¹`.
* `Limit.PhysicalCompetitor.aestronglyMeasurable_profileIntegrandDeriv` — the derivative is
  jointly measurable, being that limit.

## Why the forward step is a parameter and not fixed

`cleanLD.tex` asserts `C¹` on the **half-open** `[t₁,t₂)`, so a difference quotient at a time near
the right endpoint can leave the region.  Choosing the step from the horizon —
`c := (T − t₁)/2` at the caller — keeps every quotient inside it, and the limit only ever sees the
tail of the sequence anyway.

## Regime

Every `d`, `K`, `L`, `α`, `k`, `η`; `0 ≤ t₀ ≤ t₁ < T` and a forward step `0 ≤ a` with
`t₁ + a < T`.  No smallness, no Gevrey, no `ε`.

## Fidelity

Helpers; no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The integrand -/

/-- **The integrand of `Limit.physMomentCoeff` at the profile**: the velocity weight, the profile,
and the joint analysis character, as one function of `(σ, (z, v))`. -/
def profileIntegrand (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ) (α : Fin d → ℕ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (p : X d × EuclideanSpace ℝ (Fin d)) : ℂ :=
  CylinderFourier.velMonomial α p.2 * physProfile f0 F σ p.1 p.2 * mixedChar k eta p

theorem profileIntegrand_def (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ) (α : Fin d → ℕ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (p : X d × EuclideanSpace ℝ (Fin d)) :
    profileIntegrand f0 F α k eta σ p
      = CylinderFourier.velMonomial α p.2 * physProfile f0 F σ p.1 p.2 * mixedChar k eta p := rfl

/-- The same with the profile's time derivative in place of the profile. -/
def profileIntegrandDeriv (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ) (α : Fin d → ℕ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (p : X d × EuclideanSpace ℝ (Fin d)) : ℂ :=
  CylinderFourier.velMonomial α p.2 * dsProfile f0 F σ p.1 p.2 * mixedChar k eta p

theorem profileIntegrandDeriv_def (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ) (α : Fin d → ℕ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (p : X d × EuclideanSpace ℝ (Fin d)) :
    profileIntegrandDeriv f0 F α k eta σ p
      = CylinderFourier.velMonomial α p.2 * dsProfile f0 F σ p.1 p.2 * mixedChar k eta p := rfl

/-! ## Continuity of the shifted integrand -/

/-- **The time-shifted integrand is continuous on the horizon strip.**

The free-transport characteristic `(σ, z, v) ↦ (σ + a, z + (σ+a)·v, v)` is continuous and maps
`[t₀,t₁] × Q_d × ℝ^d` into the region `[0,T) × 𝕋^d × ℝ^d` on which
`Limit.PhysicalCompetitor.hC1` asserts `C¹` regularity, provided `0 ≤ t₀`, `0 ≤ a` and
`t₁ + a < T`.

Regime: as stated; `a = 0` is the unshifted integrand. -/
theorem PhysicalCompetitor.continuousOn_profileIntegrand_shift {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    {t₀ t₁ a : ℝ} (ht₀ : 0 ≤ t₀) (ha0 : 0 ≤ a) (ha : t₁ + a < T) (α : Fin d → ℕ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn
      (fun q : ℝ × (X d × EuclideanSpace ℝ (Fin d)) => profileIntegrand f0 F α k eta (q.1 + a) q.2)
      (Set.Icc t₀ t₁ ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) := by
  classical
  -- the characteristic, as a continuous map
  have hEX : Continuous
      (fun q : ℝ × (X d × EuclideanSpace ℝ (Fin d)) => euclideanToX q.2.2) :=
    (euclideanToXL d).continuous.comp (continuous_snd.comp continuous_snd)
  have hchar : Continuous
      (fun q : ℝ × (X d × EuclideanSpace ℝ (Fin d)) =>
        ((q.1 + a, q.2.1 + (q.1 + a) • euclideanToX q.2.2, q.2.2) :
          ℝ × X d × EuclideanSpace ℝ (Fin d))) :=
    (continuous_fst.add continuous_const).prodMk
      (((continuous_fst.comp continuous_snd).add
          ((continuous_fst.add continuous_const).smul hEX)).prodMk
        (continuous_snd.comp continuous_snd))
  have hmaps : Set.MapsTo
      (fun q : ℝ × (X d × EuclideanSpace ℝ (Fin d)) =>
        ((q.1 + a, q.2.1 + (q.1 + a) • euclideanToX q.2.2, q.2.2) :
          ℝ × X d × EuclideanSpace ℝ (Fin d)))
      (Set.Icc t₀ t₁ ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d))))
      (Set.Ico (0 : ℝ) T ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) := by
    intro q hq
    refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
    · have := hq.1.1
      linarith
    · have := hq.1.2
      linarith
  have hF : ContinuousOn
      (fun q : ℝ × (X d × EuclideanSpace ℝ (Fin d)) =>
        F (q.1 + a) (q.2.1 + (q.1 + a) • euclideanToX q.2.2) q.2.2)
      (Set.Icc t₀ t₁ ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) :=
    (H.hC1.continuousOn).comp hchar.continuousOn hmaps
  -- the remaining factors are globally continuous
  have hf0 : Continuous
      (fun q : ℝ × (X d × EuclideanSpace ℝ (Fin d)) => f0 q.2.2) :=
    f0.continuous.comp (continuous_snd.comp continuous_snd)
  have hvel : Continuous
      (fun q : ℝ × (X d × EuclideanSpace ℝ (Fin d)) =>
        CylinderFourier.velMonomial α q.2.2) :=
    (continuous_velMonomial α).comp (continuous_snd.comp continuous_snd)
  have hchr : Continuous
      (fun q : ℝ × (X d × EuclideanSpace ℝ (Fin d)) => mixedChar k eta q.2) :=
    (continuous_mixedChar k eta).comp continuous_snd
  have hprof : ContinuousOn
      (fun q : ℝ × (X d × EuclideanSpace ℝ (Fin d)) => physProfile f0 F (q.1 + a) q.2.1 q.2.2)
      (Set.Icc t₀ t₁ ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) :=
    hF.sub hf0.continuousOn
  exact (hvel.continuousOn.mul hprof).mul hchr.continuousOn

/-- The a.e.-measurable form of the previous statement, against the product measure the FTC–Fubini
lemma uses. -/
theorem PhysicalCompetitor.aestronglyMeasurable_profileIntegrand_shift {W : LatticeVec d → ℂ}
    {T : ℝ} {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    {t₀ t₁ a : ℝ} (ht₀ : 0 ≤ t₀) (ha0 : 0 ≤ a) (ha : t₁ + a < T) (α : Fin d → ℕ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable
      (fun q : ℝ × (X d × EuclideanSpace ℝ (Fin d)) => profileIntegrand f0 F α k eta (q.1 + a) q.2)
      ((volume.restrict (Set.Icc t₀ t₁)).prod (physProdMeasure d)) := by
  have hms : MeasurableSet
      (Set.Icc t₀ t₁ ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) :=
    measurableSet_Icc.prod MeasurableSet.univ
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (H.continuousOn_profileIntegrand_shift ht₀ ha0 ha α k eta).aestronglyMeasurable hms

/-! ## The derivative is jointly measurable -/

/-- **The profile's time derivative is jointly measurable**, as a limit of forward difference
quotients of the jointly continuous integrand.  The forward step `(T − t₁)/2` keeps every quotient
inside `[0, T)`, where the competitor is `C¹`.

Regime: every `d`, `K`, `L`, `α`, `k`, `η`; `0 ≤ t₀`, `t₁ < T`, and `[t₀,t₁] ⊆ (0, T)`. -/
theorem PhysicalCompetitor.aestronglyMeasurable_profileIntegrandDeriv {W : LatticeVec d → ℂ}
    {T : ℝ} {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    {t₀ t₁ : ℝ} (hsub : Set.Icc t₀ t₁ ⊆ Set.Ico (0 : ℝ) T) (ht₁ : t₁ < T) (ht₀ : 0 ≤ t₀)
    (α : Fin d → ℕ) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable
      (fun q : ℝ × (X d × EuclideanSpace ℝ (Fin d)) => profileIntegrandDeriv f0 F α k eta q.1 q.2)
      ((volume.restrict (Set.Icc t₀ t₁)).prod (physProdMeasure d)) := by
  classical
  set c : ℝ := (T - t₁) / 2 with hc
  have hc0 : 0 < c := by
    rw [hc]
    linarith
  refine aestronglyMeasurable_deriv_prod (G := fun σ p => profileIntegrand f0 F α k eta σ p)
    (G' := fun σ p => profileIntegrandDeriv f0 F α k eta σ p) hc0 (fun n => ?_) ?_ ?_
  · have hstep0 : (0 : ℝ) ≤ c / ((n : ℝ) + 1) := by positivity
    have hstepc : c / ((n : ℝ) + 1) ≤ c := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      calc c / ((n : ℝ) + 1) ≤ c / 1 :=
            div_le_div_of_nonneg_left hc0.le zero_lt_one hden
        _ = c := by ring
    have hlt : t₁ + c / ((n : ℝ) + 1) < T := by
      have : t₁ + c < T := by rw [hc]; linarith
      linarith
    exact H.aestronglyMeasurable_profileIntegrand_shift ht₀ hstep0 hlt α k eta
  · have h := H.aestronglyMeasurable_profileIntegrand_shift (t₀ := t₀) (t₁ := t₁) (a := 0)
      ht₀ le_rfl (by linarith) α k eta
    refine h.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [add_zero]
  · intro p σ hσ
    have hσIco : σ ∈ Set.Ico (0 : ℝ) T := hsub ⟨hσ.1.le, hσ.2.le⟩
    have hσ' : σ ∈ Set.Ioo (0 : ℝ) T := ⟨lt_of_le_of_lt ht₀ hσ.1, hσIco.2⟩
    have hd := hasDerivAt_physProfile_dsProfile H hσ' p.1 p.2
    have h1 := (hd.const_mul (CylinderFourier.velMonomial α p.2)).mul_const (mixedChar k eta p)
    exact h1

end

end Limit

end LandauDamping
