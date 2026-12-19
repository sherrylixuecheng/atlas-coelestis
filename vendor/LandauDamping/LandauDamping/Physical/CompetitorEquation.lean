import LandauDamping.Physical.PsiContinuity

/-!
# `eq:unreg-profile` at a physical competitor — `heqn`

This is blueprint item 19.30, and the close of Layer D.  Every piece is now in place:

* the **right-hand side** is what the competitor's family of the profile's time derivative is
  (`Limit.physCompetitorFamily_dsProfile`);
* the **left-hand side** is the integral of that right-hand side
  (`Limit.PhysicalCompetitor.physCompetitorFamily_sub_eq_intervalIntegral`), by FTC on each fibre
  and Fubini — the route `MATH-R10-time-derivative-route` prescribes after the approved
  domination route turned out to be unavailable;
* the right-hand side is **continuous** in time
  (`Limit.PhysicalCompetitor.continuousOn_physCompetitorFamily_dsProfile`).

The second half of the fundamental theorem of calculus turns those three into the derivative
statement, on a neighbourhood of any interior horizon time.

## Why a neighbourhood and not the whole horizon

The integral representation is proved for a closed subinterval of the **open** horizon — that is
where the competitor's equation holds — so the derivative is read at an interior point through an
interval `(t/2, (t+T)/2)` chosen around it.  `Limit.UnregProfileSolutionOn.heqn` asserts the
equation on exactly that open interval, so nothing is lost.

## Regime

Every `d`, `K`, `L`, `α` with `2 ≤ K`, the class floors `5d + 6 ≤ K`, `2d + 4 ≤ L`, `|α| ≤ L` and
`d < 2(L − |α|)`; every `t ∈ (0, T)`; every `k`, `η`.  The kernel hypothesis is `cleanLD.tex`'s
own `|Ŵ(k)| ≤ C_w|k|^{-2}`.  No smallness, no Gevrey, no `ε`.

## Fidelity

Blueprint item 19.30: `eq:unreg-profile` at the competitor, pointwise in `(k, η)`, on the open
horizon and at a retained multi-index — exactly `Limit.UnregProfileSolutionOn.heqn`'s shape.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- **`eq:unreg-profile` at a physical competitor** — blueprint item 19.30.

    d/dσ [ a_α(σ, k, η) ]|_{σ = t}
      = −(shearDot t 𝓔(t) (gradVCoeff f̂⁰ α)) k η − unregQuad W t (a t) α k η ,

with `a σ = physCompetitorFamily (physProfile f⁰ F σ)` the competitor's own velocity-moment
family and `f̂⁰ = analyticMomentFamilyOfSchwartz (velocityDilate f⁰)` the machinery's equilibrium
family read at the dilate (amendment A10′).

Regime: every `d`, `K`, `L`, `α` with `2 ≤ K`, `5d + 6 ≤ K`, `2d + 4 ≤ L`, `|α| ≤ L` and
`d < 2(L − |α|)`; every `t ∈ (0, T)`; every `k`, `η`. -/
theorem PhysicalCompetitor.hasDerivAt_physCompetitorFamily {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : 2 ≤ K) (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L) {C_W : ℝ}
    (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun σ : ℝ => physCompetitorFamily (physProfile f0 F σ) α k eta)
      (-(shearDot t (bareFieldCoeff W (physCompetitorFamily (physProfile f0 F t) 0) t)
            (gradVCoeff (analyticMomentFamilyOfSchwartz (velocityDilate f0)) α)) k eta
        - unregQuad W t (physCompetitorFamily (physProfile f0 F t)) α k eta) t := by
  classical
  have hT0 : (0 : ℝ) ≤ T := le_trans ht.1.le ht.2.le
  have hLd : d < 2 * L := by
    have := hLf
    rw [physClassFloorL] at this
    omega
  -- an interval around `t`, inside the open horizon
  set a : ℝ := t / 2 with ha
  set b : ℝ := (t + T) / 2 with hb
  have hat : a < t := by rw [ha]; linarith [ht.1]
  have ha0 : 0 < a := by rw [ha]; linarith [ht.1]
  have htb : t < b := by rw [hb]; linarith [ht.2]
  have hbT : b < T := by rw [hb]; linarith [ht.2]
  have hIoo : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) T := fun x hx =>
    ⟨lt_trans ha0 hx.1, lt_trans hx.2 hbT⟩
  -- the right-hand side, as a function of time
  set Psi : ℝ → ℂ := fun σ => physCompetitorFamily (dsProfile f0 F σ) α k eta with hPsi
  have hcontPsi : ContinuousOn Psi (Set.Ioo (0 : ℝ) T) :=
    H.continuousOn_physCompetitorFamily_dsProfile hK hKf hLf hCW hW hT0 hα hslack k eta
  have hmemnhds : Set.Ioo (0 : ℝ) T ∈ nhds t := isOpen_Ioo.mem_nhds ht
  have hcontAt : ContinuousAt Psi t := hcontPsi.continuousAt hmemnhds
  -- interval integrability on `[a, b]`
  have hsubab : Set.uIcc a t ⊆ Set.Ioo (0 : ℝ) T := by
    rw [Set.uIcc_of_le (by linarith : a ≤ t)]
    intro x hx
    exact ⟨lt_of_lt_of_le ha0 hx.1, lt_of_le_of_lt hx.2 ht.2⟩
  have hII : IntervalIntegrable Psi volume a t :=
    (hcontPsi.mono hsubab).intervalIntegrable
  have hmeasAt : StronglyMeasurableAtFilter Psi (nhds t) :=
    hcontPsi.stronglyMeasurableAtFilter isOpen_Ioo t ht
  -- the fundamental theorem of calculus, second half
  have hFTC : HasDerivAt (fun s : ℝ => ∫ σ in a..s, Psi σ) (Psi t) t :=
    intervalIntegral.integral_hasDerivAt_right hII hmeasAt hcontAt
  have hshift : HasDerivAt
      (fun s : ℝ => physCompetitorFamily (physProfile f0 F a) α k eta + ∫ σ in a..s, Psi σ)
      (Psi t) t := hFTC.const_add _
  -- the integral representation identifies the two functions near `t`
  have heventually : (fun σ : ℝ => physCompetitorFamily (physProfile f0 F σ) α k eta)
      =ᶠ[nhds t]
      fun s : ℝ => physCompetitorFamily (physProfile f0 F a) α k eta + ∫ σ in a..s, Psi σ := by
    filter_upwards [isOpen_Ioo.mem_nhds (Set.mem_Ioo.mpr ⟨hat, htb⟩)] with s hs
    have hsub : Set.Icc a s ⊆ Set.Ioo (0 : ℝ) T := fun x hx =>
      ⟨lt_of_lt_of_le ha0 hx.1, lt_of_le_of_lt (le_trans hx.2 hs.2.le) hbT⟩
    have hrep := H.physCompetitorFamily_sub_eq_intervalIntegral hK hKf hLf hCW hW hT0 (hsub.trans Set.Ioo_subset_Ico_self)
      hs.1.le hα hslack k eta
    rw [hPsi]
    linear_combination hrep
  -- transport the derivative and name the right-hand side
  have hres : HasDerivAt (fun σ : ℝ => physCompetitorFamily (physProfile f0 F σ) α k eta)
      (Psi t) t := hshift.congr_of_eventuallyEq heventually
  have hvalue : Psi t
      = -(shearDot t (bareFieldCoeff W (physCompetitorFamily (physProfile f0 F t) 0) t)
            (gradVCoeff (analyticMomentFamilyOfSchwartz (velocityDilate f0)) α)) k eta
        - unregQuad W t (physCompetitorFamily (physProfile f0 F t)) α k eta := by
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
    rw [hPsi]
    exact physCompetitorFamily_dsProfile H hK hLd ht hα hslack
      (fun j => H.summable_norm_bareFieldCoeff hKf hLf hCW hW htIcc t j) k eta
  rwa [hvalue] at hres

end

end Limit

end LandauDamping
