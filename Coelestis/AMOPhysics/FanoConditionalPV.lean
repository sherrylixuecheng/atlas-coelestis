import Coelestis.AMOPhysics.FanoGeneralDrive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# AM-28 · Finite-band Fano response with symmetric principal values

One real discrete level couples to one continuum on the finite band `[a, b]`.
The coupling `c` and the independent continuum drive `τ` are continuous.
At the interior observation energy `x`, the real parts for `c²` and `c τ`
are specified by their symmetric principal values. The Poisson limit of
`τ²` supplies its contribution to absorption.

An Abel-weighted primitive gives the real boundary limit on the symmetric
core, with ordinary dominated convergence on the separated tails.
The driven equations then give the normalized Fano profile and outgoing
amplitude at nonzero on-shell continuum drive, and the raw Lorentzian
at zero direct drive. The driven response assumes nonzero on-shell
coupling. See Fano (1961), Sec. 2, Eqs. (19)–(21).

Catalogue: AM-28. Boundary and response proofs by GPT-6.2 Sol medium,
using the general-drive existence theorem by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- The symmetric principal-value prescription on a finite continuum band. -/
def fanoFiniteBandPV (a b x : ℝ) (g : ℝ → ℝ) (P : ℝ) : Prop :=
  Tendsto (fun s : ℝ =>
    (∫ u in a..x - s, g u / (x - u)) + ∫ u in x + s..b, g u / (x - u))
    (𝓝[>] 0) (𝓝 P)

/-- The Abel weight for the symmetric real Cauchy boundary integral. -/
private noncomputable def fanoAbelWeight (r s : ℝ) : ℝ :=
  s ^ 2 / (s ^ 2 + r ^ 2)

/-- Derivative of the Abel weight in the separation variable. -/
private noncomputable def fanoAbelKernel (r s : ℝ) : ℝ :=
  (2 * s * r ^ 2) / (s ^ 2 + r ^ 2) ^ 2

private theorem fano_hasDerivAt_abel_weight (r s : ℝ) (hr : 0 < r) :
    HasDerivAt (fanoAbelWeight r) (fanoAbelKernel r s) s := by
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, mul_one] using
      (hasDerivAt_id s).fun_pow 2
  have hden : s ^ 2 + r ^ 2 ≠ 0 := by positivity
  unfold fanoAbelWeight fanoAbelKernel
  convert hsq.div (hsq.add_const (r ^ 2)) hden using 1
  ring

private theorem fano_continuous_abel_weight (r : ℝ) (hr : 0 < r) :
    Continuous (fanoAbelWeight r) :=
  continuous_iff_continuousAt.mpr
    (fun s => (fano_hasDerivAt_abel_weight r s hr).continuousAt)

private theorem fano_continuous_abel_kernel (r : ℝ) (hr : 0 < r) :
    Continuous (fanoAbelKernel r) := by
  unfold fanoAbelKernel
  exact ((continuous_const.mul continuous_id).mul continuous_const).div
    (((continuous_id.pow 2).add continuous_const).pow 2) (fun s => by
      change (s ^ 2 + r ^ 2) ^ 2 ≠ 0
      exact pow_ne_zero _ (by positivity))

/-- Integrate the Abel-regularized derivative of a continuous primitive on the closed
half-interval. Only the regularized derivative is required to be integrable. -/
private theorem fano_abel_weighted_primitive (D r : ℝ) (F h : ℝ → ℝ)
    (hD : 0 < D) (hr : 0 < r) (hF : ContinuousOn F (Icc 0 D))
    (hderiv : ∀ s ∈ Ioo 0 D, HasDerivAt F (h s) s)
    (hweight : IntervalIntegrable (fun s => h s * fanoAbelWeight r s) volume 0 D) :
    (∫ s in 0..D, h s * fanoAbelWeight r s) =
      F D * fanoAbelWeight r D - ∫ s in 0..D, F s * fanoAbelKernel r s := by
  have hkernel : IntervalIntegrable (fun s => F s * fanoAbelKernel r s) volume 0 D :=
    (hF.mul (fano_continuous_abel_kernel r hr).continuousOn).intervalIntegrable_of_Icc hD.le
  have hprod := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hD.le
    (hF.mul (fano_continuous_abel_weight r hr).continuousOn)
    (fun s hs => (hderiv s hs).mul (fano_hasDerivAt_abel_weight r s hr))
    (hweight.add hkernel)
  rw [intervalIntegral.integral_add hweight hkernel] at hprod
  have hzero : fanoAbelWeight r 0 = 0 := by simp [fanoAbelWeight]
  simp only [Pi.mul_apply, hzero, mul_zero, sub_zero] at hprod
  linarith

/-- Kernel mass on an ordered interval, written as its endpoint weights. -/
private theorem fano_abel_kernel_mass (r a b : ℝ) (hr : 0 < r) (hab : a ≤ b) :
    (∫ s in a..b, fanoAbelKernel r s) = fanoAbelWeight r b - fanoAbelWeight r a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fano_continuous_abel_weight r hr).continuousOn
    (fun s _ => fano_hasDerivAt_abel_weight r s hr)
    ((fano_continuous_abel_kernel r hr).intervalIntegrable a b)


private theorem fano_abel_weight_le_one (r s : ℝ) (hr : 0 < r) :
    fanoAbelWeight r s ≤ 1 := by
  unfold fanoAbelWeight
  exact (div_le_one (by positivity : 0 < s ^ 2 + r ^ 2)).2
    (le_add_of_nonneg_right (sq_nonneg r))

private theorem fano_abel_weight_tendsto (s : ℝ) (hs : 0 < s) :
    Tendsto (fun r => fanoAbelWeight r s) (𝓝[>] 0) (𝓝 1) := by
  have hden : ContinuousAt (fun r : ℝ => s ^ 2 + r ^ 2) 0 :=
    ((continuous_const : Continuous (fun _ : ℝ => s ^ 2)).add (continuous_id.pow 2)).continuousAt
  have hC : ContinuousAt (fun r => fanoAbelWeight r s) 0 := by
    unfold fanoAbelWeight
    refine continuousAt_const.div hden ?_
    change s ^ 2 + (0 : ℝ) ^ 2 ≠ 0
    positivity
  have hz : fanoAbelWeight 0 s = 1 := by simp [fanoAbelWeight, hs.ne']
  simpa only [hz] using hC.tendsto.mono_left nhdsWithin_le_nhds

private theorem fano_abel_kernel_integral_bound (r a b C : ℝ) (F : ℝ → ℝ)
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) (hC : ∀ s ∈ Icc a b, |F s| ≤ C) :
    |∫ s in a..b, F s * fanoAbelKernel r s| ≤
      C * (fanoAbelWeight r b - fanoAbelWeight r a) := by
  have hK := fano_continuous_abel_kernel r hr
  have hprod : IntervalIntegrable (fun s => F s * fanoAbelKernel r s) volume a b :=
    (hF.mul hK.continuousOn).intervalIntegrable_of_Icc hab
  have hconst : IntervalIntegrable (fun s => C * fanoAbelKernel r s) volume a b :=
    (hK.intervalIntegrable a b).const_mul C
  calc
    |∫ s in a..b, F s * fanoAbelKernel r s| ≤ ∫ s in a..b, |F s * fanoAbelKernel r s| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ s in a..b, C * fanoAbelKernel r s := by
      apply intervalIntegral.integral_mono_on hab hprod.abs hconst
      intro s hs
      have hnonneg : 0 ≤ fanoAbelKernel r s := by
        have hs0 : 0 ≤ s := ha.trans hs.1
        unfold fanoAbelKernel
        positivity
      rw [abs_mul, abs_of_nonneg hnonneg]
      exact mul_le_mul_of_nonneg_right (hC s hs) hnonneg
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, fano_abel_kernel_mass r a b hr hab]

/-- The Abel kernel concentrates at the observation point. Its integral against a
primitive that is continuous and zero at that point tends to zero. -/
private theorem fano_abel_kernel_tendsto_zero (D : ℝ) (F : ℝ → ℝ) (hD : 0 < D)
    (hF : ContinuousOn F (Icc 0 D)) (hF0 : F 0 = 0) :
    Tendsto (fun r => ∫ s in 0..D, F s * fanoAbelKernel r s) (𝓝[>] 0) (𝓝 0) := by
  have h0 : (0 : ℝ) ∈ Icc 0 D := ⟨le_rfl, hD.le⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  obtain ⟨e, he, hsmall⟩ := Metric.continuousWithinAt_iff.1 (hF 0 h0) (ε / 2) (half_pos hε)
  let δ := min (e / 2) (D / 2)
  have hδ : 0 < δ := lt_min (half_pos he) (half_pos hD)
  have hδe : δ < e := (min_le_left (e / 2) (D / 2)).trans_lt (half_lt_self he)
  have hδD : δ ≤ D := (min_le_right (e / 2) (D / 2)).trans (half_le_self hD.le)
  have hnear : Icc (0 : ℝ) δ ⊆ Icc 0 D := fun _ hs => ⟨hs.1, hs.2.trans hδD⟩
  have hfar : Icc δ D ⊆ Icc 0 D := fun _ hs => ⟨hδ.le.trans hs.1, hs.2⟩
  have htailLimit : Tendsto (fun r => M * (fanoAbelWeight r D - fanoAbelWeight r δ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((fano_abel_weight_tendsto D hD).sub (fano_abel_weight_tendsto δ hδ)).const_mul M
  filter_upwards [self_mem_nhdsWithin, htailLimit.eventually_lt_const (half_pos hε)]
    with r (hr : 0 < r) htail
  have hsSmall (s : ℝ) (hs : s ∈ Icc 0 δ) : |F s| ≤ ε / 2 := by
    have hd : dist s 0 < e := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt hδe
    simpa only [hF0, Real.dist_eq, sub_zero] using (hsmall (hnear hs) hd).le
  have hnearInt : |∫ s in 0..δ, F s * fanoAbelKernel r s| ≤ ε / 2 := by
    have h := fano_abel_kernel_integral_bound r 0 δ (ε / 2) F hr le_rfl hδ.le (hF.mono hnear) hsSmall
    have hw0 : fanoAbelWeight r 0 = 0 := by simp [fanoAbelWeight]
    rw [hw0, sub_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (fano_abel_weight_le_one r δ hr)
      (half_pos hε).le).trans_eq (mul_one _))
  have hfarInt : |∫ s in δ..D, F s * fanoAbelKernel r s| ≤
      M * (fanoAbelWeight r D - fanoAbelWeight r δ) :=
    fano_abel_kernel_integral_bound r δ D M F hr hδ.le hδD (hF.mono hfar)
      (fun s hs => by simpa only [Real.norm_eq_abs] using hM s (hfar hs))
  have hK := fano_continuous_abel_kernel r hr
  have hiNear : IntervalIntegrable (fun s => F s * fanoAbelKernel r s) volume 0 δ :=
    ((hF.mono hnear).mul hK.continuousOn).intervalIntegrable_of_Icc hδ.le
  have hiFar : IntervalIntegrable (fun s => F s * fanoAbelKernel r s) volume δ D :=
    ((hF.mono hfar).mul hK.continuousOn).intervalIntegrable_of_Icc hδD
  rw [Real.dist_eq, sub_zero, ← intervalIntegral.integral_add_adjacent_intervals hiNear hiFar]
  exact (abs_add_le _ _).trans_lt ((add_le_add hnearInt hfarInt).trans_lt (by linarith))

/-- A continuous primitive extending to zero, together with the regularized
integrability inherited from the Cauchy numerator, recovers the local
principal-value primitive in the limit. No unweighted absolute integrability
of its derivative is used. -/
private theorem fano_abel_tendsto_primitive (D : ℝ) (F h : ℝ → ℝ) (hD : 0 < D)
    (hF : ContinuousOn F (Icc 0 D)) (hF0 : F 0 = 0)
    (hderiv : ∀ s ∈ Ioo 0 D, HasDerivAt F (h s) s)
    (hweight : ∀ r : ℝ, 0 < r →
      IntervalIntegrable (fun s => h s * fanoAbelWeight r s) volume 0 D) :
    Tendsto (fun r => ∫ s in 0..D, h s * fanoAbelWeight r s) (𝓝[>] 0) (𝓝 (F D)) := by
  have hRawLimit := ((fano_abel_weight_tendsto D hD).const_mul (F D)).sub
    (fano_abel_kernel_tendsto_zero D F hD hF hF0)
  have hlim : Tendsto (fun r => F D * fanoAbelWeight r D -
      ∫ s in 0..D, F s * fanoAbelKernel r s) (𝓝[>] 0) (𝓝 (F D)) := by
    simpa using hRawLimit
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (fano_abel_weighted_primitive D r F h hD hr hF hderiv (hweight r hr)).symm

/-- A convergent improper integral of a function continuous away from zero gives
the continuous primitive required by the Abel limit. -/
private theorem fano_abel_of_improper_secant (D L : ℝ) (h : ℝ → ℝ) (hD : 0 < D)
    (hh : ContinuousOn h (Ioi 0))
    (hPV : Tendsto (fun s : ℝ => ∫ u in s..D, h u) (𝓝[>] 0) (𝓝 L))
    (hweight : ∀ r : ℝ, 0 < r →
      IntervalIntegrable (fun s => h s * fanoAbelWeight r s) volume 0 D) :
    Tendsto (fun r => ∫ s in 0..D, h s * fanoAbelWeight r s) (𝓝[>] 0) (𝓝 L) := by
  let F (s : ℝ) : ℝ := if s = 0 then 0 else L - ∫ u in s..D, h u
  have hF0 : F 0 = 0 := by simp [F]
  have hFD : F D = L := by simp [F, hD.ne']
  have hFderiv (s : ℝ) (hs : 0 < s) (hsD : s ≤ D) : HasDerivAt F (h s) s := by
    have hcont : ContinuousAt h s := hh.continuousAt (Ioi_mem_nhds hs)
    have hIncluded : Icc s D ⊆ Ioi (0 : ℝ) := fun _ ht => hs.trans_le ht.1
    have hInt : IntervalIntegrable h volume s D :=
      (hh.mono hIncluded).intervalIntegrable_of_Icc hsD
    have hmeas := ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hh s hs (μ := volume)
    have hJ := intervalIntegral.integral_hasDerivAt_left hInt hmeas hcont
    have heq : (fun t => L - ∫ u in t..D, h u) =ᶠ[𝓝 s] F := by
      filter_upwards [Ioi_mem_nhds hs] with t (ht : 0 < t)
      simp [F, ht.ne']
    simpa only [neg_neg] using (hJ.const_sub L).congr_of_eventuallyEq heq.symm
  have hFRight : ContinuousWithinAt F (Ioi 0) 0 := by
    have hlim : Tendsto (fun t => L - ∫ u in t..D, h u) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := L)).sub hPV
    have heq : (fun t => L - ∫ u in t..D, h u) =ᶠ[𝓝[>] 0] F := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [F, ht.ne']
    change Tendsto F (𝓝[>] 0) (𝓝 (F 0))
    simpa only [hF0] using hlim.congr' heq
  have hF : ContinuousOn F (Icc 0 D) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst s
      apply (continuousWithinAt_singleton.union hFRight).mono
      intro t ht
      rcases ht.1.eq_or_lt with e | htpos
      · exact Or.inl (Set.mem_singleton_iff.mpr e.symm)
      · exact Or.inr htpos
    · exact (hFderiv s (lt_of_le_of_ne hs.1 (Ne.symm hs0)) hs.2).continuousAt.continuousWithinAt
  simpa only [hFD] using fano_abel_tendsto_primitive D F h hD hF hF0
    (fun s hs => hFderiv s hs.1 hs.2.le) hweight

/-- The real symmetric part of the local Cauchy limit under existence of the
signed principal value, without absolute integrability of that secant. -/
theorem fano_local_real_cauchy_of_principal_value (x D L : ℝ) (g : ℝ → ℝ)
    (hD : 0 < D) (hg : Continuous g)
    (hPV : Tendsto (fun s : ℝ => ∫ u in s..D, (g (x - u) - g (x + u)) / u)
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => ∫ s in 0..D, (g (x - s) - g (x + s)) * s / (s ^ 2 + r ^ 2))
      (𝓝[>] 0) (𝓝 L) := by
  let N (s : ℝ) := g (x - s) - g (x + s)
  let h (s : ℝ) := N s / s
  have hN : Continuous N :=
    (hg.comp (continuous_const.sub continuous_id)).sub (hg.comp (continuous_const.add continuous_id))
  have hh : ContinuousOn h (Ioi 0) :=
    hN.continuousOn.div continuous_id.continuousOn (fun s hs => ne_of_gt hs)
  have hpair (r : ℝ) (hr : 0 < r) :
      (fun s => h s * fanoAbelWeight r s) = fun s => N s * s / (s ^ 2 + r ^ 2) := by
    funext s
    by_cases hs : s = 0
    · simp [hs, h, fanoAbelWeight]
    · have hden : s ^ 2 + r ^ 2 ≠ 0 := by positivity
      change N s / s * (s ^ 2 / (s ^ 2 + r ^ 2)) = N s * s / (s ^ 2 + r ^ 2)
      field_simp [hs, hden]
  have hweight (r : ℝ) (hr : 0 < r) :
      IntervalIntegrable (fun s => h s * fanoAbelWeight r s) volume 0 D := by
    rw [hpair r hr]
    exact ((hN.mul continuous_id).div ((continuous_id.pow 2).add continuous_const)
      (fun s => by
        change s ^ 2 + r ^ 2 ≠ 0
        positivity)).intervalIntegrable 0 D
  apply (fano_abel_of_improper_secant D L h hD hh hPV hweight).congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [hpair r hr]


private noncomputable def fanoRealKernel (r x : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  g u * (x - u) / ((x - u) ^ 2 + r ^ 2)

private theorem fano_real_kernel_continuous (r x : ℝ) (g : ℝ → ℝ)
    (hr : 0 < r) (hg : Continuous g) : Continuous (fanoRealKernel r x g) := by
  unfold fanoRealKernel
  refine (hg.mul (continuous_const.sub continuous_id)).div
    (((continuous_const.sub continuous_id).pow 2).add continuous_const) (fun u => ?_)
  change (x - u) ^ 2 + r ^ 2 ≠ 0
  positivity

private theorem fano_real_cauchy_tail (a b x : ℝ) (g : ℝ → ℝ)
    (hab : a ≤ b) (hg : Continuous g) (hgap : ∀ u ∈ Icc a b, u ≠ x) :
    Tendsto (fun r : ℝ => ∫ u in a..b, fanoRealKernel r x g u) (𝓝[>] 0)
      (𝓝 (∫ u in a..b, g u / (x - u))) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let G (u : ℝ) := g u / (x - u)
  have hne (u) (hu : u ∈ Icc a b) : x - u ≠ 0 := sub_ne_zero.mpr (hgap u hu).symm
  have hG : ContinuousOn G (Icc a b) :=
    hg.continuousOn.div (continuous_const.sub continuous_id).continuousOn hne
  have hInt : Integrable (fun u => ‖G u‖) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (hG.intervalIntegrable_of_Icc hab)).norm
  have hMeas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fanoRealKernel r x g) μ := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact (fano_real_kernel_continuous r x g hr hg).aestronglyMeasurable
  have hBound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂μ, ‖fanoRealKernel r x g u‖ ≤ ‖G u‖ := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc a b))]
      with u hu
    have hu' := hne u (Ioc_subset_Icc_self hu)
    have hden : (x - u) ^ 2 + r ^ 2 ≠ 0 := by positivity
    have hshape : fanoRealKernel r x g u = G u * fanoAbelWeight r (x - u) := by
      unfold fanoRealKernel fanoAbelWeight G
      field_simp [hu', hden]
    rw [hshape, norm_mul, Real.norm_eq_abs (fanoAbelWeight r (x - u)),
      abs_of_nonneg (by unfold fanoAbelWeight; positivity)]
    exact (mul_le_mul_of_nonneg_left (fano_abel_weight_le_one r (x - u) hr) (norm_nonneg _)).trans_eq
      (mul_one _)
  have hPoint : ∀ᵐ u ∂μ, Tendsto (fun r => fanoRealKernel r x g u) (𝓝[>] 0) (𝓝 (G u)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc a b))]
      with u hu
    have hu' := hne u (Ioc_subset_Icc_self hu)
    have hcont : ContinuousAt (fun r => fanoRealKernel r x g u) 0 := by
      unfold fanoRealKernel
      have hden : Continuous (fun r : ℝ => (x - u) ^ 2 + r ^ 2) :=
        continuous_const.add (continuous_id.pow 2)
      refine continuousAt_const.div hden.continuousAt ?_
      change (x - u) ^ 2 + (0 : ℝ) ^ 2 ≠ 0
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using pow_ne_zero 2 hu'
    have hzero : fanoRealKernel 0 x g u = G u := by
      unfold fanoRealKernel G
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      field_simp [hu']
    simpa only [hzero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u => ‖G u‖) hMeas hBound hInt hPoint
  simpa only [intervalIntegral.integral_of_le hab, μ, G] using hlim

private theorem fano_integral_symmetric_pair (f : ℝ → ℝ) (x l u : ℝ)
    (hleft : IntervalIntegrable f volume (x - u) (x - l))
    (hright : IntervalIntegrable f volume (x + l) (x + u)) :
    (∫ t in (x - u)..(x - l), f t) + (∫ t in (x + l)..(x + u), f t) =
      ∫ s in l..u, f (x - s) + f (x + s) := by
  have hl : IntervalIntegrable (fun s => f (x - s)) volume l u := by
    simpa only [sub_sub_cancel] using (hleft.comp_sub_left x).symm
  have hr : IntervalIntegrable (fun s => f (x + s)) volume l u := by
    simpa only [add_sub_cancel_left] using hright.comp_add_left x
  rw [intervalIntegral.integral_add hl hr, intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_add_left]

private theorem fano_real_cauchy_of_finite_band_pv (a b x P : ℝ) (g : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hg : Continuous g) (hPV : fanoFiniteBandPV a b x g P) :
    Tendsto (fun r : ℝ => ∫ u in a..b, fanoRealKernel r x g u) (𝓝[>] 0) (𝓝 P) := by
  let D := min (x - a) (b - x)
  let L := x - D
  let U := x + D
  let q (u : ℝ) := g u / (x - u)
  let leftTail := ∫ u in a..L, q u
  let rightTail := ∫ u in U..b, q u
  change Tendsto (fun s : ℝ =>
    (∫ u in a..x-s, q u) + ∫ u in x+s..b, q u) (𝓝[>] 0) (𝓝 P) at hPV
  have hD : 0 < D := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  have haL : a ≤ L := by
    have h := min_le_left (x-a) (b-x)
    dsimp [L, D]
    linarith
  have hUb : U ≤ b := by
    have h := min_le_right (x-a) (b-x)
    dsimp [U, D]
    linarith
  have hLx : L < x := sub_lt_self x hD
  have hxU : x < U := lt_add_of_pos_right x hD
  have hleftGap : ∀ u ∈ Icc a L, u ≠ x := fun _ hu => (hu.2.trans_lt hLx).ne
  have hrightGap : ∀ u ∈ Icc U b, u ≠ x := fun _ hu => (hxU.trans_le hu.1).ne'
  have hIntQ (s t : ℝ) (hst : s ≤ t) (hseparated : ∀ u ∈ Icc s t, u ≠ x) :
      IntervalIntegrable q volume s t :=
    (hg.continuousOn.div (continuous_const.sub continuous_id).continuousOn
      (fun u hu => sub_ne_zero.mpr (hseparated u hu).symm)).intervalIntegrable_of_Icc hst
  have hPV' : Tendsto (fun s : ℝ => ∫ u in s..D, (g (x - u) - g (x + u)) / u)
      (𝓝[>] 0) (𝓝 (P - leftTail - rightTail)) := by
    have hlim := (hPV.sub_const leftTail).sub_const rightTail
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_lt_nhds hD |>.filter_mono nhdsWithin_le_nhds]
      with s (hs : 0 < s) (hsD : s < D)
    have hLs : L ≤ x - s := sub_le_sub_left hsD.le x
    have hsU : x + s ≤ U := add_le_add_right hsD.le x
    have hIleft := hIntQ L (x - s) hLs (fun u hu => (hu.2.trans_lt (sub_lt_self x hs)).ne)
    have hIright := hIntQ (x + s) U hsU (fun u hu => ((lt_add_of_pos_right x hs).trans_le hu.1).ne')
    have hsplitL := intervalIntegral.integral_add_adjacent_intervals (hIntQ a L haL hleftGap) hIleft
    have hsplitU := intervalIntegral.integral_add_adjacent_intervals hIright (hIntQ U b hUb hrightGap)
    have hpair : (∫ u in L..x - s, q u) + (∫ u in x + s..U, q u) =
        ∫ u in s..D, (g (x - u) - g (x + u)) / u := by
      rw [fano_integral_symmetric_pair q x s D hIleft hIright]
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      simp only [q]
      rw [show x - (x - u) = u by ring, show x - (x + u) = -u by ring, div_neg, ← sub_eq_add_neg, ← sub_div]
    change ((∫ u in a..x - s, q u) + (∫ u in x + s..b, q u)) - leftTail - rightTail = _
    change (∫ u in a..L, q u) + _ = _ at hsplitL
    change _ + (∫ u in U..b, q u) = _ at hsplitU
    dsimp only [leftTail, rightTail]
    linarith
  have hcore := fano_local_real_cauchy_of_principal_value x D (P - leftTail - rightTail) g hD hg hPV'
  have hl := fano_real_cauchy_tail a L x g haL hg hleftGap
  have hu := fano_real_cauchy_tail U b x g hUb hg hrightGap
  have hlim : Tendsto (fun r : ℝ => (∫ u in a..L, fanoRealKernel r x g u) +
      (∫ u in 0..D, (g (x-u) - g (x+u)) * u / (u ^ 2 + r ^ 2)) +
      (∫ u in U..b, fanoRealKernel r x g u)) (𝓝[>] 0) (𝓝 P) := by
    have h := (hl.add hcore).add hu
    change Tendsto _ (𝓝[>] 0) (𝓝 (leftTail + (P-leftTail-rightTail) + rightTail)) at h
    rwa [show leftTail + (P-leftTail-rightTail) + rightTail = P by ring] at h
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let f := fanoRealKernel r x g
  have hf := fano_real_kernel_continuous r x g hr hg
  have hInt (l u : ℝ) : IntervalIntegrable f volume l u := hf.intervalIntegrable l u
  have hsplitL := intervalIntegral.integral_add_adjacent_intervals
    (hInt a L) (hInt L x)
  have hsplitR := intervalIntegral.integral_add_adjacent_intervals
    (hInt x U) (hInt U b)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hInt a x) (hInt x b)
  have hpair : (∫ u in L..x, f u) + (∫ u in x..U, f u) =
      ∫ u in 0..D, (g (x-u) - g (x+u)) * u / (u ^ 2 + r ^ 2) := by
    have h := fano_integral_symmetric_pair f x 0 D
      (by simpa only [sub_zero] using hInt L x)
      (by simpa only [add_zero] using hInt x U)
    rw [sub_zero, add_zero] at h
    rw [h]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [f, fanoRealKernel]
    rw [show x - (x - u) = u by ring, show x - (x + u) = -u by ring, neg_sq]
    ring
  change (∫ u in a..L, f u) + (∫ u in 0..D, (g (x-u) - g (x+u)) * u / (u ^ 2 + r ^ 2)) +
    (∫ u in U..b, f u) = ∫ u in a..b, f u
  rw [← hpair]
  calc
    _ = ((∫ u in a..L, f u) + ∫ u in L..x, f u) +
        ((∫ u in x..U, f u) + ∫ u in U..b, f u) := by ring
    _ = _ := by rw [hsplitL, hsplitR, hsplit]

private noncomputable def fanoPoissonDensity (r x : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  g u * r / ((x - u) ^ 2 + r ^ 2)

private theorem fano_poisson_rescale (a b x r : ℝ) (g : ℝ → ℝ) (hab : a ≤ b)
    (hr : 0 < r) :
    (∫ u in a..b, fanoPoissonDensity r x g u) =
      ∫ y, (Ioc ((a - x) / r) ((b - x) / r)).indicator
        (fun t => g (x + r * t) * (1 + t ^ 2)⁻¹) y := by
  let k (t : ℝ) := g (x + r * t) * (1 + t ^ 2)⁻¹
  have heq : (∫ u in a..b, fanoPoissonDensity r x g u) =
      r⁻¹ * ∫ u in a..b, k ((u-x)/r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    have hden : (x-u)^2+r^2 ≠ 0 := by positivity
    have hden' : 1 + ((u-x)/r)^2 ≠ 0 := by positivity
    have hu : x + r*((u-x)/r) = u := by field_simp [hr.ne']; ring
    simp only [fanoPoissonDensity, k, hu]
    field_simp [hr.ne', hden, hden']
    ring
  rw [heq, intervalIntegral.integral_comp_sub_right (fun u => k (u/r)),
    intervalIntegral.integral_comp_div k hr.ne', smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  rw [intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (sub_le_sub_right hab x) hr.le),
    MeasureTheory.integral_indicator measurableSet_Ioc]

private theorem fano_poisson_finite_band_limit (a b x : ℝ) (g : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hg : Continuous g) :
    Tendsto (fun r : ℝ => ∫ u in a..b, fanoPoissonDensity r x g u)
      (𝓝[>] 0) (𝓝 (Real.pi * g x)) := by
  let k (y : ℝ) : ℝ := (1 + y ^ 2)⁻¹
  let F (r y : ℝ) : ℝ :=
    (Ioc ((a - x) / r) ((b - x) / r)).indicator (fun t => g (x + r * t) * k t) y
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x ⟨ha.le, hb.le⟩)
  have hI (r y : ℝ) (hr : 0 < r) :
      y ∈ Ioc ((a-x)/r) ((b-x)/r) ↔ x + r*y ∈ Ioc a b := by
    simp only [mem_Ioc, div_lt_iff₀ hr, le_div_iff₀ hr]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hMeas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F r) volume := by
    refine Eventually.of_forall (fun r => ?_)
    have hk : Continuous k := by
      have hden : Continuous (fun y : ℝ => 1 + y ^ 2) :=
        continuous_const.add (continuous_id.pow 2)
      exact hden.inv₀ (fun y => by positivity)
    exact (((hg.comp (continuous_const.add (continuous_const.mul continuous_id))).mul hk).measurable.indicator
      measurableSet_Ioc).aestronglyMeasurable
  have hBound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ y : ℝ, ‖F r y‖ ≤ M * k y := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine Eventually.of_forall (fun y => ?_)
    have hk : 0 ≤ k y := by dsimp [k]; positivity
    by_cases hy : y ∈ Ioc ((a-x)/r) ((b-x)/r)
    · rw [show F r y = g (x+r*y) * k y from indicator_of_mem hy _, norm_mul,
        Real.norm_eq_abs (k y), abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_right (hM _ (Ioc_subset_Icc_self ((hI r y hr).1 hy))) hk
    · rw [show F r y = 0 from indicator_of_notMem hy _, norm_zero]
      exact mul_nonneg hM0 hk
  have hInt : Integrable (fun y => M * k y) :=
    integrable_inv_one_add_sq.const_mul M
  have hPoint : ∀ᵐ y : ℝ, Tendsto (fun r => F r y) (𝓝[>] 0) (𝓝 (g x * k y)) := by
    refine Eventually.of_forall (fun y => ?_)
    have hAt : Tendsto (fun r : ℝ => x + r*y) (𝓝[>] 0) (𝓝 x) := by
      have hC : Continuous (fun r : ℝ => x + r*y) := by fun_prop
      simpa using (hC.tendsto 0).mono_left nhdsWithin_le_nhds
    have hbnd : ∀ᶠ r in 𝓝[>] (0 : ℝ), x + r*y ∈ Ioc a b :=
      hAt (Filter.mem_of_superset (Ioo_mem_nhds ha hb) Ioo_subset_Ioc_self)
    refine (((hg.tendsto x).comp hAt).mul_const (k y)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hbnd] with r (hr : 0 < r) hm
    change g (x+r*y) * k y =
      (Ioc ((a-x)/r) ((b-x)/r)).indicator (fun t => g (x+r*t) * k t) y
    rw [indicator_of_mem ((hI r y hr).2 hm)]
  have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun y => M * k y) hMeas hBound hInt hPoint
  have hvalue : (∫ y, g x * k y) = Real.pi * g x := by
    rw [MeasureTheory.integral_const_mul]
    change g x * (∫ y : ℝ, (1 + y ^ 2)⁻¹) = _
    rw [integral_univ_inv_one_add_sq, mul_comm]
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (fano_poisson_rescale a b x r g (ha.trans hb).le hr).symm

/-- The finite-band Cauchy boundary value when the principal value exists,
including a merely conditionally convergent symmetric secant. -/
theorem fano_band_boundary_conditional_pv (a b x P : ℝ) (g : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hg : Continuous g) (hPV : fanoFiniteBandPV a b x g P) :
    Tendsto (fun r : ℝ => ∫ u in a..b, (g u : ℂ) / ((x : ℂ) + (r : ℂ) * I - u))
      (𝓝[>] 0) (𝓝 ((P : ℂ) - ((Real.pi * g x : ℝ) : ℂ) * I)) := by
  have hreal := fano_real_cauchy_of_finite_band_pv a b x P g ha hb hg hPV
  have himag := fano_poisson_finite_band_limit a b x g ha hb hg
  have hR := (Complex.continuous_ofReal.tendsto _).comp hreal
  have hI := ((Complex.continuous_ofReal.tendsto _).comp himag).mul_const I
  refine (hR.sub hI).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let f (u : ℝ) : ℂ := (g u : ℂ) / ((x : ℂ) + (r : ℂ) * I - u)
  have hden (u : ℝ) : (x : ℂ) + (r : ℂ) * I - u ≠ 0 := by
    intro heq
    have h := congrArg Complex.im heq
    simp at h
    exact hr.ne' h
  have hf : Continuous f :=
    (Complex.continuous_ofReal.comp hg).div (continuous_const.sub Complex.continuous_ofReal) hden
  have hre : (∫ u in a..b, f u).re = ∫ u in a..b, fanoRealKernel r x g u := by
    change Complex.reCLM (∫ u in a..b, f u) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable a b)]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [Complex.reCLM_apply, f, fanoRealKernel, Complex.div_re, Complex.normSq_apply,
      Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      mul_one, zero_div, add_zero, zero_add, sub_zero, sq]
  have him : (∫ u in a..b, f u).im = -(∫ u in a..b, fanoPoissonDensity r x g u) := by
    change Complex.imCLM (∫ u in a..b, f u) = _
    rw [← Complex.imCLM.intervalIntegral_comp_comm (hf.intervalIntegrable a b),
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [Complex.imCLM_apply, f, fanoPoissonDensity, Complex.div_im, Complex.normSq_apply,
      Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      mul_one, zero_div, add_zero, zero_add, sub_zero, zero_sub, sq]
  change ((∫ u in a..b, fanoRealKernel r x g u : ℝ) : ℂ) -
      ((∫ u in a..b, fanoPoissonDensity r x g u : ℝ) : ℂ) * I = ∫ u in a..b, f u
  rw [← hre, ← neg_neg (∫ u in a..b, fanoPoissonDensity r x g u), ← him]
  push_cast
  simpa only [neg_mul, sub_neg_eq_add] using Complex.re_add_im (∫ u in a..b, f u)

/-- The bare continuum absorption needs continuity of its spectral weight, with no
principal value assumption for its real part. -/
private theorem pv_negative_imag_cauchy_limit (a b x : ℝ) (g : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hg : Continuous g) :
    Tendsto (fun r : ℝ => -((∫ u in a..b, (g u : ℂ) / ((x : ℂ) + (r : ℂ) * I - u)).im))
      (𝓝[>] 0) (𝓝 (Real.pi * g x)) := by
  apply (fano_poisson_finite_band_limit a b x g ha hb hg).congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let f (u : ℝ) : ℂ := (g u : ℂ) / ((x : ℂ) + (r : ℂ) * I - u)
  have hden (u : ℝ) : (x : ℂ) + (r : ℂ) * I - u ≠ 0 := by
    intro heq
    have h := congrArg Complex.im heq
    simp at h
    exact hr.ne' h
  have hf : Continuous f :=
    (Complex.continuous_ofReal.comp hg).div (continuous_const.sub Complex.continuous_ofReal) hden
  have him : (∫ u in a..b, f u).im = -(∫ u in a..b, fanoPoissonDensity r x g u) := by
    change Complex.imCLM (∫ u in a..b, f u) = _
    rw [← Complex.imCLM.intervalIntegral_comp_comm (hf.intervalIntegrable a b),
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [Complex.imCLM_apply, f, fanoPoissonDensity, Complex.div_im, Complex.normSq_apply,
      Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      mul_one, zero_div, add_zero, zero_add, sub_zero, zero_sub, sq]
  change (∫ u in a..b, fanoPoissonDensity r x g u) = -((∫ u in a..b, f u).im)
  rw [him, neg_neg]

/-- The imaginary part of the boundary absorption amplitude, as a real identity
(proof-only). -/
private theorem pv_profile_value (P κ X Γ T2 s : ℝ) (hΓ : 0 < Γ) (hκ : κ ≠ 0)
    (hs : s * Γ = κ ^ 2) :
    -((((P : ℂ) - (κ : ℂ) * I) ^ 2 / ((X : ℂ) + (Γ : ℂ) * I) + ((T2 : ℂ) - (s : ℂ) * I)).im) =
      s * ((P / κ + X / Γ) ^ 2 / (1 + (X / Γ) ^ 2)) := by
  have hs' : s = κ ^ 2 / Γ := by field_simp; linarith
  subst hs'
  have hnorm : X ^ 2 + Γ ^ 2 ≠ 0 := by positivity
  simp only [Complex.add_im, Complex.sub_im, Complex.div_im, Complex.normSq_apply, sq,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

set_option maxHeartbeats 600000 in
/-- Boundary values of the discrete amplitude and the complex response for any family of
solutions to the driven equations. -/
private theorem pv_drive_boundary (a b E d x Scc Sct : ℝ) (c τ : ℝ → ℝ)
    (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) (ha : a < x) (hb : x < b)
    (hc : Continuous c) (hτ : Continuous τ) (hcx : c x ≠ 0)
    (hscc : fanoFiniteBandPV a b x (fun u => c u ^ 2) Scc)
    (hsct : fanoFiniteBandPV a b x (fun u => c u * τ u) Sct)
    (hd : ∀ r : ℝ, 0 < r → ((x : ℂ) + (r : ℂ) * I - E) * A r -
      (∫ u in a..b, (c u : ℂ) * ψ r u) = d)
    (hψ : ∀ r : ℝ, 0 < r → ∀ u : ℝ,
      ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u) :
    let X := x - E - Scc
    let Γ := Real.pi * c x ^ 2
    let P := d + Sct
    let κ := Real.pi * c x * τ x
    let s := Real.pi * τ x ^ 2
    let N : ℂ := (P : ℂ) - (κ : ℂ) * I
    let D : ℂ := (X : ℂ) + (Γ : ℂ) * I
    Tendsto A (𝓝[>] 0) (𝓝 (N / D)) ∧
    Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im))
      (𝓝[>] 0) (𝓝 (s - (N ^ 2 / D).im)) := by
  intro X Γ P κ s N D
  let Δ := Scc
  have hn (r : ℝ) (hr : 0 < r) (u : ℝ) : (x : ℂ) + (r : ℂ) * I - (u : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact hr.ne' him
  have hDen (r : ℝ) : Continuous (fun u : ℝ => (x : ℂ) + (r : ℂ) * I - (u : ℂ)) :=
    continuous_const.sub Complex.continuous_ofReal
  have hk (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) (hr : 0 < r) :
      Continuous (fun u : ℝ => (f u : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) :=
    (Complex.continuous_ofReal.comp hf).div (hDen r) (hn r hr)
  have hψeq (r : ℝ) (hr : 0 < r) (u : ℝ) :
      ψ r u = ((c u : ℂ) * A r + τ u) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ)) := by
    rw [eq_div_iff (hn r hr u), mul_comm]
    exact hψ r hr u
  have hcψ (r : ℝ) (hr : 0 < r) : (∫ u in a..b, (c u : ℂ) * ψ r u) =
      A r * (∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) +
        ∫ u in a..b, ((c u * τ u : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (((hk (fun u => c u ^ 2) (hc.pow 2) r hr).intervalIntegrable a b).const_mul (A r))
      ((hk (fun u => c u * τ u) (hc.mul hτ) r hr).intervalIntegrable a b)]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [hψeq r hr u]
    push_cast
    ring
  have hτψ (r : ℝ) (hr : 0 < r) : (∫ u in a..b, (τ u : ℂ) * ψ r u) =
      A r * (∫ u in a..b, ((c u * τ u : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) +
        ∫ u in a..b, ((τ u ^ 2 : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (((hk (fun u => c u * τ u) (hc.mul hτ) r hr).intervalIntegrable a b).const_mul (A r))
      ((hk (fun u => τ u ^ 2) (hτ.pow 2) r hr).intervalIntegrable a b)]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [hψeq r hr u]
    push_cast
    ring
  have hGcc := fano_band_boundary_conditional_pv a b x Scc (fun u => c u ^ 2) ha hb (hc.pow 2) hscc
  have hGct := fano_band_boundary_conditional_pv a b x Sct (fun u => c u * τ u) ha hb (hc.mul hτ) hsct
  have hGtt := pv_negative_imag_cauchy_limit a b x (fun u => τ u ^ 2) ha hb (hτ.pow 2)
  set Δct := Sct with hΔct
  have hz : Tendsto (fun r : ℝ => (x : ℂ) + (r : ℂ) * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have hcz : Continuous (fun r : ℝ => (x : ℂ) + (r : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h := (hcz.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  set den0 : ℂ := (x : ℂ) - E - ((Δ : ℂ) - ((Real.pi * c x ^ 2 : ℝ) : ℂ) * I) with hden0def
  set N0 : ℂ := (d : ℂ) + ((Δct : ℂ) - ((Real.pi * (c x * τ x) : ℝ) : ℂ) * I) with hN0def
  have hden : Tendsto (fun r : ℝ => (x : ℂ) + (r : ℂ) * I - E -
      ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) (𝓝[>] 0)
      (𝓝 den0) := (hz.sub_const _).sub hGcc
  have hΓ : 0 < Γ := mul_pos Real.pi_pos (sq_pos_of_ne_zero hcx)
  have hden0 : den0 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [hden0def, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub,
      Complex.zero_im] at him
    have : Γ = 0 := by simp only [Γ]; linarith
    exact hΓ.ne' this
  have hN : Tendsto (fun r : ℝ => (d : ℂ) +
      ∫ u in a..b, ((c u * τ u : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) (𝓝[>] 0)
      (𝓝 N0) := tendsto_const_nhds.add hGct
  let R (r : ℝ) : ℂ := ((d : ℂ) +
      ∫ u in a..b, ((c u * τ u : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) ^ 2 /
    ((x : ℂ) + (r : ℂ) * I - E -
      ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ)))
  let B (r : ℝ) : ℂ :=
    ∫ u in a..b, ((τ u ^ 2 : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))
  have hF : Tendsto R (𝓝[>] 0) (𝓝 (N0 ^ 2 / den0)) := (hN.pow 2).div hden hden0
  have hGtt' : Tendsto (fun r => -(B r).im) (𝓝[>] 0) (𝓝 s) := hGtt
  have hA (r : ℝ) (hr : 0 < r) (hne : (x : ℂ) + (r : ℂ) * I - E -
      ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ)) ≠ 0) :
      A r = ((d : ℂ) + ∫ u in a..b, ((c u * τ u : ℝ) : ℂ) /
        ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) /
      ((x : ℂ) + (r : ℂ) * I - E -
        ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) := by
    have hdiscrete := hd r hr
    rw [hcψ r hr] at hdiscrete
    rw [eq_div_iff hne]
    linear_combination hdiscrete
  have hAlim : Tendsto A (𝓝[>] 0) (𝓝 (N0 / den0)) := by
    apply (hN.div hden hden0).congr'
    filter_upwards [self_mem_nhdsWithin, hden.eventually_ne hden0] with r (hr : 0 < r) hne
    exact (hA r hr hne).symm
  have hEv : ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ),
      ((d : ℂ) + ∫ u in a..b, ((c u * τ u : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) ^ 2 /
          ((x : ℂ) + (r : ℂ) * I - E -
            ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) +
        (∫ u in a..b, ((τ u ^ 2 : ℝ) : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))) =
      (d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u := by
    filter_upwards [self_mem_nhdsWithin, hden.eventually_ne hden0] with r (hr : 0 < r) hne
    rw [hτψ r hr, hA r hr hne]
    field_simp [hne] <;> ring
  have hlim : Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im))
      (𝓝[>] 0) (𝓝 (s - (N0 ^ 2 / den0).im)) := by
    have hR := ((Complex.continuous_im.tendsto _).comp hF).neg
    have hsum := hR.add hGtt'
    rw [show -(N0 ^ 2 / den0).im + s = s - (N0 ^ 2 / den0).im by ring] at hsum
    refine hsum.congr' ?_
    filter_upwards [hEv] with r h
    change R r + B r = (d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u at h
    change -(R r).im + -(B r).im = _
    rw [← h, Complex.add_im]
    ring
  have hN0 : N0 = N := by
    simp only [hN0def, N, P, κ, hΔct]
    push_cast
    ring
  have hD0 : den0 = D := by
    simp only [hden0def, D, X, Δ, Γ]
    push_cast
    ring
  rw [hN0, hD0] at hAlim hlim
  exact ⟨hAlim, hlim⟩

set_option maxHeartbeats 600000 in
/-- Boundary values of the absorption and the normalized outgoing drive for any family of
solutions to the driven equations. -/
private theorem pv_drive_profile (a b E d x Scc Sct : ℝ) (c τ : ℝ → ℝ)
    (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) (ha : a < x) (hb : x < b)
    (hc : Continuous c) (hτ : Continuous τ) (hcx : c x ≠ 0) (hτx : τ x ≠ 0)
    (hscc : fanoFiniteBandPV a b x (fun u => c u ^ 2) Scc)
    (hsct : fanoFiniteBandPV a b x (fun u => c u * τ u) Sct)
    (hd : ∀ r : ℝ, 0 < r → ((x : ℂ) + (r : ℂ) * I - E) * A r -
      (∫ u in a..b, (c u : ℂ) * ψ r u) = d)
    (hψ : ∀ r : ℝ, 0 < r → ∀ u : ℝ,
      ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u) :
    let Δ := Scc
    let Γ := Real.pi * c x ^ 2
    let ε := (x - E - Δ) / Γ
    let q := (d + Sct) / (Real.pi * c x * τ x)
    Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im))
      (𝓝[>] 0) (𝓝 (Real.pi * τ x ^ 2 * ((q + ε) ^ 2 / (1 + ε ^ 2)))) ∧
    Tendsto (fun r => 1 + ((c x : ℂ) / (τ x : ℂ)) * A r) (𝓝[>] 0)
      (𝓝 (1 + ((q : ℂ) - I) / ((ε : ℂ) + I))) := by
  intro Δ Γ ε q
  let P := d + Sct
  let κ := Real.pi * c x * τ x
  let X := x - E - Δ
  let s := Real.pi * τ x ^ 2
  let N : ℂ := (P : ℂ) - (κ : ℂ) * I
  let D : ℂ := (X : ℂ) + (Γ : ℂ) * I
  have hboundary : Tendsto A (𝓝[>] 0) (𝓝 (N / D)) ∧
      Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im))
        (𝓝[>] 0) (𝓝 (s - (N ^ 2 / D).im)) :=
    pv_drive_boundary a b E d x Scc Sct c τ A ψ ha hb hc hτ hcx hscc hsct hd hψ
  have hΓ : 0 < Γ := mul_pos Real.pi_pos (sq_pos_of_ne_zero hcx)
  have hκ : κ ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hcx) hτx
  constructor
  · have hval : s - (N ^ 2 / D).im = s * ((q + ε) ^ 2 / (1 + ε ^ 2)) := by
      have h := pv_profile_value P κ X Γ 0 s hΓ hκ (by simp only [s, Γ, κ]; ring)
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
        add_zero, zero_sub] at h
      calc
        s - (N ^ 2 / D).im = -((N ^ 2 / D).im - s) := by ring
        _ = _ := h
    rw [← hval]
    exact hboundary.2
  have hcxC : (c x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcx
  have hτxC : (τ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτx
  have hπC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓC : (Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ.ne'
  have hdenForm : D = (Γ : ℂ) * ((ε : ℂ) + I) := by
    simp only [D, ε, X, Complex.ofReal_div, Γ]
    push_cast
    field_simp [hπC, hcxC] <;> ring
  have hnumForm : ((c x : ℂ) / (τ x : ℂ)) * N = (Γ : ℂ) * ((q : ℂ) - I) := by
    simp only [N, q, Γ, P, κ]
    push_cast
    field_simp [hπC, hcxC, hτxC] <;> ring
  have hresidue :
      ((c x : ℂ) / (τ x : ℂ)) * (N / D) = ((q : ℂ) - I) / ((ε : ℂ) + I) := by
    rw [← mul_div_assoc, hnumForm, hdenForm, mul_div_mul_left _ _ hΓC]
  simpa only [hresidue] using
    (tendsto_const_nhds.add (hboundary.1.const_mul ((c x : ℂ) / (τ x : ℂ))) :
      Tendsto (fun r => 1 + ((c x : ℂ) / (τ x : ℂ)) * A r) (𝓝[>] 0)
        (𝓝 (1 + ((c x : ℂ) / (τ x : ℂ)) * (N / D))))

/-- Choose the driven solutions at every positive regulator. -/
private theorem pv_driven_solution_family (a b E d x : ℝ) (c τ : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hc : Continuous c) (hτ : Continuous τ) :
    ∃ (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ),
      ∀ r : ℝ, 0 < r → Continuous (ψ r) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∫ u in a..b, (c u : ℂ) * ψ r u) = d ∧
        ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u := by
  have hsolution (r : ℝ) : ∃ (A : ℂ) (ψ : ℝ → ℂ), 0 < r → Continuous ψ ∧
      ((x : ℂ) + (r : ℂ) * I - E) * A - (∫ u in a..b, (c u : ℂ) * ψ u) = d ∧
      ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ u = (c u : ℂ) * A + τ u := by
    by_cases hr : 0 < r
    · obtain ⟨A, ψ, hspec⟩ := fano_general_drive_exists a b E d c τ (ha.trans hb).le
        hc hτ ((x : ℂ) + (r : ℂ) * I) (by simpa using hr)
      exact ⟨A, ψ, fun _ => hspec⟩
    · exact ⟨0, 0, fun hp => (hr hp).elim⟩
  choose A ψ hspec using hsolution
  exact ⟨A, ψ, hspec⟩

set_option maxHeartbeats 500000 in
/-- The driven solutions exist, and dividing the absorption by the unperturbed continuum
scale `π τ(x)²` yields Fano's one-resonance profile at an interior energy satisfying
the stated principal-value conditions. -/
theorem fano_general_drive_conditional_pv_band_profile (a b E d x Scc Sct : ℝ) (c τ : ℝ → ℝ)
    (ha : a < x) (hb : x < b)
    (hc : Continuous c) (hτ : Continuous τ) (hcx : c x ≠ 0) (hτx : τ x ≠ 0)
    (hscc : fanoFiniteBandPV a b x (fun u => c u ^ 2) Scc)
    (hsct : fanoFiniteBandPV a b x (fun u => c u * τ u) Sct) :
    let Δ := Scc
    let Γ := Real.pi * c x ^ 2
    let ε := (x - E - Δ) / Γ
    let q := (d + Sct) / (Real.pi * c x * τ x)
    ∃ (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → Continuous (ψ r) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∫ u in a..b, (c u : ℂ) * ψ r u) = d ∧
        ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u) ∧
      Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im) /
        (Real.pi * τ x ^ 2)) (𝓝[>] 0) (𝓝 ((q + ε) ^ 2 / (1 + ε ^ 2))) := by
  intro Δ Γ ε q
  obtain ⟨A, ψ, hspec⟩ := pv_driven_solution_family a b E d x c τ ha hb hc hτ
  refine ⟨A, ψ, hspec, ?_⟩
  let scale := Real.pi * τ x ^ 2
  have hscale : scale ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ hτx)
  have hlim : Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im))
      (𝓝[>] 0) (𝓝 (scale * ((q + ε) ^ 2 / (1 + ε ^ 2)))) :=
    (pv_drive_profile a b E d x Scc Sct c τ A ψ ha hb hc hτ hcx hτx hscc hsct
      (fun r hr => (hspec r hr).2.1) (fun r hr => (hspec r hr).2.2)).1
  have hnormalized := hlim.div_const scale
  rw [mul_div_cancel_left₀ _ hscale] at hnormalized
  exact hnormalized

set_option maxHeartbeats 500000 in
/-- The normalized outgoing drive converges to the effective one-pole amplitude.
For real couplings and real drives its residue is `q - i`, with imaginary part `-1`. -/
theorem fano_general_drive_conditional_pv_residue (a b E d x Scc Sct : ℝ) (c τ : ℝ → ℝ)
    (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) (ha : a < x) (hb : x < b)
    (hc : Continuous c) (hτ : Continuous τ) (hcx : c x ≠ 0) (hτx : τ x ≠ 0)
    (hscc : fanoFiniteBandPV a b x (fun u => c u ^ 2) Scc)
    (hsct : fanoFiniteBandPV a b x (fun u => c u * τ u) Sct)
    (hd : ∀ r : ℝ, 0 < r → ((x : ℂ) + (r : ℂ) * I - E) * A r -
      (∫ u in a..b, (c u : ℂ) * ψ r u) = d)
    (hψ : ∀ r : ℝ, 0 < r → ∀ u : ℝ,
      ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u) :
    let Δ := Scc
    let Γ := Real.pi * c x ^ 2
    let ε := (x - E - Δ) / Γ
    let q := (d + Sct) / (Real.pi * c x * τ x)
    Tendsto (fun r => 1 + ((c x : ℂ) / (τ x : ℂ)) * A r) (𝓝[>] 0)
      (𝓝 (1 + ((q : ℂ) - I) / ((ε : ℂ) + I))) := by
  exact (pv_drive_profile a b E d x Scc Sct c τ A ψ ha hb hc hτ hcx hτx hscc hsct hd hψ).2

/-- With zero on-shell continuum drive and positive half-width, the raw absorption
is the shifted Lorentzian under the same principal-value conditions. -/
theorem fano_general_drive_conditional_pv_zero_direct_profile (a b E d x Scc Sct : ℝ) (c τ : ℝ → ℝ)
    (ha : a < x) (hb : x < b)
    (hc : Continuous c) (hτ : Continuous τ) (hcx : c x ≠ 0) (hτx : τ x = 0)
    (hscc : fanoFiniteBandPV a b x (fun u => c u ^ 2) Scc)
    (hsct : fanoFiniteBandPV a b x (fun u => c u * τ u) Sct) :
    let X := x - E - Scc
    let Γ := Real.pi * c x ^ 2
    let P := d + Sct
    ∃ (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → Continuous (ψ r) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∫ u in a..b, (c u : ℂ) * ψ r u) = d ∧
        ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u) ∧
      Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im))
        (𝓝[>] 0) (𝓝 (P ^ 2 * Γ / (X ^ 2 + Γ ^ 2))) := by
  intro X Γ P
  obtain ⟨A, ψ, hspec⟩ := pv_driven_solution_family a b E d x c τ ha hb hc hτ
  refine ⟨A, ψ, hspec, ?_⟩
  have hraw := (pv_drive_boundary a b E d x Scc Sct c τ A ψ ha hb hc hτ hcx hscc hsct
    (fun r hr => (hspec r hr).2.1) (fun r hr => (hspec r hr).2.2)).2
  have hresponse : Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im))
      (𝓝[>] 0) (𝓝 (-(((P : ℂ) ^ 2 / ((X : ℂ) + (Γ : ℂ) * I)).im))) := by
    simpa only [hτx, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_zero,
      zero_mul, sub_zero, zero_sub] using hraw
  have hvalue : -(((P : ℂ) ^ 2 / ((X : ℂ) + (Γ : ℂ) * I)).im) =
      P ^ 2 * Γ / (X ^ 2 + Γ ^ 2) := by
    simp only [Complex.add_im, Complex.div_im, Complex.normSq_apply, sq, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add, zero_div, zero_sub, sub_zero,
      neg_zero, neg_neg]
  rw [← hvalue]
  exact hresponse

/-- A single family of driven solutions gives the normalized Fano line and outgoing amplitude
when the direct continuum drive is nonzero, and the raw Lorentzian when it vanishes. -/
theorem fano_one_channel_conditional_pv_response (a b E d x Scc Sct : ℝ) (c τ : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hc : Continuous c) (hτ : Continuous τ) (hcx : c x ≠ 0)
    (hscc : fanoFiniteBandPV a b x (fun u => c u ^ 2) Scc)
    (hsct : fanoFiniteBandPV a b x (fun u => c u * τ u) Sct) :
    let Δ := Scc
    let Γ := Real.pi * c x ^ 2
    let X := x - E - Δ
    let P := d + Sct
    let ε := X / Γ
    ∃ (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → Continuous (ψ r) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∫ u in a..b, (c u : ℂ) * ψ r u) = d ∧
        ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u) ∧
      (τ x ≠ 0 →
        let q := P / (Real.pi * c x * τ x)
        Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im) /
          (Real.pi * τ x ^ 2)) (𝓝[>] 0) (𝓝 ((q + ε) ^ 2 / (1 + ε ^ 2))) ∧
        Tendsto (fun r => 1 + ((c x : ℂ) / (τ x : ℂ)) * A r) (𝓝[>] 0)
          (𝓝 (1 + ((q : ℂ) - I) / ((ε : ℂ) + I)))) ∧
      (τ x = 0 →
        Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im))
          (𝓝[>] 0) (𝓝 (P ^ 2 * Γ / (X ^ 2 + Γ ^ 2)))) := by
  intro Δ Γ X P ε
  by_cases hτ0 : τ x = 0
  · obtain ⟨A, ψ, hsol, hlim⟩ := fano_general_drive_conditional_pv_zero_direct_profile a b E d x Scc Sct c τ
      ha hb hc hτ hcx hτ0 hscc hsct
    exact ⟨A, ψ, hsol, fun hτx => (hτx hτ0).elim, fun _ => hlim⟩
  · obtain ⟨A, ψ, hsol, hlim⟩ := fano_general_drive_conditional_pv_band_profile a b E d x Scc Sct c τ
      ha hb hc hτ hcx hτ0 hscc hsct
    have hamp := fano_general_drive_conditional_pv_residue a b E d x Scc Sct c τ A ψ ha hb hc hτ hcx hτ0
      hscc hsct (fun r hr => (hsol r hr).2.1) (fun r hr => (hsol r hr).2.2)
    exact ⟨A, ψ, hsol, fun _ => ⟨hlim, hamp⟩, fun hz => (hτ0 hz).elim⟩

end Coelestis.AMOPhysics
