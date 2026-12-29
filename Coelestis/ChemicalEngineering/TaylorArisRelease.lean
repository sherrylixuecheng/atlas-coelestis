import Coelestis.ChemicalEngineering.TaylorArisTransport
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Taylor–Aris dispersion: uniform zeroth moment from a uniform release (CE-12)

This module removes the hypothesis `hMass` (`∫ c dx = 1` for all `t > 0`, `s ∈ [0, 1]`) of
`taylor_aris_variance_rate_of_transport` (CE-12.10) in favour of an explicit uniform initial
release.

Setting. As in `TaylorArisTransport`: a classical solution `c(t, x, s)` of
`∂ₜ c + u(s) ∂ₓ c = κ ∂ₛ (s ∂ₛ c) + D ∂ₓ² c` for `t > 0` with axial decay and an impermeable
wall, here with `κ > 0`. The release, collected in `TaylorArisUniformRelease`, is:
* the initial profile is uniform over the cross-section: `c(0, x, s) = f(x)` for `s ∈ [0, 1]`;
* it is normalized: `∫ f = 1`;
* for each `x`, `c` is continuous in `(t, s)` on `[0, ∞) × [0, 1]` (continuity up to `t = 0`);
* `|c(t, x, s)| ≤ g(x)` with an integrable `g` for `t ∈ [0, T]`, `s ∈ [0, 1]`, for every `T`.

Results.
* `taylor_aris_uniform_mass_of_release`: `∫ c(t, x, s) dx = 1` for all `t > 0` and `s ∈ [0, 1]`.
* `taylor_aris_variance_rate_of_release`: CE-12.10 with `hMass` discharged: the axial variance
  growth rate tends to `2 (D + a² U² / (48 D))`.

Proof sketch. By CE-12.7 the zeroth moment `c₀ = ∫ c dx` solves `∂ₜ c₀ = κ ∂ₛ (s ∂ₛ c₀)` with no
wall flux. Integration by parts in `s` gives, for `E(t) = ∫₀¹ (c₀ - 1)² ds`,
`E'(t) = -2 κ ∫₀¹ s (∂ₛ c₀)² ds ≤ 0`, so `E` is antitone on `(0, ∞)`. Dominated convergence gives
continuity of `c₀` on `[0, ∞) × [0, 1]` with `c₀(0, s) = ∫ f = 1`, hence `E(t) → E(0) = 0` as
`t → 0⁺`. So `E ≡ 0` and, by continuity, `c₀ ≡ 1` on `[0, 1]`.

Not covered: point (delta) releases, whose initial data are not functions; nonuniform releases.

Catalogue: CE-12 (removes `hMass` of CE-12.8–CE-12.10).
-/

set_option autoImplicit false

open Filter Set Function MeasureTheory
open scoped Topology Interval

namespace Coelestis.ChemicalEngineering

/-- A uniform, normalized initial release `f` for the concentration `c`: `c(0, x, s) = f(x)` over
the whole cross-section, `∫ f = 1`, continuity in `(t, s)` up to `t = 0`, and an integrable bound
on `|c|` uniform for `t ∈ [0, T]`. -/
structure TaylorArisUniformRelease (c : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  initial : ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, c 0 x s = f x
  mass : ∫ x, f x = 1
  cont : ∀ x : ℝ, ContinuousOn (fun q : ℝ × ℝ => c q.1 x q.2) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
  envelope : ∀ T : ℝ, ∃ g : ℝ → ℝ, Integrable g ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |c t x s| ≤ g x

/-- Energy decay for the source-free radial equation: `t ↦ ∫₀¹ (c t s - m)² ds` is antitone on
`(0, ∞)`. -/
private lemma radial_energy_antitone {κ : ℝ} (hκ : 0 < κ) {c ct cs : ℝ → ℝ → ℝ}
    (hM : TaylorArisRadialMoment κ (fun _ _ => 0) c ct cs) (m : ℝ) :
    AntitoneOn (fun t => ∫ s in (0 : ℝ)..1, (c t s - m) ^ 2) (Ioi 0) := by
  have hslice : ∀ G : ℝ → ℝ → ℝ, ContinuousOn (uncurry G) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) →
      ∀ x : ℝ, 0 < x → ContinuousOn (G x) (Icc (0 : ℝ) 1) := fun G hG x hx =>
    hG.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hs => ⟨hx, hs⟩)
  have hI : ∀ g : ℝ → ℝ, ContinuousOn g (Icc (0 : ℝ) 1) →
      IntervalIntegrable g volume 0 1 :=
    fun g hg => hg.intervalIntegrable_of_Icc zero_le_one
  have hEd : ∀ t : ℝ, 0 < t → HasDerivAt (fun τ => ∫ s in (0 : ℝ)..1, (c τ s - m) ^ 2)
      (∫ s in (0 : ℝ)..1, 2 * (c t s - m) * ct t s) t := by
    intro t ht
    refine hasDerivAt_radial_integral (F := fun τ s => (c τ s - m) ^ 2)
      (F' := fun τ s => 2 * (c τ s - m) * ct τ s)
      ((hM.cont.fun_sub continuousOn_const).fun_pow 2)
      ((continuousOn_const.fun_mul (hM.cont.fun_sub continuousOn_const)).fun_mul hM.cont_t)
      (fun τ hτ s hs => ?_) ht
    have h := ((hM.hasDerivAt_t τ hτ s hs).sub_const m).fun_pow 2
    convert h using 1
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
  have hdiss : ∀ t : ℝ, 0 < t →
      ∫ s in (0 : ℝ)..1, 2 * (c t s - m) * ct t s =
        -2 * κ * ∫ s in (0 : ℝ)..1, s * cs t s ^ 2 := by
    intro t ht
    have hct := hslice ct hM.cont_t t ht
    have hcs := hM.cont_s t ht
    have hc := hslice c hM.cont t ht
    have hIoo : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max 0 1), x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
      rwa [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun s => c t s - m) (v := fun s => κ * (s * cs t s))
      (u' := fun s => cs t s) (v' := fun s => ct t s)
      (by rw [uIcc_of_le zero_le_one]; exact hc.fun_sub continuousOn_const)
      (by
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.fun_mul (continuousOn_id.fun_mul hcs))
      (fun x hx => (hM.hasDerivAt_s t ht x (hIoo x hx)).sub_const m)
      (fun x hx => by
        have hx' := hIoo x hx
        have hflux := ((hM.flux_differentiable t ht x hx').hasDerivAt).const_mul κ
        rwa [show κ * deriv (fun σ => σ * cs t σ) x = ct t x by
          rw [hM.transport t ht x hx', add_zero] ] at hflux)
      (hI _ hcs) (hI _ hct)
    simp only [hM.wall t ht, mul_zero, zero_mul, sub_zero] at hIBP
    have e1 : ∫ s in (0 : ℝ)..1, 2 * (c t s - m) * ct t s =
        2 * ∫ s in (0 : ℝ)..1, (c t s - m) * ct t s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by ring
    have e2 : ∫ s in (0 : ℝ)..1, cs t s * (κ * (s * cs t s)) =
        κ * ∫ s in (0 : ℝ)..1, s * cs t s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by ring
    rw [e1, hIBP, e2]
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun t ht => (hEd t ht).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun t ht => (hEd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    rw [(hEd t ht).deriv, hdiss t ht]
    have h0 : 0 ≤ ∫ s in (0 : ℝ)..1, s * cs t s ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun s hs => mul_nonneg hs.1 (sq_nonneg _)
    nlinarith

/-- Uniqueness for the source-free radial equation: a solution that is continuous up to `t = 0`
with constant initial value `m` stays equal to `m`. -/
private lemma radial_eq_const_of_initial {κ : ℝ} (hκ : 0 < κ) {c ct cs : ℝ → ℝ → ℝ}
    (hM : TaylorArisRadialMoment κ (fun _ _ => 0) c ct cs) {m : ℝ}
    (hcont : ContinuousOn (uncurry c) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, c 0 s = m) :
    ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, c t s = m := by
  have hanti := radial_energy_antitone hκ hM m
  have hIoc : ∀ s ∈ Ι (0 : ℝ) 1, s ∈ Icc (0 : ℝ) 1 := fun s hs => by
    rw [uIoc_of_le zero_le_one] at hs
    exact Ioc_subset_Icc_self hs
  -- `E(0) = 0` and `E` is continuous at `0` from the right
  have hE0 : ∫ s in (0 : ℝ)..1, (c 0 s - m) ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      simp [h0 s hs] ]
    simp
  have hR : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono Icc_subset_Ici_self le_rfl
  have hsq : ContinuousOn (fun q : ℝ × ℝ => (c q.1 q.2 - m) ^ 2)
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    (hcont.fun_sub continuousOn_const).fun_pow 2
  have hslice : ∀ t : ℝ, 0 ≤ t → ContinuousOn (fun s => (c t s - m) ^ 2) (Icc (0 : ℝ) 1) :=
    fun t ht =>
      ((hcont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s hs => mk_mem_prod (mem_Ici.2 ht) hs)).fun_sub continuousOn_const).fun_pow 2
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hsq.mono hR)
  have hEc : ContinuousWithinAt (fun t => ∫ s in (0 : ℝ)..1, (c t s - m) ^ 2) (Ici 0) 0 := by
    have hev : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, t ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds one_pos)] with t ht
      exact ⟨ht.1, ht.2.le⟩
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (F := fun t s => (c t s - m) ^ 2) (bound := fun _ => B)
      ?_ ?_ intervalIntegrable_const ?_
    · refine hev.mono fun t ht => ?_
      exact ((hslice t ht.1).mono hIoc).aestronglyMeasurable measurableSet_uIoc
    · exact hev.mono fun t ht => ae_of_all _ fun s hs => hB (t, s) (mk_mem_prod ht (hIoc s hs))
    · refine ae_of_all _ fun s hs => ?_
      have hf : ContinuousWithinAt (fun t : ℝ => (t, s)) (Ici (0 : ℝ)) 0 :=
        continuousWithinAt_id.prodMk continuousWithinAt_const
      have hmaps : MapsTo (fun t : ℝ => (t, s)) (Ici (0 : ℝ)) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
        fun t ht => mk_mem_prod ht (hIoc s hs)
      exact ContinuousWithinAt.comp (f := fun t : ℝ => (t, s)) (x := (0 : ℝ))
        (hsq (0, s) (mk_mem_prod (mem_Ici.2 le_rfl) (hIoc s hs))) hf hmaps
  have hEt : Tendsto (fun t => ∫ s in (0 : ℝ)..1, (c t s - m) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h := (hEc.mono Ioi_subset_Ici_self).tendsto
    rwa [hE0] at h
  have hEnonneg : ∀ t : ℝ, 0 ≤ ∫ s in (0 : ℝ)..1, (c t s - m) ^ 2 := fun t =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  -- `E(t) = 0` for every `t > 0`
  have hEzero : ∀ t : ℝ, 0 < t → ∫ s in (0 : ℝ)..1, (c t s - m) ^ 2 = 0 := by
    intro t ht
    refine le_antisymm ?_ (hEnonneg t)
    refine ge_of_tendsto hEt ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with τ hτ
    exact hanti hτ.1 ht hτ.2.le
  -- hence `c t s = m` on `[0, 1]` by continuity
  intro t ht
  have hsl := hslice t ht.le
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
    (ae_of_all _ fun s => sq_nonneg (c t s - m))
    (hsl.intervalIntegrable_of_Icc zero_le_one)).1 (hEzero t ht)
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  have heq := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae hsl continuousOn_const
  intro s hs
  have := heq hs
  simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at this
  exact this

/-- **Uniform zeroth moment from a uniform release.** For a classical solution of the transport
equation with axial decay and an impermeable wall (`κ > 0`), released uniformly over the
cross-section with unit mass and continuous up to `t = 0`, the zeroth axial moment stays uniform
and normalized: `∫ c(t, x, s) dx = 1` for all `t > 0` and `s ∈ [0, 1]`. -/
theorem taylor_aris_uniform_mass_of_release {κ D : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) (hR : TaylorArisUniformRelease c f) :
    ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, ∫ x, c t x s = 1 := by
  have hf : Integrable f := Integrable.of_integral_ne_zero (by rw [hR.mass]; exact one_ne_zero)
  have hmeas : ∀ t : ℝ, 0 ≤ t → ∀ s ∈ Icc (0 : ℝ) 1,
      AEStronglyMeasurable (fun x => c t x s) volume := by
    intro t ht s hs
    rcases ht.lt_or_eq with ht | ht
    · exact (continuous_iff_continuousAt.2 fun x =>
        (hc.hasDerivAt_x t ht x s hs).continuousAt).aestronglyMeasurable
    · subst ht
      exact hf.aestronglyMeasurable.congr (ae_of_all _ fun x => (hR.initial x s hs).symm)
  have hcont : ContinuousOn (uncurry fun t s => ∫ x, c t x s) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    intro q hq
    obtain ⟨g, hg, hb⟩ := hR.envelope (q.1 + 1)
    have hev : ∀ᶠ r in 𝓝[Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1] q,
        r ∈ Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1 ∧ r.1 < q.1 + 1 :=
      eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
        ((continuous_fst.tendsto q).eventually (Iio_mem_nhds (by linarith))))
    show ContinuousWithinAt (fun r : ℝ × ℝ => ∫ x, c r.1 x r.2) _ q
    refine continuousWithinAt_of_dominated (bound := g) ?_ ?_ hg ?_
    · exact hev.mono fun r hr => hmeas r.1 hr.1.1 r.2 hr.1.2
    · exact hev.mono fun r hr => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact hb r.1 ⟨hr.1.1, hr.2.le⟩ x r.2 hr.1.2
    · exact ae_of_all _ fun x => hR.cont x q hq
  have h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∫ x, c 0 x s = 1 := fun s hs => by
    rw [← hR.mass]
    exact integral_congr_ae (ae_of_all _ fun x => hR.initial x s hs)
  exact radial_eq_const_of_initial hκ (taylor_aris_zeroth_moment_equation hc) hcont h0

/-- **Taylor–Aris variance rate from a uniform release.** For a classical solution of the
transport equation in Poiseuille flow with axial decay and an impermeable wall, released uniformly
over the cross-section with unit mass, the time derivative of the axial variance
`∫₀¹ ∫ x² c dx ds - (∫₀¹ ∫ x c dx ds)²` of the solute cloud tends to `2 (D + a² U² / (48 D))`.
This is CE-12.10 with `hMass` discharged. -/
theorem taylor_aris_variance_rate_of_release {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hc : TaylorArisAxialSolution (4 * D / a ^ 2) D (fun s => U + taylorArisShear U s)
      c ct cx cxx cs cf)
    (hR : TaylorArisUniformRelease c f) :
    Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * c t x s) -
        (∫ s in (0 : ℝ)..1, ∫ x, x * c t x s) ^ 2)
      atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) :=
  taylor_aris_variance_rate_of_transport ha hD hc
    (taylor_aris_uniform_mass_of_release (by positivity) hc hR)

end Coelestis.ChemicalEngineering
