import Coelestis.ChemicalEngineering.TaylorArisNonuniform
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Taylor–Aris dispersion: product and point releases (CE-12)

`taylor_aris_variance_rate_of_transport_nonuniform` (CE-12.18) gives Taylor's long-time variance
rate `2 (D + a² U² / (48 D))` for any classical solution whose section mass
`∫₀¹ ∫ c(t, x, s) dx ds` equals `1` at some `t₀ > 0`. This module identifies the section mass
from the release.

Setting. As in `TaylorArisTransport`: a classical solution `c(t, x, s)` of
`∂ₜ c + u(s) ∂ₓ c = κ ∂ₛ (s ∂ₛ c) + D ∂ₓ² c` for `t > 0` (`s = (r/a)²`, `κ = 4 D / a²`) with axial
decay and an impermeable wall.

Two kinds of release.
* `TaylorArisProductRelease c f g`: the initial profile is a product, `c(0, x, s) = f(x) g(s)` on
  `s ∈ [0, 1]`, with `f` integrable, `c` continuous in `(t, s)` on `[0, ∞) × [0, 1]` for each `x`
  (continuity up to `t = 0`), and `|c(t, x, s)| ≤ G(x)` with an integrable `G` for `t ∈ [0, T]`.
* `TaylorArisPointRelease c`: a release concentrated in the plane `x = 0` (a delta in `x`, with any
  cross-sectional distribution of unit section mass). Since such a `c` is not a classical function
  at `t = 0`, only `t > 0` is used: as `t → 0⁺` the section-integrated axial moments
  `∫₀¹ ∫ x^p c dx ds` converge to those of the delta, `1, 0, 0` for `p = 0, 1, 2`.

Results.
* `taylor_aris_section_mass_of_product_release`: the section mass at every `t > 0` equals
  `∫ f · ∫₀¹ g`.
* `taylor_aris_variance_rate_of_product_release`: if `∫ f · ∫₀¹ g = 1`, the variance rate tends to
  `2 (D + a² U² / (48 D))`.
* `taylor_aris_section_mass_of_point_release`: the section mass at every `t > 0` equals `1`.
* `taylor_aris_variance_rate_of_point_release`: the variance rate of a point release tends to
  `2 (D + a² U² / (48 D))`.

Proof sketch. By CE-12.13 the section mass is constant on `t > 0`. For a product release,
dominated convergence (with the integrable envelope) makes `c₀(t, s) = ∫ c dx` continuous on
`[0, ∞) × [0, 1]`, and again the section mass `∫₀¹ c₀` is right-continuous at `t = 0`, where it
equals `∫₀¹ ∫ f(x) g(s) dx ds = ∫ f · ∫₀¹ g`. For a point release, the section mass tends to `1` as
`t → 0⁺` by assumption. A function that is constant on `(0, ∞)` equals its limit at `0⁺`. The
rates then follow from CE-12.18. Only the zeroth-moment limit of a point release is used.

Not covered: the existence of a classical solution for a given release; convergence of the
concentration itself to the delta (only moments are assumed); the r-coordinate form.

Catalogue: CE-12 (identifies the section mass in CE-12.18 for product and point releases).
-/

set_option autoImplicit false

open Filter Set Function MeasureTheory
open scoped Topology Interval

namespace Coelestis.ChemicalEngineering

/-- A product initial release `c(0, x, s) = f(x) g(s)` over the cross-section, with `f`
integrable, continuity of `c` in `(t, s)` up to `t = 0`, and an integrable bound on `|c|` uniform
for `t ∈ [0, T]`. -/
structure TaylorArisProductRelease (c : ℝ → ℝ → ℝ → ℝ) (f g : ℝ → ℝ) : Prop where
  initial : ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, c 0 x s = f x * g s
  integrable : Integrable f
  cont : ∀ x : ℝ, ContinuousOn (fun q : ℝ × ℝ => c q.1 x q.2) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
  envelope : ∀ T : ℝ, ∃ G : ℝ → ℝ, Integrable G ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |c t x s| ≤ G x

/-- A point (delta) release in the plane `x = 0`, described for `t > 0` only: as `t → 0⁺` the
section-integrated axial moments `∫₀¹ ∫ x^p c dx ds` tend to those of the delta, namely `1`, `0`
and `0` for `p = 0, 1, 2`. -/
structure TaylorArisPointRelease (c : ℝ → ℝ → ℝ → ℝ) : Prop where
  mass : Tendsto (fun t => ∫ s in (0 : ℝ)..1, ∫ x, c t x s) (𝓝[>] 0) (𝓝 1)
  first : Tendsto (fun t => ∫ s in (0 : ℝ)..1, ∫ x, x * c t x s) (𝓝[>] 0) (𝓝 0)
  second : Tendsto (fun t => ∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * c t x s) (𝓝[>] 0) (𝓝 0)

/-- A function that is constant on `(0, ∞)` equals its limit at `0⁺`. -/
private lemma pr_eq_of_tendsto {M : ℝ → ℝ} {L : ℝ} (hconst : ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
    M t₁ = M t₂) (hlim : Tendsto M (𝓝[>] 0) (𝓝 L)) {t : ℝ} (ht : 0 < t) : M t = L := by
  have h' : Tendsto M (𝓝[>] 0) (𝓝 (M t)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun τ hτ => hconst t τ ht hτ)
  exact tendsto_nhds_unique h' hlim

/-- **Section mass of a product release.** For a classical solution of the transport equation with
axial decay and an impermeable wall (`κ ≠ 0`) released as `c(0, x, s) = f(x) g(s)`, continuous up
to `t = 0`, the section mass at every `t > 0` is `∫₀¹ ∫ c(t, x, s) dx ds = ∫ f · ∫₀¹ g`. -/
theorem taylor_aris_section_mass_of_product_release {κ D : ℝ} (hκ : κ ≠ 0) {u : ℝ → ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) (hR : TaylorArisProductRelease c f g)
    {t : ℝ} (ht : 0 < t) :
    ∫ s in (0 : ℝ)..1, ∫ x, c t x s = (∫ x, f x) * ∫ s in (0 : ℝ)..1, g s := by
  have hIoc : ∀ s ∈ Ι (0 : ℝ) 1, s ∈ Icc (0 : ℝ) 1 := fun s hs => by
    rw [uIoc_of_le zero_le_one] at hs
    exact Ioc_subset_Icc_self hs
  have hmeas : ∀ τ : ℝ, 0 ≤ τ → ∀ s ∈ Icc (0 : ℝ) 1,
      AEStronglyMeasurable (fun x => c τ x s) volume := by
    intro τ hτ s hs
    rcases hτ.lt_or_eq with hτ | hτ
    · exact (continuous_iff_continuousAt.2 fun x =>
        (hc.hasDerivAt_x τ hτ x s hs).continuousAt).aestronglyMeasurable
    · subst hτ
      exact (hR.integrable.aestronglyMeasurable.mul_const (g s)).congr
        (ae_of_all _ fun x => (hR.initial x s hs).symm)
  -- the zeroth moment is continuous up to `t = 0`
  have hcont : ContinuousOn (fun q : ℝ × ℝ => ∫ x, c q.1 x q.2) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    intro q hq
    obtain ⟨G, hG, hb⟩ := hR.envelope (q.1 + 1)
    have hev : ∀ᶠ r in 𝓝[Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1] q,
        r ∈ Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1 ∧ r.1 < q.1 + 1 :=
      eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
        ((continuous_fst.tendsto q).eventually (Iio_mem_nhds (by linarith))))
    refine continuousWithinAt_of_dominated (bound := G) ?_ ?_ hG ?_
    · exact hev.mono fun r hr => hmeas r.1 hr.1.1 r.2 hr.1.2
    · exact hev.mono fun r hr => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact hb r.1 ⟨hr.1.1, hr.2.le⟩ x r.2 hr.1.2
    · exact ae_of_all _ fun x => hR.cont x q hq
  -- the section mass is right-continuous at `t = 0`
  obtain ⟨G, hG, hb⟩ := hR.envelope 1
  have hsl : ∀ τ : ℝ, 0 ≤ τ → ContinuousOn (fun s => ∫ x, c τ x s) (Icc (0 : ℝ) 1) := by
    intro τ hτ
    have hp : ContinuousOn (fun s : ℝ => ((τ, s) : ℝ × ℝ)) (Icc (0 : ℝ) 1) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have h := hcont.comp hp fun s hs => mk_mem_prod (mem_Ici.2 hτ) hs
    simpa only [Function.comp_def] using h
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousWithinAt (fun τ => ∫ x, c τ x s) (Ici 0) 0 := by
    intro s hs
    have hp : ContinuousWithinAt (fun τ : ℝ => ((τ, s) : ℝ × ℝ)) (Ici (0 : ℝ)) 0 :=
      (continuous_id.prodMk continuous_const).continuousWithinAt
    have h := ContinuousWithinAt.comp (f := fun τ : ℝ => ((τ, s) : ℝ × ℝ)) (x := (0 : ℝ))
      (hcont (0, s) (mk_mem_prod (mem_Ici.2 le_rfl) hs)) hp fun τ hτ => mk_mem_prod hτ hs
    simpa only [Function.comp_def] using h
  have hbd : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖∫ x, c τ x s‖ ≤ ∫ x, G x :=
    fun τ hτ s hs => norm_integral_le_of_norm_le hG (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact hb τ hτ x s hs)
  have hM : ContinuousWithinAt (fun τ => ∫ s in (0 : ℝ)..1, ∫ x, c τ x s) (Ici 0) 0 := by
    have hev : ∀ᶠ τ in 𝓝[Ici (0 : ℝ)] 0, τ ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds one_pos)] with τ hτ
      exact ⟨hτ.1, hτ.2.le⟩
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (F := fun τ s => ∫ x, c τ x s) (bound := fun _ => ∫ x, G x) ?_ ?_ intervalIntegrable_const ?_
    · exact hev.mono fun τ hτ =>
        ((hsl τ hτ.1).mono hIoc).aestronglyMeasurable measurableSet_uIoc
    · exact hev.mono fun τ hτ => ae_of_all _ fun s hs => hbd τ hτ s (hIoc s hs)
    · exact ae_of_all _ fun s hs => hpt s (hIoc s hs)
  -- its value at `t = 0`
  have h0 : ∫ s in (0 : ℝ)..1, ∫ x, c 0 x s = (∫ x, f x) * ∫ s in (0 : ℝ)..1, g s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [← MeasureTheory.integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun x => hR.initial x s hs)
  have hlim := (hM.mono Ioi_subset_Ici_self).tendsto
  rw [h0] at hlim
  exact pr_eq_of_tendsto (fun _ _ h₁ h₂ => taylor_aris_section_mass_conserved hκ hc h₁ h₂)
    hlim ht

/-- **Taylor–Aris variance rate for a product release.** For a classical solution of the
transport equation in Poiseuille flow with axial decay and an impermeable wall, released as
`c(0, x, s) = f(x) g(s)` with `∫ f · ∫₀¹ g = 1` and continuous up to `t = 0`, the time derivative
of the axial variance `∫₀¹ ∫ x² c dx ds - (∫₀¹ ∫ x c dx ds)²` tends to `2 (D + a² U² / (48 D))`. -/
theorem taylor_aris_variance_rate_of_product_release {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hc : TaylorArisAxialSolution (4 * D / a ^ 2) D (fun s => U + taylorArisShear U s)
      c ct cx cxx cs cf)
    (hR : TaylorArisProductRelease c f g) (hmass : (∫ x, f x) * ∫ s in (0 : ℝ)..1, g s = 1) :
    Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * c t x s) -
        (∫ s in (0 : ℝ)..1, ∫ x, x * c t x s) ^ 2)
      atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) :=
  taylor_aris_variance_rate_of_transport_nonuniform ha hD hc one_pos
    ((taylor_aris_section_mass_of_product_release (by positivity) hc hR one_pos).trans hmass)

/-- **Section mass of a point release.** For a classical solution (for `t > 0`) of the transport
equation with axial decay and an impermeable wall (`κ ≠ 0`) whose section mass tends to `1` as
`t → 0⁺` (a delta release in `x`), the section mass at every `t > 0` is `1`. -/
theorem taylor_aris_section_mass_of_point_release {κ D : ℝ} (hκ : κ ≠ 0) {u : ℝ → ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) (hP : TaylorArisPointRelease c)
    {t : ℝ} (ht : 0 < t) : ∫ s in (0 : ℝ)..1, ∫ x, c t x s = 1 :=
  pr_eq_of_tendsto (fun _ _ h₁ h₂ => taylor_aris_section_mass_conserved hκ hc h₁ h₂) hP.mass ht

/-- **Taylor–Aris variance rate for a point release.** For a classical solution (for `t > 0`) of
the transport equation in Poiseuille flow with axial decay and an impermeable wall, released as a
delta in the plane `x = 0` (section-integrated axial moments tending to `1, 0, 0` as `t → 0⁺`), the
time derivative of the axial variance `∫₀¹ ∫ x² c dx ds - (∫₀¹ ∫ x c dx ds)²` tends to
`2 (D + a² U² / (48 D))`. -/
theorem taylor_aris_variance_rate_of_point_release {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution (4 * D / a ^ 2) D (fun s => U + taylorArisShear U s)
      c ct cx cxx cs cf)
    (hP : TaylorArisPointRelease c) :
    Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * c t x s) -
        (∫ s in (0 : ℝ)..1, ∫ x, x * c t x s) ^ 2)
      atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) :=
  taylor_aris_variance_rate_of_transport_nonuniform ha hD hc one_pos
    (taylor_aris_section_mass_of_point_release (by positivity) hc hP one_pos)

end Coelestis.ChemicalEngineering
