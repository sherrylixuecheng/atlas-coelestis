import Mathlib

/-!
# Differentiating a parametrized integral **without** a dominating function

The standard tool for `d/dt ∫ G(t, p) dμ(p)` is
`MeasureTheory.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, which needs a *pointwise*
dominating function for `∂_t G` valid uniformly for `t` in a neighbourhood.  There are situations
where no such function exists and yet the identity is true — the physical uniqueness class of
`cleanLD.tex`'s `thm:MV` is one: it controls `∂_t G(t, ·)` in `L¹` at every `t`, and the `L¹`
bound is uniform, but a family bounded in `L¹` uniformly is **not** dominated
(`MATH-R10-time-derivative-route`).

This module is the replacement route, and it needs only the uniform `L¹` bound:

1. **FTC on each fibre** — for each `p`, `G b p − G a p = ∫_a^b ∂_σG(σ, p) dσ`;
2. **Fubini on `[a,b] × Ω`** — integrate that in `p` and exchange, which asks exactly for
   `∂_σG` to be integrable on the product.

What comes out is the *integral* identity
`∫ G(b) dμ − ∫ G(a) dμ = ∫_a^b (∫ ∂_σG(σ, ·) dμ) dσ`, from which the derivative statement follows
by the fundamental theorem of calculus in its second form as soon as the right-hand integrand is
continuous — a strictly weaker demand than domination, since it is a statement about the
*integrals* and not about the integrands.

## The measurability half

Fubini asks for joint measurability of `∂_σG`, and the caller usually knows only that `G` is
jointly continuous.  `LandauDamping.aestronglyMeasurable_deriv_prod` supplies it from nothing but
that: the derivative is the pointwise limit of the difference quotients
`σ ↦ (c/(n+1))⁻¹(G(σ + c/(n+1), p) − G(σ, p))`, each jointly measurable, so
`MeasureTheory.aestronglyMeasurable_of_tendsto_ae` applies.  The forward step `c` is a parameter
precisely so that the caller can keep `σ + c` inside the region where `G` is known to be
continuous.

## Regime and generality

Every `σ`-finite `μ`, every `a ≤ b`, complex-valued `G`.  Nothing here is specific to Landau
damping, to the physical class, or to the Vlasov equation: it is the measure-theoretic identity
and its measurability side condition, and it is a **promotion candidate**
(`PROM-R10-ftc-fubini`) — the codomain should become a complete normed space when it moves.
It is stated at `ℂ` here because that is the only instantiation in this repository and a concrete
codomain elaborates faster.

## Source

No source `label:`: this is analysis infrastructure required by, but not stated in,
`cleanLD.tex`.  It is the route recorded in `_formalization/deferrals.yaml` under
`MATH-R10-time-derivative-route` as the replacement for blueprint item 19.25's approved
domination route.
-/

namespace LandauDamping

open MeasureTheory

/-! ## Joint measurability of a derivative -/

/-- **The `σ`-derivative of a jointly measurable family is jointly measurable.**

The difference quotients `q ↦ (c/(n+1))⁻¹·(G(q.1 + c/(n+1), q.2) − G(q.1, q.2))` converge to the
derivative at every point of `[a,b] × Ω`, and each of them is measurable by hypothesis; the
forward step `c/(n+1)` is bounded by `c`, so a caller who knows `G` continuous on
`[a, b + c] × Ω` can discharge `hshift` for **every** `n` at once.

Regime: every `σ`-finite `μ`, every `a`, `b`, every `c > 0`. -/
theorem aestronglyMeasurable_deriv_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {G G' : ℝ → Ω → ℂ} {a b c : ℝ} (hc : 0 < c)
    (hshift : ∀ n : ℕ, AEStronglyMeasurable
      (fun q : ℝ × Ω => G (q.1 + c / (n + 1)) q.2)
      ((volume.restrict (Set.Icc a b)).prod μ))
    (hG : AEStronglyMeasurable (fun q : ℝ × Ω => G q.1 q.2)
      ((volume.restrict (Set.Icc a b)).prod μ))
    (hderiv : ∀ p : Ω, ∀ σ ∈ Set.Ioo a b, HasDerivAt (fun s : ℝ => G s p) (G' σ p) σ) :
    AEStronglyMeasurable (fun q : ℝ × Ω => G' q.1 q.2)
      ((volume.restrict (Set.Icc a b)).prod μ) := by
  classical
  -- the difference quotients
  set Q : ℕ → ℝ × Ω → ℂ := fun n q =>
    ((c / (n + 1) : ℝ) : ℂ)⁻¹ * (G (q.1 + c / (n + 1)) q.2 - G q.1 q.2) with hQ
  have hstep : ∀ n : ℕ, (0 : ℝ) < c / (n + 1) := by
    intro n
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    positivity
  have hQmeas : ∀ n : ℕ, AEStronglyMeasurable (Q n)
      ((volume.restrict (Set.Icc a b)).prod μ) := by
    intro n
    exact ((hshift n).sub hG).const_mul _
  -- the pointwise convergence, at every point of the strip
  have hpt : ∀ q : ℝ × Ω, q.1 ∈ Set.Ioo a b →
      Filter.Tendsto (fun n : ℕ => Q n q) Filter.atTop (nhds (G' q.1 q.2)) := by
    intro q hq
    have hd := hderiv q.2 q.1 hq
    have hslope : Filter.Tendsto (slope (fun s : ℝ => G s q.2) q.1)
        (nhdsWithin q.1 {q.1}ᶜ) (nhds (G' q.1 q.2)) :=
      hasDerivAt_iff_tendsto_slope.mp hd
    have hseq : Filter.Tendsto (fun n : ℕ => q.1 + c / (n + 1)) Filter.atTop
        (nhdsWithin q.1 {q.1}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun n => ?_)
      · have hden : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
        have hzero : Filter.Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          Filter.Tendsto.div_atTop (f := fun _ : ℕ => c) tendsto_const_nhds hden
        have := hzero.const_add q.1
        simpa using this
      · have := (hstep n).ne'
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hcon
        exact this (by linarith [hcon])
    have hcomp := hslope.comp hseq
    refine hcomp.congr fun n => ?_
    have hsub : (q.1 + c / ((n : ℝ) + 1)) - q.1 = c / ((n : ℝ) + 1) := by ring
    have hsl : slope (fun s : ℝ => G s q.2) q.1 (q.1 + c / ((n : ℝ) + 1))
        = ((c / ((n : ℝ) + 1))⁻¹ : ℝ) •
            (G (q.1 + c / ((n : ℝ) + 1)) q.2 - G q.1 q.2) := by
      rw [slope_def_module, hsub]
    simp only [Function.comp_apply, hsl, hQ, Complex.real_smul, Complex.ofReal_inv]
  -- a.e. on the restricted product, the first coordinate lies in the strip
  have hae : ∀ᵐ q ∂((volume.restrict (Set.Icc a b)).prod μ), q.1 ∈ Set.Ioo a b := by
    have hset : {q : ℝ × Ω | q.1 ∈ Set.Ioo a b}ᶜ
        = ((Set.Ioo a b)ᶜ) ×ˢ (Set.univ : Set Ω) := by
      ext q
      simp
    have hz : (volume.restrict (Set.Icc a b)) ((Set.Ioo a b)ᶜ) = 0 := by
      rw [Measure.restrict_apply (MeasurableSet.compl measurableSet_Ioo)]
      refine measure_mono_null ?_
        (Set.Finite.measure_zero (Set.toFinite (({a, b} : Set ℝ))) volume)
      intro x hx
      have hx1 : x ∉ Set.Ioo a b := hx.1
      have hx2 : x ∈ Set.Icc a b := hx.2
      rcases eq_or_lt_of_le hx2.1 with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le hx2.2 with h2 | h2
        · exact Or.inr h2
        · exact absurd ⟨h, h2⟩ hx1
    rw [Filter.eventually_iff, mem_ae_iff, hset, Measure.prod_prod, hz, zero_mul]
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hQmeas ?_
  filter_upwards [hae] with q hq
  exact hpt q hq

/-! ## The integral identity -/

/-- **FTC on each fibre, then Fubini.**

    ∫ G(b, ·) dμ − ∫ G(a, ·) dμ = ∫_a^b (∫ ∂_σG(σ, ·) dμ) dσ ,

for a family **continuous** in `σ` on `[a, b]` and differentiable on the **open** `(a, b)` at
every point of `Ω`, whose derivative is integrable on the product `[a,b] × Ω`.  **No dominating
function is required** — only that the derivative is `L¹` jointly, which a uniform `L¹` bound in
`σ` supplies.

The open-interval form of the derivative hypothesis is not cosmetic, and it is why this statement
uses `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` rather than
`…_of_hasDerivAt`: it is what lets the identity be used with `a = 0` at a physical competitor,
whose equation `cleanLD.tex` asserts only on the **open** horizon while its `C¹` regularity
reaches the left endpoint (`MATH-R10-competitor-htime-endpoints`).

Regime: every `σ`-finite `μ`, every `a ≤ b`. -/
theorem integral_sub_integral_eq_intervalIntegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {G G' : ℝ → Ω → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ∀ p : Ω, ContinuousOn (fun s : ℝ => G s p) (Set.Icc a b))
    (hderiv : ∀ p : Ω, ∀ σ ∈ Set.Ioo a b, HasDerivAt (fun s : ℝ => G s p) (G' σ p) σ)
    (hG'int : Integrable (fun q : ℝ × Ω => G' q.1 q.2)
      ((volume.restrict (Set.Icc a b)).prod μ))
    (hGa : Integrable (G a) μ) (hGb : Integrable (G b) μ) :
    ((∫ p, G b p ∂μ) - ∫ p, G a p ∂μ) = ∫ σ in a..b, (∫ p, G' σ p ∂μ) := by
  classical
  -- the swapped integrability, and the fibrewise interval integrability it gives
  have hswap : Integrable (fun q : Ω × ℝ => G' q.2 q.1)
      (μ.prod (volume.restrict (Set.Icc a b))) := hG'int.swap
  have hfib : ∀ᵐ p ∂μ, Integrable (fun σ : ℝ => G' σ p) (volume.restrict (Set.Icc a b)) :=
    hswap.prod_right_ae
  have hII : ∀ᵐ p ∂μ, IntervalIntegrable (fun σ : ℝ => G' σ p) volume a b := by
    filter_upwards [hfib] with p hp
    have hon : IntegrableOn (fun σ : ℝ => G' σ p) (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab]
      exact hp
    exact hon.intervalIntegrable
  -- FTC on each fibre
  have hFTC : ∀ᵐ p ∂μ, (∫ σ in a..b, G' σ p) = G b p - G a p := by
    filter_upwards [hII] with p hp
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      (f := fun s : ℝ => G s p) hab (hcont p) (fun σ hσ => ?_) hp
    exact (hderiv p σ hσ).hasDerivWithinAt
  -- integrate the fibrewise identity
  have hstep : (∫ p, (∫ σ in a..b, G' σ p) ∂μ) = ∫ p, (G b p - G a p) ∂μ :=
    integral_congr_ae hFTC
  have hleft : (∫ p, (G b p - G a p) ∂μ) = (∫ p, G b p ∂μ) - ∫ p, G a p ∂μ :=
    integral_sub hGb hGa
  -- the interval integral as an integral over `Icc`
  have hIcc : ∀ p : Ω, (∫ σ in a..b, G' σ p) = ∫ σ in Set.Icc a b, G' σ p := by
    intro p
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hIcc' : (∫ σ in a..b, (∫ p, G' σ p ∂μ))
      = ∫ σ in Set.Icc a b, (∫ p, G' σ p ∂μ) := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]
  -- Fubini
  have hfubini : (∫ p, (∫ σ, G' σ p ∂(volume.restrict (Set.Icc a b))) ∂μ)
      = ∫ σ, (∫ p, G' σ p ∂μ) ∂(volume.restrict (Set.Icc a b)) :=
    integral_integral_swap (f := fun (p : Ω) (σ : ℝ) => G' σ p) hswap
  calc ((∫ p, G b p ∂μ) - ∫ p, G a p ∂μ)
      = ∫ p, (∫ σ in a..b, G' σ p) ∂μ := by rw [hstep, hleft]
    _ = ∫ p, (∫ σ, G' σ p ∂(volume.restrict (Set.Icc a b))) ∂μ := by
        exact integral_congr_ae (Filter.Eventually.of_forall fun p => hIcc p)
    _ = ∫ σ, (∫ p, G' σ p ∂μ) ∂(volume.restrict (Set.Icc a b)) := hfubini
    _ = ∫ σ in a..b, (∫ p, G' σ p ∂μ) := hIcc'.symm

end LandauDamping
