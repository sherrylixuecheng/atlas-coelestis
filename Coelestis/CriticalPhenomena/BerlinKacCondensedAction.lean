import Coelestis.CriticalPhenomena.BerlinKacFiniteSaddle
import Mathlib

/-!
# CP-56 · Condensed saddle action on equal-weight cells

A logarithmic tangent at the limiting gap gives the lower action bound
when the integrated inverse gap is at most β. For the upper bound,
compare the minimizing saddle with positive trial masses above the
mesh error ε. Together the bounds give an action error of at most β ε,
including when the mesh contains a zero mode. The hard spherical
partition integral remains a separate step toward CP-19.
-/

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace Coelestis.CriticalPhenomena

theorem berlinKac_log_tangent {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : a - b ≤ c) : Real.log a - Real.log b ≤ c * b⁻¹ := by
  have hratio := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hratio
  calc
    _ ≤ a / b - 1 := hratio
    _ = (a - b) * b⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hb.ne', div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hb.le)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem berlinKac_integrated_tangent (a b : Ω → ℝ) (c : ℝ)
    (ha : ∀ᵐ x ∂μ, 0 < a x) (hb : ∀ᵐ x ∂μ, 0 < b x)
    (hc : ∀ᵐ x ∂μ, a x - b x ≤ c)
    (la : Integrable (fun x => Real.log (a x)) μ)
    (lb : Integrable (fun x => Real.log (b x)) μ)
    (ib : Integrable (fun x => (b x)⁻¹) μ) :
    (∫ x, Real.log (a x) ∂μ) - (∫ x, Real.log (b x) ∂μ) ≤
      c * ∫ x, (b x)⁻¹ ∂μ := by
  have hbound : ∀ᵐ x ∂μ, Real.log (a x) ≤ Real.log (b x) + c * (b x)⁻¹ := by
    filter_upwards [ha, hb, hc] with x hax hbx hcx
    exact sub_le_iff_le_add'.mp (berlinKac_log_tangent hax hbx hcx)
  have hint := integral_mono_ae la (lb.add (ib.const_mul c)) hbound
  simp only [Pi.add_apply] at hint
  rw [integral_add lb (ib.const_mul c), integral_const_mul] at hint
  exact sub_le_iff_le_add'.mpr hint

/-- A partition into equal-weight cells, expressed by integration of
arbitrary cell data. No regularity of the cell boundaries is needed. -/
structure BKCells (μ : Measure Ω) {ι : Type*} [Fintype ι] (cell : Ω → ι) : Prop where
  integrable : ∀ f : ι → ℝ, Integrable (fun x => f (cell x)) μ
  average : ∀ f : ι → ℝ, (∫ x, f (cell x) ∂μ) = (∑ i, f i) / (Fintype.card ι : ℝ)

theorem berlinKac_condensed_action_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : Ω → ℝ) (gap : ι → ℝ) (cell : Ω → ι) (β m ε : ℝ)
    (cells : BKCells μ cell) (hg : ∀ᵐ x ∂μ, 0 < g x)
    (hl : Integrable (fun x => Real.log (g x)) μ)
    (hi : Integrable (fun x => (g x)⁻¹) μ)
    (hβ : (∫ x, (g x)⁻¹ ∂μ) ≤ β)
    (hm : 0 < m) (he : 0 ≤ ε) (hgap : ∀ i, 0 ≤ gap i)
    (hs : berlinKacResolvent gap m = (Fintype.card ι : ℝ) * β)
    (hmesh : ∀ᵐ x ∂μ, |gap (cell x) - g x| ≤ ε) :
    |berlinKacSaddleAction gap β m / (Fintype.card ι : ℝ) +
      (∫ x, Real.log (g x) ∂μ)| ≤ β * ε := by
  have hcard : (0 : ℝ) < Fintype.card ι := by positivity
  let logGap := fun u x => Real.log (u + gap (cell x))
  have hlog (u : ℝ) : Integrable (logGap u) μ :=
    cells.integrable (fun i => Real.log (u + gap i))
  have hnormalized (u : ℝ) :
      berlinKacSaddleAction gap β u / (Fintype.card ι : ℝ) =
        β * u - ∫ x, logGap u x ∂μ := by
    change _ = β * u - ∫ x, Real.log (u + gap (cell x)) ∂μ
    rw [cells.average (fun i => Real.log (u + gap i))]
    apply (div_eq_iff hcard.ne').mpr
    unfold berlinKacSaddleAction
    field_simp
  rw [abs_le]
  constructor
  · let a := fun x => m + gap (cell x)
    have ha : ∀ᵐ x ∂μ, 0 < a x :=
      Eventually.of_forall fun x => add_pos_of_pos_of_nonneg hm (hgap (cell x))
    have hmeshUpper : ∀ᵐ x ∂μ, a x - g x ≤ m + ε := by
      filter_upwards [hmesh] with x hx
      dsimp [a]
      linarith [(abs_le.mp hx).2]
    have hlogBound := berlinKac_integrated_tangent a g (m + ε) ha hg hmeshUpper (hlog m) hl hi
    have hcap := mul_le_mul_of_nonneg_left hβ (add_nonneg hm.le he)
    rw [hnormalized]
    change _ ≤ β * m - (∫ x, Real.log (a x) ∂μ) + ∫ x, Real.log (g x) ∂μ
    nlinarith only [hlogBound, hcap]
  · -- Test the minimizing saddle at a mass strictly above the mesh error.
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let t := δ / (1 + |β|)
    let u := ε + t
    have ht : 0 < t := div_pos hδ (by positivity)
    have hu : 0 < u := add_pos_of_nonneg_of_pos he ht
    have htrial :
        berlinKacSaddleAction gap β m ≤ berlinKacSaddleAction gap β u := by
      by_cases heq : u = m
      · rw [heq]
      · exact (berlinKac_saddleAction_lt gap β m u hgap hm hu heq hs).le
    have hpoint : ∀ᵐ x ∂μ, Real.log (g x) ≤ logGap u x := by
      filter_upwards [hg, hmesh] with x hx hmeshx
      apply Real.log_le_log hx
      dsimp [u]
      linarith [(abs_le.mp hmeshx).1]
    have hlogs := integral_mono_ae hl (hlog u) hpoint
    have htcap : β * t ≤ δ := calc
      _ ≤ (1 + |β|) * t :=
        mul_le_mul_of_nonneg_right (le_trans (le_abs_self β) (by linarith)) ht.le
      _ = δ := by dsimp [t]; field_simp
    calc
      _ ≤ berlinKacSaddleAction gap β u / (Fintype.card ι : ℝ) +
          ∫ x, Real.log (g x) ∂μ :=
        add_le_add_left (div_le_div_of_nonneg_right htrial hcard.le) _
      _ ≤ β * u := by rw [hnormalized]; linarith only [hlogs]
      _ ≤ β * ε + δ := by dsimp [u]; nlinarith only [htcap]

theorem berlinKac_condensed_action_limit {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, Nonempty (ι n)] (g : Ω → ℝ) (gap : ∀ n, ι n → ℝ) (cell : ∀ n, Ω → ι n)
    (β : ℝ) (m ε : ℕ → ℝ) (cells : ∀ n, BKCells μ (cell n))
    (hg : ∀ᵐ x ∂μ, 0 < g x) (hl : Integrable (fun x => Real.log (g x)) μ)
    (hi : Integrable (fun x => (g x)⁻¹) μ) (hβ : (∫ x, (g x)⁻¹ ∂μ) ≤ β)
    (hm : ∀ n, 0 < m n) (he : ∀ n, 0 ≤ ε n) (ht : Tendsto ε atTop (𝓝 0))
    (hgap : ∀ n i, 0 ≤ gap n i)
    (hs : ∀ n, berlinKacResolvent (gap n) (m n) = (Fintype.card (ι n) : ℝ) * β)
    (hmesh : ∀ n, ∀ᵐ x ∂μ, |gap n (cell n x) - g x| ≤ ε n) :
    Tendsto (fun n => berlinKacSaddleAction (gap n) β (m n) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 (-(∫ x, Real.log (g x) ∂μ))) := by
  have herror : Tendsto (fun n => β * ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul β
  refine Metric.tendsto_atTop.mpr fun r hr => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp herror r hr
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_neg_eq_add]
  have hbound := berlinKac_condensed_action_bound g (gap n) (cell n) β (m n) (ε n)
    (cells n) hg hl hi hβ (hm n) (he n) (hgap n) (hs n) (hmesh n)
  have hsmall := hN n hn
  rw [Real.dist_eq, sub_zero] at hsmall
  exact hbound.trans_lt ((le_abs_self _).trans_lt hsmall)

end Coelestis.CriticalPhenomena
