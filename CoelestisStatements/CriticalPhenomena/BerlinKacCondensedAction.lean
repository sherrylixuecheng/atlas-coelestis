import CoelestisStatements.CriticalPhenomena.BerlinKacFiniteSaddle
import Mathlib

/-!
# CP-56 · Condensed saddle action by two logarithmic tangents (part of CP-19)

Compare the positive finite saddle m + gₙ to a limiting gap g on
equal-weight cells. A mesh error ε in the gaps costs at most β ε
in the normalized action, including the zero cell. The linear term
in m cancels against the exact constraint in one direction. In the
other it is controlled by β ≥ ∫ 1/g. No uniform positive gap or
convergence of the singular logarithmic sums is assumed.
The hard spherical partition integral remains a separate step.
-/

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace Coelestis.CriticalPhenomena

theorem berlinKac_log_tangent {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : a - b ≤ c) : Real.log a - Real.log b ≤ c * b⁻¹ := by
  sorry

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem berlinKac_integrated_tangent (a b : Ω → ℝ) (c : ℝ)
    (ha : ∀ᵐ x ∂μ, 0 < a x) (hb : ∀ᵐ x ∂μ, 0 < b x)
    (hc : ∀ᵐ x ∂μ, a x - b x ≤ c)
    (la : Integrable (fun x => Real.log (a x)) μ)
    (lb : Integrable (fun x => Real.log (b x)) μ)
    (ib : Integrable (fun x => (b x)⁻¹) μ) :
    (∫ x, Real.log (a x) ∂μ) - (∫ x, Real.log (b x) ∂μ) ≤
      c * ∫ x, (b x)⁻¹ ∂μ := by
  sorry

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
  sorry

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
  sorry

end Coelestis.CriticalPhenomena
