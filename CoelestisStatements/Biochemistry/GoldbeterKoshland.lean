import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BC-10 · Goldbeter–Koshland zero-order ultrasensitivity

Two opposing Michaelis–Menten fluxes interconvert the unmodified and modified forms of a
conserved substrate. With negligible enzyme sequestration, the modified fraction is `x`,
the capacity ratio is `r = V₁/V₂ > 0`, and `j₁, j₂ > 0` are the Michaelis constants divided
by total substrate. The quasi-steady-state balance equates the two normalized fluxes.

Continuity gives an interior balance and monotonicity makes it unique. Completing the square
gives the rationalized Goldbeter–Koshland function, including equal capacities. Bounds from
the balance give the pointwise zero-order step away from equal capacities. The inverse
response yields the 90%/10% input ratio and its limit. At equal capacities the response is
`j₂/(j₁+j₂)`, so the value at the threshold can depend on the approach to zero.

Source: Goldbeter and Koshland, PNAS (1981), doi:10.1073/pnas.78.11.6840.
The reduced model does not include transient dynamics or appreciable enzyme sequestration.
-/

namespace Coelestis.Biochemistry

open Set Filter Topology

/-- Forward minus reverse quasi-steady-state flux in units of the reverse capacity. -/
noncomputable def gkFlux (r j₁ j₂ x : ℝ) : ℝ :=
  r * ((1 - x) / (j₁ + (1 - x))) - x / (j₂ + x)

/-- Rationalized physical root of the steady-state quadratic. -/
noncomputable def gkResponse (r j₁ j₂ : ℝ) : ℝ :=
  let b := 1 - r + j₁ + r * j₂
  2 * (r * j₂) / (b + Real.sqrt (b ^ 2 + 4 * (r - 1) * (r * j₂)))

/-- Capacity ratio required for an interior modified fraction. -/
noncomputable def gkInput (j₁ j₂ x : ℝ) : ℝ :=
  (1 + j₁ / (1 - x)) / (1 + j₂ / x)

/-- Capacity ratio at 90% response divided by the ratio at 10% response. -/
noncomputable def gkResponseRatio (j₁ j₂ : ℝ) : ℝ :=
  gkInput j₁ j₂ (9 / 10) / gkInput j₁ j₂ (1 / 10)

/-- The Goldbeter–Koshland response is the unique physical steady state. -/
theorem gk_response_unique (r j₁ j₂ : ℝ) (hr : 0 < r) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) :
    gkResponse r j₁ j₂ ∈ Ioo 0 1 ∧
    ∀ x ∈ Icc 0 1, gkFlux r j₁ j₂ x = 0 ↔ x = gkResponse r j₁ j₂ := by
  sorry

/-- Increasing the forward capacity ratio strictly increases the modified fraction. -/
theorem gk_response_strictMono (j₁ j₂ : ℝ) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) :
    StrictMonoOn (fun r => gkResponse r j₁ j₂) (Ioi 0) := by
  sorry

/-- The inverse response is the capacity ratio needed to attain an interior fraction. -/
theorem gk_input_response (j₁ j₂ x : ℝ) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂)
    (hx : x ∈ Ioo 0 1) :
    0 < gkInput j₁ j₂ x ∧ gkResponse (gkInput j₁ j₂ x) j₁ j₂ = x := by
  sorry

/-- At equal capacities the modified fraction depends on the ratio of Michaelis constants. -/
theorem gk_response_at_one (j₁ j₂ : ℝ) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) :
    gkResponse 1 j₁ j₂ = j₂ / (j₁ + j₂) := by
  sorry

/-- Pointwise zero-order limit below the capacity threshold. -/
theorem gk_response_tendsto_zero (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) :
    Tendsto (fun j : ℝ × ℝ => gkResponse r j.1 j.2)
      (𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0)) (𝓝 0) := by
  sorry

/-- Pointwise zero-order limit above the capacity threshold. -/
theorem gk_response_tendsto_one (r : ℝ) (hr₁ : 1 < r) :
    Tendsto (fun j : ℝ × ℝ => gkResponse r j.1 j.2)
      (𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0)) (𝓝 1) := by
  sorry

/-- The 90%/10% response ratio in the form of Equation 10 in Goldbeter and Koshland. -/
theorem gk_responseRatio_eq (j₁ j₂ : ℝ) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) :
    gkResponseRatio j₁ j₂ =
      81 * (j₁ + 1 / 10) * (j₂ + 1 / 10) / ((j₁ + 9 / 10) * (j₂ + 9 / 10)) := by
  sorry

/-- The 90%/10% response ratio tends to one in the zero-order limit. -/
theorem gk_responseRatio_tendsto_one :
    Tendsto (fun j : ℝ × ℝ => gkResponseRatio j.1 j.2)
      (𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0)) (𝓝 1) := by
  sorry

end Coelestis.Biochemistry
