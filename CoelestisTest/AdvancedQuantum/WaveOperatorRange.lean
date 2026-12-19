import Coelestis.AdvancedQuantum.WaveOperatorRange

/-! Both time directions for a comparison family with distinct constant tails. -/

open Filter Topology
open Coelestis.AdvancedQuantum

namespace CoelestisTest.AdvancedQuantum

private noncomputable def comparison (t : ℝ) : ℂ ≃ₗᵢ[ℂ] ℂ :=
  if 0 ≤ t then LinearIsometryEquiv.neg ℂ else LinearIsometryEquiv.refl ℂ ℂ

private theorem forward (x : ℂ) :
    Tendsto (fun t => comparison t x) atTop (𝓝 ((LinearIsometryEquiv.neg ℂ) x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [comparison, ite_eq_left ht]

private theorem backward (x : ℂ) :
    Tendsto (fun t => comparison t x) atBot (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
  rw [comparison, ite_eq_right (not_le.mpr ht)]
  rfl

-- The outgoing unit state has reference state −1 in the positive time direction.
example : Tendsto (fun t => (comparison t).symm (1 : ℂ)) atTop (𝓝 (-1 : ℂ)) := by
  apply (comparison_tendsto_iff_reverse comparison (-1 : ℂ) 1).mp
  simpa using forward (-1 : ℂ)

-- The same outgoing state has reference state 1 in the negative time direction.
example : Tendsto (fun t => (comparison t).symm (1 : ℂ)) atBot (𝓝 (1 : ℂ)) :=
  (comparison_tendsto_iff_reverse comparison (1 : ℂ) 1).mp (backward 1)

example :
    Set.range (LinearIsometryEquiv.neg ℂ : ℂ ≃ₗᵢ[ℂ] ℂ).toLinearIsometry = Set.univ := by
  refine waveOperator_range_eq_of_dense_reverse_cauchy (l := atTop) comparison
    (LinearIsometryEquiv.neg ℂ : ℂ ≃ₗᵢ[ℂ] ℂ).toLinearIsometry
    (fun x => forward x) (D := (Set.univ : Set ℂ)) (S := Set.univ)
    (Set.subset_univ _) subset_closure ?_
  intro y _
  apply cauchy_map_iff_exists_tendsto.mpr
  have hy : Tendsto (fun t => comparison t (-y)) atTop (𝓝 y) := by
    simpa only [LinearIsometryEquiv.coe_neg, neg_neg] using forward (-y)
  exact ⟨-y, (comparison_tendsto_iff_reverse comparison (-y) y).mp hy⟩

end CoelestisTest.AdvancedQuantum
