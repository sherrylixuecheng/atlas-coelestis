import Mathlib

/-!
# TH-39 · Cooling obstruction with a finite accessible output sector

Let S be a set of occupied input microstates with population at least m,
G all reachable ground-system slots including bath and work labels.
Column stochasticity and row capacity at most one imply an excitation
floor m (|S|−|G|). Outside S the input may be rank deficient, as for a
sharp work register. Applying this to a physical bath requires bounding
the accessible slots and does not establish general time scaling.
-/

set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.Thermodynamics

/-- At most |G| units of transition weight can enter G from S. -/
theorem cooling_ground_capacity {ι κ : Type*} [Fintype κ]
    (S : Finset ι) (G : Finset κ) (P : κ → ι → ℝ)
    (hc : ∀ i ∈ S, ∑ j, P j i = 1) (hr : ∀ j ∈ G, ∑ i ∈ S, P j i ≤ 1)
    [DecidableEq κ] :
    (S.card : ℝ) - G.card ≤ ∑ i ∈ S, ∑ j ∈ Gᶜ, P j i := by
  let incoming (j : κ) := ∑ i ∈ S, P j i
  have hTotal : (∑ j, incoming j) = (S.card : ℝ) := by
    dsimp only [incoming]
    rw [Finset.sum_comm]
    have hColumns : (∑ i ∈ S, ∑ j, P j i) = ∑ _i ∈ S, (1 : ℝ) :=
      Finset.sum_congr rfl (fun i hi => hc i hi)
    rw [hColumns]
    simp
  have hGround : (∑ j ∈ G, incoming j) ≤ (G.card : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ G, (1 : ℝ) := Finset.sum_le_sum (fun j hj => hr j hj)
      _ = _ := by simp
  have hPartition : (∑ j ∈ G, incoming j) + (∑ j ∈ Gᶜ, incoming j) = S.card :=
    (Finset.sum_add_sum_compl G incoming).trans hTotal
  calc
    _ ≤ (S.card : ℝ) - ∑ j ∈ G, incoming j := sub_le_sub_left hGround _
    _ = ∑ j ∈ Gᶜ, incoming j := by
      rw [← hPartition, add_sub_cancel_left]
    _ = _ := by dsimp only [incoming]; rw [Finset.sum_comm]

/-- A positive floor survives even when the remaining input slots are empty. -/
theorem cooling_support_population_floor {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : Finset ι) (G : Finset κ) (P : κ → ι → ℝ) (p : ι → ℝ)
    (hn : ∀ j i, 0 ≤ P j i) (hp : ∀ i, 0 ≤ p i)
    (hc : ∀ i ∈ S, ∑ j, P j i = 1) (hr : ∀ j ∈ G, ∑ i ∈ S, P j i ≤ 1)
    {m : ℝ} (hm : 0 ≤ m) (hs : ∀ i ∈ S, m ≤ p i) :
    m * ((S.card : ℝ) - G.card) ≤ ∑ j ∈ Gᶜ, ∑ i, p i * P j i := by
  have hWeighted (j : κ) : m * (∑ i ∈ S, P j i) ≤ ∑ i, p i * P j i := by
    calc
      _ ≤ ∑ i ∈ S, p i * P j i := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hs i hi) (hn j i))
      _ ≤ _ := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun i _ _ => mul_nonneg (hp i) (hn j i))
  calc
    _ ≤ m * (∑ i ∈ S, ∑ j ∈ Gᶜ, P j i) :=
      mul_le_mul_of_nonneg_left (cooling_ground_capacity S G P hc hr) hm
    _ = ∑ j ∈ Gᶜ, m * (∑ i ∈ S, P j i) := by
      rw [Finset.sum_comm (s := S), Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum (fun j _ => hWeighted j)

end Coelestis.Thermodynamics
