import Mathlib

/-!
# TH-23 · Cooling obstruction with a finite accessible output sector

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
  sorry

/-- A positive floor survives even when the remaining input slots are empty. -/
theorem cooling_support_population_floor {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : Finset ι) (G : Finset κ) (P : κ → ι → ℝ) (p : ι → ℝ)
    (hn : ∀ j i, 0 ≤ P j i) (hp : ∀ i, 0 ≤ p i)
    (hc : ∀ i ∈ S, ∑ j, P j i = 1) (hr : ∀ j ∈ G, ∑ i ∈ S, P j i ≤ 1)
    {m : ℝ} (hm : 0 ≤ m) (hs : ∀ i ∈ S, m ≤ p i) :
    m * ((S.card : ℝ) - G.card) ≤ ∑ j ∈ Gᶜ, ∑ i, p i * P j i := by
  sorry

end Coelestis.Thermodynamics
