import CoelestisStatements.Thermodynamics.CoolingSupportCapacity

/-!
# TH-35 · A work-window bound on accessible cooling slots

A transition between input and output system-bath energies is allowed only
when its energy shift has magnitude at most W, as for exchange with a sharp
initial work register and bounded final displacement. If occupied input
energies lie between lo and hi, every reachable ground slot lies in
[lo−W, hi+W]. Its cardinality bounds cooling capacity independently of matrix
details. For nondegenerate integer ground energies the interval length also
bounds this capacity. The work bound is a transition-support bound and the
conclusion is for a finite model.
-/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

open Finset

/-- Ground-system slots in the energy window enlarged by the work budget. -/
def coolingWorkSlots {κ : Type*} (ground : Finset κ) (E : κ → ℤ) (lo hi W : ℤ) :
    Finset κ :=
  ground.filter (fun j => lo - W ≤ E j ∧ E j ≤ hi + W)

/-- Occupied input slots in excess of work-accessible ground slots force residual excitation. -/
theorem cooling_work_window_floor {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : Finset ι) (ground : Finset κ) (Ein : ι → ℤ) (Eout : κ → ℤ)
    (lo hi W : ℤ) (P : κ → ι → ℝ) (p : ι → ℝ) (m : ℝ)
    (hE : ∀ i ∈ S, lo ≤ Ein i ∧ Ein i ≤ hi)
    (hWork : ∀ j i, P j i ≠ 0 → |Eout j - Ein i| ≤ W)
    (hP : ∀ j i, 0 ≤ P j i) (hp : ∀ i, 0 ≤ p i) (hSupport : ∀ i ∉ S, p i = 0)
    (hCol : ∀ i ∈ S, ∑ j, P j i = 1)
    (hRow : ∀ j ∈ ground, ∑ i ∈ S, P j i ≤ 1)
    (hm : 0 ≤ m) (hMin : ∀ i ∈ S, m ≤ p i) :
    m * ((S.card : ℝ) - (coolingWorkSlots ground Eout lo hi W).card) ≤
      ∑ j ∈ groundᶜ, ∑ i, p i * P j i := by
  sorry

/-- Nondegenerate integer output energies bound the number of accessible ground slots. -/
theorem cooling_work_slots_card_le {κ : Type*} (ground : Finset κ) (E : κ → ℤ)
    (lo hi W : ℤ) (hInj : Set.InjOn E (ground : Set κ)) :
    (coolingWorkSlots ground E lo hi W).card ≤ (hi + W + 1 - (lo - W)).toNat := by
  sorry

end Coelestis.Thermodynamics
