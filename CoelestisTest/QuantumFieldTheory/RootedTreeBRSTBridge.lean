import Coelestis.QuantumFieldTheory.RootedTreeBRSTBridge

/-! # QF-27 · Rooted-tree slice and BRST bridge on small inputs

Witnesses: (1) a one-link tree with one extra edge and a gauge-invariant constant
observable, for any normalized bi-invariant measure `ν` (a concrete such measure,
normalized counting measure on `ℤ/2`, is exhibited in the `RootedTreeHaarSlice` test),
together with the trivial differential `s = 0` on `ℤ` and the word `[1]`;
(2) identical finite slice and Jacobian sequences `1/(n+1)` converging to `0`.
The module defines nothing; the known answer evaluates the slice value of the constant
observable `2` under a probability measure.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

-- Known answer: the reduced slice integral of the constant `2` is `2`.
example {G : Type*} [MeasurableSpace G] (ν : Measure G) [IsProbabilityMeasure ν] :
    (∫ _ : Unit → G, (2 : ℝ) ∂(Measure.pi fun _ => ν)) = 2 := by
  simp

-- Non-vacuity: all slice and BRST hypotheses hold together; the slice identity is read off.
example {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    [ν.IsMulRightInvariant] :
    (∫ _ : (Fin 1 → G) × (Unit → G), (2 : ℝ)
        ∂((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν))) =
      ∫ _ : Unit → G, (2 : ℝ) ∂(Measure.pi fun _ => ν) :=
  (rooted_tree_brst_slice_bridge ν (fun _ => 0) (fun _ => Nat.zero_le _)
    (fun _ : Unit => (1 : Fin 2)) (fun _ => 0) (fun _ => 2) measurable_const
    (fun _ _ _ _ => rfl) (0 : ℤ →+ ℤ) (fun _ => Set.univ) (by intro _ _ _; exact Set.mem_univ _)
    (by intro p x _ y; cases p <;> simp) {()} (fun _ => [1]) (fun _ => 3) 1 0 0
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (by simp) (by simp) (by simp) rfl
    (by
      intro _ _ x hx
      simp only [List.mem_singleton] at hx
      exact Or.inl hx)).1

-- Non-vacuity of the conditional continuum bridge: equal sequences, equal limits.
example : (0 : ℝ) = 0 :=
  (finite_to_conditional_continuum_brst_bridge (fun n : ℕ => 1 / ((n : ℝ) + 1))
    (fun n : ℕ => 1 / ((n : ℝ) + 1)) 0 0 (fun _ => rfl)
    tendsto_one_div_add_atTop_nhds_zero_nat tendsto_one_div_add_atTop_nhds_zero_nat
    (0 : ℤ →+ ℤ) (fun _ => Set.univ) (by intro _ _ _; exact Set.mem_univ _)
    (by intro p x _ y; cases p <;> simp) {0} (fun _ => [1]) (fun _ => 3) 1 0 0
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (by simp) (by simp) (by simp) rfl
    (by
      intro _ _ x hx
      simp only [List.mem_singleton] at hx
      exact Or.inl hx)).1

end Coelestis.QuantumFieldTheory
