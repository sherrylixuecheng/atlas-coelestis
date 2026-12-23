import Coelestis.AdvancedQuantum.JostZeroFinite

/-!
# Tests for QA-07 · zeros of the Jost function in the upper half-plane

A witness that the hypotheses (`0 ≤ R`, continuity and reality on `[0, R]`, a lower bound `-V ≤ M`)
hold together, for the attractive square well `V = -1` on `[0, 1]` with `M = 1`. Known answers:
the free case `V = 0` has no zero of the Jost function in the open upper half-plane (no bound
states), and for the square well every upper zero is `iκ` with `0 < κ < 1`, finitely many.
-/

set_option autoImplicit false

open Set Complex

namespace Coelestis.AdvancedQuantum.JostZeroFiniteTest

open Coelestis.AdvancedQuantum

/-- The square well `V = -1` on `[0, 1]` with depth bound `M = 1` satisfies every hypothesis. -/
private theorem square_well_witness :
    (0 : ℝ) ≤ 1 ∧ ContinuousOn (fun _ : ℝ => (-1 : ℂ)) (Icc 0 1) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ((fun _ : ℝ => (-1 : ℂ)) r).im = 0) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, -((fun _ : ℝ => (-1 : ℂ)) r).re ≤ 1 :=
  ⟨zero_le_one, continuousOn_const, fun _ _ => by simp, fun _ _ => by simp⟩

/-- Known answer: the free particle (`V = 0`) has no bound state, i.e. no upper zero of `F`. -/
private theorem free_no_upper_zero (k : ℂ) (hk : 0 < k.im) : jostFunction 1 (fun _ => 0) k ≠ 0 :=
  jostFunction_no_upper_zero_of_nonneg 1 (fun _ => 0) zero_le_one continuousOn_const
    (fun _ _ => rfl) (fun _ _ => le_rfl) k hk

/-- Known answer: the free upper zero set is empty. -/
private theorem free_upper_zeros_empty :
    {k : ℂ | 0 < k.im ∧ jostFunction 1 (fun _ => 0) k = 0} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun k hk => free_no_upper_zero k hk.1 hk.2

/-- For the unit square well every upper zero is `iκ` with `0 < κ` and `κ² < 1`. -/
private theorem square_well_zero_location (k : ℂ) (hk : 0 < k.im)
    (hF : jostFunction 1 (fun _ => -1) k = 0) : ∃ κ : ℝ, 0 < κ ∧ κ ^ 2 < 1 ∧ k = I * κ :=
  jostFunction_upper_zero_eq 1 (fun _ => -1) zero_le_one continuousOn_const
    (fun _ _ => by simp) 1 (fun _ _ => by simp) k hk hF

/-- For the unit square well the upper zeros are finitely many. -/
private theorem square_well_zeros_finite :
    Set.Finite {k : ℂ | 0 < k.im ∧ jostFunction 1 (fun _ => -1) k = 0} :=
  jostFunction_upper_zeros_finite 1 (fun _ => -1) zero_le_one continuousOn_const
    (fun _ _ => by simp)

end Coelestis.AdvancedQuantum.JostZeroFiniteTest
