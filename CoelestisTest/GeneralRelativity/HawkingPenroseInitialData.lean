import Coelestis.GeneralRelativity.HawkingPenroseInitialData

set_option autoImplicit false

open Coelestis.GeneralRelativity

example : IsCompact {p : ℝ × ℝ | p.1 ∈ ({0} : Set ℝ) ∧ (1 : ℝ) * ‖p.2‖ ^ 2 ≤ 1} :=
  hawking_penrose_compact_chart_initial_data _ isCompact_singleton (fun _ => 1)
    continuous_const 1 one_pos (fun _ _ => le_rfl)

/-- Non-trivial data: the slab `K = [1, 2]` with the non-constant coefficient `a x = x²`
(bounded below by `c = 1` on `K`) and a two-dimensional fibre. -/
example : IsCompact {p : ℝ × EuclideanSpace ℝ (Fin 2) |
    p.1 ∈ Set.Icc (1 : ℝ) 2 ∧ p.1 ^ 2 * ‖p.2‖ ^ 2 ≤ 1} :=
  hawking_penrose_compact_chart_initial_data (Set.Icc (1 : ℝ) 2) isCompact_Icc (fun x => x ^ 2)
    (continuous_pow 2) 1 one_pos (fun x hx => by nlinarith [hx.1])

