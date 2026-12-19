import Coelestis.GeneralRelativity.HawkingPenroseInitialData

set_option autoImplicit false

open Coelestis.GeneralRelativity

example : IsCompact {p : ℝ × ℝ | p.1 ∈ ({0} : Set ℝ) ∧ (1 : ℝ) * ‖p.2‖ ^ 2 ≤ 1} :=
  hawking_penrose_compact_chart_initial_data _ isCompact_singleton (fun _ => 1)
    continuous_const 1 one_pos (fun _ _ => le_rfl)
