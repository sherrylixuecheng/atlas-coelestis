import Coelestis.GeneralRelativity.HawkingPenroseHorismosBottleneck

open Coelestis.GeneralRelativity


open Set

/-- A crossing of the positive half-line meets its boundary point. -/
example (p : Path (-1 : ℝ) 1) : ∃ s, p s ∈ Icc (0 : ℝ) 0 := by
  obtain ⟨s, hs⟩ := hawking_penrose_path_meets_horismos
    (J := Ici (0 : ℝ)) (I := Ioi (0 : ℝ)) isClosed_Ici isOpen_Ioi Ioi_subset_Ici_self
    (by norm_num) (by norm_num) p
  exact ⟨s, hs.1, le_of_not_gt hs.2⟩
