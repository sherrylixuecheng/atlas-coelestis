import Coelestis.CriticalPhenomena.SimonLiebVertexCut

open Coelestis.CriticalPhenomena.SimonCut

-- Two internal bonds lead to two distinct boundary sites.
example (J : Fin 4 × Fin 4 → ℝ) (h : ∀ e, 0 ≤ J e) :
    corr J ({(0,1),(0,2)} ∪ {(1,3),(2,3)}) 0 3 ≤
      ∑ z ∈ ({1,2} : Finset (Fin 4)), corr J {(0,1),(0,2)} 0 z *
        corr J ({(0,1),(0,2)} ∪ {(1,3),(2,3)}) z 3 :=
  simon_lieb_vertex_cut J h {(0,1),(0,2)} {(1,3),(2,3)} (by decide)
    0 3 {0,1,2} {1,2} (by decide) (by decide) (by decide) (by decide)

example (J : Fin 2 × Fin 2 → ℝ) : corr J ∅ 0 0 = 1 := by
  simp [corr, pair, weight] <;> norm_num

-- One isolated vertex has empty boundary and unit self-correlation.
example : corr (fun _ : Fin 1 × Fin 1 => 0) ∅ 0 0 ≤
    Real.exp (((0 : ℝ) / 1 - 1) * Real.log (1/2)) := by
  simpa only [Nat.cast_zero, Nat.cast_one] using
    simon_lieb_gibbs_decay (n := 1) (fun _ => 0) (fun _ => le_rfl)
      ∅ (fun _ => ∅) (fun _ => Finset.univ) (fun _ => ∅) (fun _ _ => 0)
      1 (1/2) (by decide) (by norm_num) (by norm_num)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by intro x; norm_num) 0 0
