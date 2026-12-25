import Coelestis.CondensedMatter.LiebMattisSpinSConnectivity

/-!
CD-22 · Checks of exchange-move connectivity for spin S.

Known answers on two spin-one sites (`d x = 3`) joined by an edge: moving one unit of lowering
from site `0` to site `1` takes `(1, 0)` to `(0, 1)`, and no exchange move changes the total
lowering count, so `(1, 0)` cannot reach `(0, 0)` in one move.

Non-vacuity: `lm_reach` joins `(2, 0)` and `(0, 2)` (both with two lowerings), which needs two
successive moves.
-/

set_option autoImplicit false
open Coelestis.CondensedMatter

private abbrev d3 : Fin 2 → ℕ := fun _ => 3

/-- The configuration with lowering counts `a` on site `0` and `b` on site `1`. -/
private def cfg (a b : Fin 3) : LMCfg d3 := fun x => (![a, b] x : Fin 3)

-- Known answer: a single exchange move along the edge.
example : LMStep (⊤ : SimpleGraph (Fin 2)) (cfg 1 0) (cfg 0 1) :=
  ⟨0, 1, by decide, rfl, rfl, fun z h0 h1 => by fin_cases z <;> simp_all [cfg]⟩

-- Known answer: an exchange move cannot change the total lowering count.
example : ¬ LMStep (⊤ : SimpleGraph (Fin 2)) (cfg 1 0) (cfg 0 0) := by
  rintro ⟨x, y, hxy, h1, h2, -⟩
  fin_cases x <;> fin_cases y <;> simp_all [cfg]

-- Non-vacuity: `(2, 0)` and `(0, 2)` are joined by exchange moves.
example : Relation.ReflTransGen (LMStep (⊤ : SimpleGraph (Fin 2)))
    (cfg 2 0) (cfg 0 2) :=
  lm_reach ⊤ SimpleGraph.connected_top (fun _ => by norm_num [d3]) _ _
    (by simp [cfg, Fin.sum_univ_two])
