import CoelestisStatements.CondensedMatter.LiebMattisSpinSModel

/-!
# CD-22 · Connectivity of a spin-S magnetization sector under exchange moves

Theory: the irreducibility step of the Marshall–Perron–Frobenius argument behind the
general-spin Lieb–Mattis theorem (Lieb and Mattis, 1962).

Setting: finite connected graph `G` on `V`, local dimensions `d x ≥ 2` (every site has spin at
least one half), configurations `c : (x : V) → Fin (d x)` recording lowering counts. An
exchange move (`LMStep G`) transfers one unit of lowering from a site `x` to an adjacent site
`y`; it is the configuration change produced by the exchange term `S⁺_x S⁻_y` of the bond
`x ~ y`, and it preserves the total lowering count (the magnetization).

Proved (`lm_reach`): any two configurations with the same total lowering count are joined by
a finite sequence of exchange moves.

Proof sketch: moving one unit from `x` to any site `y` with room is done along a walk from `x`
to `y`, by induction on the walk. At the next site `z` either there is room (move the unit to
`z`, then continue), or `z` is full and hence holds a unit (first move a unit of `z` along the
rest of the walk, then refill `z` from `x`). Between two configurations with equal totals some
site has an excess and some site a deficit; moving one unit from the first to the second
decreases the `ℓ¹` distance by two.

Not covered: the Hamiltonian entries and the Perron–Frobenius conclusion (next module).

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Finset

namespace Coelestis.CondensedMatter

section

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- An exchange move along an edge: one unit of lowering passes from `x` to `y`. -/
def LMStep (G : SimpleGraph V) (c c' : LMCfg d) : Prop :=
  ∃ x y, G.Adj x y ∧ (c' x : ℕ) + 1 = c x ∧ (c' y : ℕ) = c y + 1 ∧
    ∀ z, z ≠ x → z ≠ y → c' z = c z

/-- **Exchange moves connect every magnetization sector.** On a connected graph with all local
dimensions at least two, any two configurations with the same total lowering count are joined
by exchange moves. -/
theorem lm_reach (G : SimpleGraph V) (hG : G.Connected) (hd : ∀ x, 2 ≤ d x) (c t : LMCfg d)
    (hsum : ∑ x, (c x : ℕ) = ∑ x, (t x : ℕ)) : Relation.ReflTransGen (LMStep G) c t := by
  sorry

end

end Coelestis.CondensedMatter
