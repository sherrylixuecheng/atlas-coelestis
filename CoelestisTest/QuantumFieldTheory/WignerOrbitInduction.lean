import Coelestis.QuantumFieldTheory.WignerOrbitInduction

/-! Known-answer checks for `WignerOrbitInduction`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example {G X : Type*} [Group G] [MulAction G X] (o : X) (b : X → G)
    (hb : ∀ x, b x • o = x) (x : X) :
    wignerOrbitCocycle o b hb (1 * 1) x = 1 := by
  simpa using wigner_orbit_cocycle_one o b hb x

/-- Boosts `x ↦ swap 0 x` for `S₃` acting on `Fin 3` with base point `0`. -/
private theorem swapBoost (x : Fin 3) : Equiv.swap (0 : Fin 3) x • (0 : Fin 3) = x := by
  simp [Equiv.Perm.smul_def]

private abbrev σ01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private abbrev σ12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Known answer in the non-abelian group `S₃`: the little-group element of
`g = (1 2)` at `x = 1` is `(0 2)⁻¹ (1 2) (0 1) = (1 2)`, a non-trivial stabilizer element. -/
example : ((wignerOrbitCocycle (0 : Fin 3) (fun x : Fin 3 => Equiv.swap (0 : Fin 3) x)
    swapBoost σ12 1 : MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)) :
      Equiv.Perm (Fin 3)) = σ12 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide

/-- The cocycle identity for two non-commuting transpositions in `S₃`. -/
example : wignerOrbitCocycle (0 : Fin 3) (fun x : Fin 3 => Equiv.swap (0 : Fin 3) x) swapBoost
    (σ01 * σ12) 2 =
      wignerOrbitCocycle (0 : Fin 3) (fun x : Fin 3 => Equiv.swap (0 : Fin 3) x) swapBoost σ01
        (σ12 • (2 : Fin 3)) *
      wignerOrbitCocycle (0 : Fin 3) (fun x : Fin 3 => Equiv.swap (0 : Fin 3) x) swapBoost σ12 2 :=
  wigner_orbit_cocycle _ _ _ _ _ _

end Coelestis.QuantumFieldTheory
