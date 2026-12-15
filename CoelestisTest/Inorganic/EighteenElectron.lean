import Coelestis.Inorganic.EighteenElectron

namespace Coelestis.Inorganic

open scoped BigOperators

/-- Cobaltocenium: two Cp groups supply four L and two X functions.
The total charge is +1 and the metal is formally Co(III). -/
example : ionicLXCount 9 3 4 2 = neutralLXCount 9 1 4 2 ∧
    neutralLXCount 9 1 4 2 = 18 := by
  exact ⟨lx_electron_counts_agree 9 4 2 (by decide), by decide⟩

/-- The fully paired occupation is attainable in the finite model. -/
example : (∑ _i : Fin 9, (2 : ℕ)) = 18 :=
  (nine_orbital_saturation (fun _ => 2) (fun _ => le_rfl)).2 (fun _ => rfl)

end Coelestis.Inorganic
