import Coelestis.GeneralRelativity.StaticVacuumSchwarzschildMass

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open GRLab Set

example : ∃! M : ℝ, ∀ r ∈ Ioo (1 : ℝ) 2, (1 : ℝ) = 1 - 2 * M / r := by
  refine ⟨0, by simp, ?_⟩
  intro m hm
  have h := hm (3 / 2) (by norm_num)
  linarith

end Coelestis.GeneralRelativity
