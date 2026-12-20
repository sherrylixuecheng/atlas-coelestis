import Coelestis.CondensedMatter.TKNNLatticeChern

/-!
# CD-12 · Parent-level finite-grid TKNN quantization

The finite-grid human proof identifies the Berry-flux sum with an integer Chern
number.  This theorem exposes the quantized conductance consequence directly.
-/
set_option autoImplicit false
open scoped BigOperators
open Matrix QM.Finite
namespace Coelestis.CondensedMatter

variable {K a n : Type*} [AddCommGroup K] [Fintype K]
variable [Fintype a] [Fintype n] [DecidableEq n]

theorem tknn_parent_quantized_conductance
    (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0)
    (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (e h : ℝ) :
    gridHallConductance e h u x y = (e ^ 2 / h) * latticeChernNumber u x y := by
  obtain ⟨m, hm, hcm⟩ := gridHallConductance_quantized e h u x y hLinkX hLinkY
  rw [hcm]
  exact_mod_cast hm

end Coelestis.CondensedMatter
