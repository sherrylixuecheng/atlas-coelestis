import Coelestis.CondensedMatter.OneHoleSpinLift

/-!
# Tests for one-hole spin configurations and the scalar eigenvector lift (supporting module, used by CD-77)

* Known answers: on three sites, moving the hole from site 0 to site 1 relabels the
  occupied site 1 as site 0 and keeps site 2; the uniform spin configuration is fixed.
* The spin hop is a bijection between the two hole fibers.
* Non-vacuity of the lift: on two sites the all-ones hopping matrix has the eigenvector
  `p = (1, 1)` with eigenvalue 2, and the theorem lifts it.
-/

set_option autoImplicit false
namespace Coelestis.CondensedMatter

/-- The occupied site 1 becomes site 0 when the hole moves from 0 to 1. -/
example : (oneHoleOccupiedSwap (0 : Fin 3) 1 ⟨1, by decide⟩).val = 0 := by
  simp [oneHoleOccupiedSwap]

/-- A spectator site keeps its label. -/
example : (oneHoleOccupiedSwap (0 : Fin 3) 1 ⟨2, by decide⟩).val = 2 := by
  simp [oneHoleOccupiedSwap, Equiv.swap_apply_of_ne_of_ne]

example : oneHoleSpinHop false true (fun _ => true) = fun _ => true := by rfl

example : Function.Bijective (oneHoleSpinHop false true) :=
  oneHole_spin_hop_bijective _ _

/-- Non-vacuity: a genuine eigenvector of a two-site hopping matrix lifts. -/
example :=
  oneHole_scalar_eigenvector_lift (ι := Fin 2) (fun _ _ => (1 : ℝ)) (fun _ => 1) 2
    (fun _ => by norm_num [Fin.sum_univ_two])

end Coelestis.CondensedMatter
