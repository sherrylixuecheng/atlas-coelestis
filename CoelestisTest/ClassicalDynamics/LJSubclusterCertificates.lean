import Coelestis.ClassicalDynamics.LJSubclusterCertificates

/-! MD-10 · A nonconsecutive retained pair at unit distance saturates the pair bound. -/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel

private noncomputable def triple : Config 3 := fun i k =>
  if k = 0 then (if i = 0 then 0 else if i = 1 then 2 else 1) else 0

example : CollisionFree triple := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [triple, sqDist, Fin.sum_univ_succ] at *

example : inducedEnergy triple {0, 2} = -1 := by
  have hp : inducedPairs ({0, 2} : Finset (Fin 3)) = {(0, 2)} := by decide
  rw [inducedEnergy, hp, Finset.sum_singleton]
  norm_num [triple, sqDist, Fin.sum_univ_succ, ljPair]

example (X : Config 8) (hf : CollisionFree X) (S : Finset (Fin 8)) (hs : S.card = 2) :
    -1 ≤ inducedEnergy X S := by
  refine lj_inducedEnergy_lower_bound (m := 2) ?_ X hf S hs
  intro Y _
  have hp : unorderedPairs 2 = {(0, 1)} := by decide
  rw [ljEnergy, hp, Finset.sum_singleton]
  exact ljPair_ge_neg_one (sqDist Y 0 1)

end Coelestis.ClassicalDynamics
