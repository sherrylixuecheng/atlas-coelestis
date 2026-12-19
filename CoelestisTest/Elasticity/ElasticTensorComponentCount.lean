import Coelestis.Elasticity.ElasticTensorComponentCount

set_option autoImplicit false

namespace Coelestis.Elasticity

open Sym2

example : elasticComponentIndex 1 0 2 1 = elasticComponentIndex 2 1 0 1 := by
  unfold elasticComponentIndex
  rw [Sym2.eq_swap (a := (1 : Fin 3)) (b := 0), Sym2.eq_swap
    (a := s((0 : Fin 3), 1)) (b := s((2 : Fin 3), 1))]

example : Nat.card (Sym2 (Fin 3)) = 6 := by
  rw [Sym2.natCard, Nat.card_fin]
  decide

private def volumetricTensor (i j k l : Fin 3) : ℝ :=
  (if i = j then 1 else 0) * (if k = l then 1 else 0)

example : volumetricTensor 0 0 0 0 = 1 ∧
    ∃! a : Sym2 (Sym2 (Fin 3)) → ℝ, ∀ i j k l,
      volumetricTensor i j k l = a (elasticComponentIndex i j k l) := by
  refine ⟨by norm_num [volumetricTensor],
    (elastic_tensor_symmetries_iff_unique_coefficients volumetricTensor).mp ?_⟩
  intro i j k l
  refine ⟨?_, ?_, ?_⟩
  · simp [volumetricTensor, eq_comm]
  · simp [volumetricTensor, eq_comm]
  · exact mul_comm _ _

end Coelestis.Elasticity
