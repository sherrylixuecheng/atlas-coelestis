import Coelestis.SolidState.PrimitiveOrthorhombicHolohedry

open Coelestis.SolidState

example : orthorhombicGram ![1, 2, 4] ![1, -2, 0] ![2, 1, 3] = -2 := by
  norm_num [orthorhombicGram, Fin.sum_univ_three]

example :
    ∀ i j, orthorhombicGram ![1, 2, 4] (fun k => (1 : Matrix (Fin 3) (Fin 3) ℤ) k i)
      (fun k => (1 : Matrix (Fin 3) (Fin 3) ℤ) k j) = if i = j then (![1, 2, 4] : Fin 3 → ℝ) i else 0 := by
  apply (primitive_orthorhombic_gram_stabilizer ![1, 2, 4] (by norm_num) (by norm_num)
    (by norm_num) _).mpr
  constructor
  · intro i j hij
    simp [Matrix.one_apply, hij]
  · intro i
    simp [Matrix.one_apply]
