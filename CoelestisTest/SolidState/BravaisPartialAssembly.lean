import Coelestis.SolidState.BravaisPartialAssembly

namespace Coelestis.SolidState

namespace Coelestis.SolidState

example : (∀ a c x y z : ℝ,
    a ^ 2 * (x ^ 2 + y ^ 2) + c ^ 2 * z ^ 2 =
      (a ^ 2 / 2) * ((x + y) ^ 2 + (x - y) ^ 2) + c ^ 2 * z ^ 2) :=
  (bravais_partial_assembly).1

example : (∀ x y z : ℤ,
    (x, y, z) ∈ Set.range rhombohedralHexReindex ↔
      3 ∣ x + z ∧ 3 ∣ z - y) := (bravais_partial_assembly).2.1

end Coelestis.SolidState

example : (∀ b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
    ∃ w, Relation.ReflTransGen SellingStep (superbaseOfBasis b) w ∧
      IsSuperbase (Submodule.span ℤ (Set.range b)) w ∧ IsObtuseSuperbase w) :=
  (bravais_partial_assembly_selling_centering_gram).1

example : (∀ w : Fin 3 → ℝ, 0 < w 0 → w 0 < w 1 → w 1 < w 2 →
    ∀ M : Matrix (Fin 3) (Fin 3) ℤ,
    (∀ i j, orthorhombicGram w (fun k => M k i) (fun k => M k j) =
      if i = j then w i else 0) ↔
    ((∀ i j, i ≠ j → M i j = 0) ∧ (∀ i, M i i = 1 ∨ M i i = -1))) :=
  (bravais_partial_assembly_selling_centering_gram).2.2

end Coelestis.SolidState
