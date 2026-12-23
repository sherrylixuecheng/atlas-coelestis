import Coelestis.SolidState.BravaisCenteringAssembly

namespace Coelestis.SolidState

example : ∀ S : Set OrthoParity, 0 ∈ S →
    (∀ u ∈ S, ∀ v ∈ S, u + v ∈ S) →
    (1,0,0) ∉ S → (0,1,0) ∉ S → (0,0,1) ∉ S →
    (∀ u ∈ S, basalSwap u ∈ S) →
    S = orthoP ∨ S = orthoC ∨ S = orthoI ∨ S = orthoF := by
  exact tetragonal_half_grid_centering

example : ∀ S : Set OrthoParity, 0 ∈ S →
    (∀ u ∈ S, ∀ v ∈ S, u + v ∈ S) →
    (1,0,0) ∉ S → (0,1,0) ∉ S → (0,0,1) ∉ S →
    (∀ u ∈ S, orthoCycle u ∈ S) →
    S = orthoP ∨ S = orthoI ∨ S = orthoF := by
  exact cubic_half_grid_centering

example : ∀ L : AddSubgroup HexTriple,
    (∀ x y : ℤ, (x, y, 0) ∈ L ↔ 3 ∣ x ∧ 3 ∣ y) →
    (∀ z : ℤ, (0, 0, z) ∈ L ↔ 3 ∣ z) →
    (∀ x y z : ℤ, (x, y, z) ∈ L → (x - y, x, z) ∈ L) →
    (L : Set HexTriple) = hexPrimitive := by
  exact hex_sixfold_primitive

example : ∀ L : AddSubgroup HexTriple,
    (∀ x y : ℤ, (x, y, 0) ∈ L ↔ 3 ∣ x ∧ 3 ∣ y) →
    (∀ z : ℤ, (0, 0, z) ∈ L ↔ 3 ∣ z) →
    (∀ x y z : ℤ, (x, y, z) ∈ L → (-y, x - y, z) ∈ L) →
    (L : Set HexTriple) = hexPrimitive ∨
      (L : Set HexTriple) = hexCentered 1 ∨
      (L : Set HexTriple) = hexCentered (-1) := by
  exact hex_threefold_centering

end Coelestis.SolidState
