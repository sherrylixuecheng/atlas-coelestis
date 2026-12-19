import Coelestis.SolidState.RhombohedralHexagonalCell

set_option autoImplicit false

open Coelestis.SolidState

example : (2, 1, 1) ∈ Set.range rhombohedralHexReindex :=
  ⟨(1, 0, 0), by decide⟩

example : (1, 0, 0) ∉ Set.range rhombohedralHexReindex := by
  rw [rhombohedral_hex_range]
  norm_num
