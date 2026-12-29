import Coelestis.Microstructure.RayleighPlateauCriticalArea

/-!
# MK-54 · A finite critical cosine perturbation

A unit-radius cylinder with wave number one and amplitude one half keeps
its enclosed volume and has strictly smaller lateral area. The normalized
area upper bound is the explicit value `(19/18)/√(9/8)`.
-/

namespace Coelestis.Microstructure.RayleighPlateauCriticalAreaTest

example : enclosedVolume 1 1 (1 / 2) = enclosedVolume 1 1 0 ∧
    lateralArea 1 1 (1 / 2) < lateralArea 1 1 0 :=
  rayleigh_plateau_critical_area_decreases 1 1 (1 / 2) one_pos one_pos
    (by norm_num) (by norm_num) (by norm_num)

example : lateralArea 1 1 (1 / 2) / lateralArea 1 1 0 ≤
    (19 / 18) / Real.sqrt (9 / 8) := by
  have h := rayleigh_plateau_critical_area_upper 1 1 (1 / 2) one_pos one_pos
    (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end Coelestis.Microstructure.RayleighPlateauCriticalAreaTest
