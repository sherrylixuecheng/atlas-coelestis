import Coelestis.SolidElectronic.GrapheneDiracPoints

/-!
# Tests for BS-18 · Dirac points of the nearest-neighbour honeycomb tight-binding model

1. **The hypotheses can hold together**: with `t = 1`, `a = 1` (so `t > 0`, `a > 0`) the
   band-touching characterisation applies at `K` (with `G = 0`) and the bands do touch there; the
   dispersion bound at `q = 0` reads `0 ≤ 0`.
2. **Known answer at Γ**: `f(0) = 3`, so the band edges at the zone centre are `±3t`, the
   characteristic polynomial for `t = 1` is `(X + 3)(X − 3)`, and Γ is not a Dirac point.
3. **Known answer at M**: at `M = (2π/(3a), 0)`, the midpoint of a zone edge, `|f(M)| = 1`, so the
   bands are `±t` there (the saddle points of the π bands).
4. **Lattice periodicity**: `K + b₁` is again a zero of `f`.
-/

namespace Coelestis.SolidElectronic.Test

open Coelestis.SolidElectronic Complex Polynomial

/-- Test 1: the hypotheses `t > 0`, `a ≠ 0` hold together and the bands touch at `K`. -/
example : honeycombUpperBand 1 1 (diracK 1) = honeycombLowerBand 1 1 (diracK 1) :=
  (honeycombBands_touch_iff one_pos one_ne_zero _).mpr (Or.inl ⟨0, 0, by simp⟩)

/-- Test 1: the dispersion bound applies with `t = a = 1`; at `q = 0` both sides vanish. -/
example : |honeycombUpperBand 1 1 (diracK 1 + 0) - 3 * 1 * 1 / 2 * Real.sqrt (0 ^ 2 + 0 ^ 2)| ≤
    3 * 1 * 1 ^ 2 * ((0 : ℝ) ^ 2 + 0 ^ 2) :=
  honeycombUpperBand_diracK_linear (q := (0, 0)) zero_le_one one_pos

/-- Test 2: the band edges at Γ are `±3t`. -/
example (t a : ℝ) :
    honeycombUpperBand t a (0, 0) = 3 * t ∧ honeycombLowerBand t a (0, 0) = -(3 * t) := by
  simp only [honeycombUpperBand, honeycombLowerBand, honeycombStructureFactor_zero]
  constructor <;> norm_num <;> ring

/-- Test 2: for `t = 1` the characteristic polynomial at Γ is `(X + 3)(X − 3)`. -/
example (a : ℝ) : (honeycombHamiltonian 1 a (0, 0)).charpoly = (X + C 3) * (X - C 3) := by
  rw [honeycombHamiltonian_charpoly]
  simp only [honeycombUpperBand, honeycombLowerBand, honeycombStructureFactor_zero]
  norm_num

/-- Test 2: Γ is not a Dirac point (for `t > 0` the bands do not touch there). -/
example : honeycombUpperBand 1 1 (0, 0) ≠ honeycombLowerBand 1 1 (0, 0) := by
  rw [Ne, honeycombUpperBand_eq_lowerBand_iff one_pos, honeycombStructureFactor_zero]
  norm_num

/-- Test 3: the bands at M are `±t`. -/
example (t : ℝ) :
    honeycombUpperBand t 1 (2 * Real.pi / (3 * 1), 0) = t ∧
      honeycombLowerBand t 1 (2 * Real.pi / (3 * 1), 0) = -t := by
  simp only [honeycombUpperBand, honeycombLowerBand, norm_honeycombStructureFactor_M one_ne_zero]
  constructor <;> ring

/-- Test 4: `K + b₁` is again a zero of `f`. -/
example {a : ℝ} (ha : a ≠ 0) :
    honeycombStructureFactor a (diracK a + honeycombReciprocalVector₁ a) = 0 :=
  (honeycombStructureFactor_eq_zero_iff ha _).mpr (Or.inl ⟨1, 0, by simp⟩)

end Coelestis.SolidElectronic.Test
