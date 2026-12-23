import Coelestis.ChemicalEngineering.FickSlabL2Existence

/-!
# Tests for existence on a slab with square-integrable initial data (proposed CE-06 extension)

* Non-vacuity: the desorption problem (unit slab, `D = 1`, uniform initial concentration `1`,
  both faces held at `0`) meets all hypotheses even though the data are incompatible with the
  face values, and so does a slab with unequal faces `cLeft = 1`, `cRight = 3`.
* Known answer: the squared `L²` error used for initial attainment equals `L` for uniform data
  `1` against the zero profile on a slab of length `L = 2`.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering.Test

open MeasureTheory Set Filter Coelestis.ChemicalEngineering

/-- Uniform initial data on `(0, L]` are square integrable. -/
private theorem const_memLp_slab (L a : ℝ) :
    MemLp (fun _ : ℝ => a) 2 (volume.restrict (Ioc 0 L)) :=
  memLp_const a

/-- The desorption problem satisfies all hypotheses. -/
example := fick_slab_exists_of_memLp one_pos one_pos 0 0 (fun _ => 1)
  (const_memLp_slab 1 1)

/-- Unequal face concentrations with uniform initial data in a slab of length `2`. -/
example := fick_slab_exists_of_memLp (L := 2) (D := 1 / 2) (by norm_num) (by norm_num) 1 3
  (fun _ => 0) (const_memLp_slab 2 0)

/-- Known answer: `∫₀² (1 - 0)² dx = 2`. -/
example : ∫ x in (0 : ℝ)..2, ((fun _ : ℝ => (1 : ℝ)) x - 0) ^ 2 = 2 := by
  simp

end Coelestis.ChemicalEngineering.Test
