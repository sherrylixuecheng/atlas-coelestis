import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# PP-30 · Tree-level electroweak neutral mass eigenmodes

The neutral quadratic form from the Higgs doublet at symmetry-breaking
scale v is v²(g W³−g′B)²/4. In this two-component sector the neutral
mass matrix has a photon null vector (g′,g) and Z eigenvector (g,−g′).
For positive g and v the input charged mass squared v²g²/4 yields the
usual squared tree-level mass relation.
-/

namespace Coelestis.ParticlePhysics

open Matrix

/-- Tree-level neutral mass-squared matrix in the (W³,B) basis. -/
noncomputable def electroweakNeutralMassSq (v g gp : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (v ^ 2 / 4) • !![g ^ 2, -(g * gp); -(g * gp), gp ^ 2]

/-- The photon mode is massless, and the Z mode carries mass squared v²(g²+g′²)/4. -/
theorem electroweak_neutral_modes (v g gp : ℝ) :
    electroweakNeutralMassSq v g gp *ᵥ ![gp, g] = 0 ∧
    electroweakNeutralMassSq v g gp *ᵥ ![g, -gp] =
      (v ^ 2 * (g ^ 2 + gp ^ 2) / 4) • (![g, -gp] : Fin 2 → ℝ) := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [electroweakNeutralMassSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply] <;>
    ring

/-- With cos θW = g/√(g²+g′²), the charged and Z masses obey mW² = mZ² cos² θW. -/
theorem electroweak_mass_relation (v : ℝ) {g gp : ℝ} (hg : 0 < g) :
    v ^ 2 * g ^ 2 / 4 = (v ^ 2 * (g ^ 2 + gp ^ 2) / 4) *
      (g / Real.sqrt (g ^ 2 + gp ^ 2)) ^ 2 := by
  have h : 0 < g ^ 2 + gp ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt h.le]
  field_simp [h.ne']

end Coelestis.ParticlePhysics
