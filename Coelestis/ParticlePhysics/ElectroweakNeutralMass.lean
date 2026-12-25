import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# PP-30 · Tree-level electroweak neutral mass eigenmodes

The neutral quadratic form from the Higgs doublet at symmetry-breaking
scale v is v²(g W³−g′B)²/4. In this two-component sector the neutral
mass matrix has a photon null vector (g′,g) and Z eigenvector (g,−g′).
For positive g and v the input charged mass squared v²g²/4 yields the
usual squared tree-level mass relation. The last section derives the neutral
matrix and the charged mass v²g²/4 from the gauge part of the Higgs kinetic
term at the vacuum (0, v/√2).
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

/-!
## The mass terms derived from the Higgs kinetic term

The gauge part of the covariant derivative on a hypercharge-1/2 Higgs doublet is
`D_μ φ ⊃ -i (g/2 W^a_μ σ^a + g'/2 B_μ) φ`. For one Lorentz component of real constant gauge
fields `(W¹, W², W³, B)` and the vacuum `φ₀ = (0, v/√2)`, with the Pauli matrices written out,
`|(-i M) φ₀|² = (v²/8) (g² (W¹² + W²²) + (g W³ - g' B)²)` (`higgs_kinetic_mass_form`). Hence the
charged mass term is `½ (v² g²/4)(W¹² + W²²)` and the neutral mass matrix is exactly
`electroweakNeutralMassSq` (`higgs_kinetic_electroweak_mass_terms`), so the photon/Z eigenmodes
and `m_W² = m_Z² cos² θ_W` follow from the Higgs kinetic term
(`electroweak_masses_from_higgs_kinetic`). Not covered: the derivative part of `D_μ`, gauge
fixing, the Higgs potential and its minimisation (`v` is supplied), loop corrections.
Proof sketch: compute the two components of `(-i M) φ₀` entrywise, take `normSq`, and use
`(v/√2)² = v²/2`. Added by Claude Opus 5.5 medium (built and verified as
`ParticlePhysics.PP30HiggsKineticMassTerms`, merged into this module on 2026-12-25).
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Matrix Complex

/-- Pauli matrix σ¹. -/
noncomputable def pp30PauliOne : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix σ². -/
noncomputable def pp30PauliTwo : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- Pauli matrix σ³. -/
noncomputable def pp30PauliThree : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The gauge connection `g/2 W^a σ^a + g'/2 B` acting on a hypercharge-1/2 doublet, for one
Lorentz component of constant real gauge fields. -/
noncomputable def higgsGaugeAction (g gp W1 W2 W3 B : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((g / 2 : ℝ) : ℂ) • ((W1 : ℂ) • pp30PauliOne + (W2 : ℂ) • pp30PauliTwo +
      (W3 : ℂ) • pp30PauliThree) +
    ((gp * B / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The Higgs vacuum `(0, v/√2)`. -/
noncomputable def higgsVacuum (v : ℝ) : Fin 2 → ℂ := ![0, ((v / Real.sqrt 2 : ℝ) : ℂ)]

/-- The gauge part of `|D_μ φ|²` at the vacuum: `∑ₖ |((-i M) φ₀)ₖ|²`. -/
noncomputable def higgsKineticMassForm (v g gp W1 W2 W3 B : ℝ) : ℝ :=
  ∑ k, Complex.normSq ((((-I) • higgsGaugeAction g gp W1 W2 W3 B) *ᵥ higgsVacuum v) k)

/-- First component of `(-i M) φ₀`. -/
theorem pp30_action_vacuum_zero (v g gp W1 W2 W3 B : ℝ) :
    (((-I) • higgsGaugeAction g gp W1 W2 W3 B) *ᵥ higgsVacuum v) 0 =
      -I * ((g / 2 * (v / Real.sqrt 2) : ℝ) : ℂ) * ((W1 : ℂ) - (W2 : ℂ) * I) := by
  simp [higgsGaugeAction, higgsVacuum, pp30PauliOne, pp30PauliTwo, pp30PauliThree,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- Second component of `(-i M) φ₀`. -/
theorem pp30_action_vacuum_one (v g gp W1 W2 W3 B : ℝ) :
    (((-I) • higgsGaugeAction g gp W1 W2 W3 B) *ᵥ higgsVacuum v) 1 =
      -I * (((gp * B - g * W3) / 2 * (v / Real.sqrt 2) : ℝ) : ℂ) := by
  simp [higgsGaugeAction, higgsVacuum, pp30PauliOne, pp30PauliTwo, pp30PauliThree,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- Squared moduli of the two components, for real amplitudes `α` and `β`. -/
theorem pp30_normSq_components (α β W1 W2 : ℝ) :
    Complex.normSq (-I * (α : ℂ) * ((W1 : ℂ) - (W2 : ℂ) * I)) +
        Complex.normSq (-I * (β : ℂ)) =
      α ^ 2 * (W1 ^ 2 + W2 ^ 2) + β ^ 2 := by
  simp [Complex.normSq_apply] <;> ring

/-- The Higgs kinetic term at the vacuum is `(v²/8)(g²(W¹²+W²²) + (gW³ - g'B)²)`. -/
theorem higgs_kinetic_mass_form (v g gp W1 W2 W3 B : ℝ) :
    higgsKineticMassForm v g gp W1 W2 W3 B =
      v ^ 2 / 8 * (g ^ 2 * (W1 ^ 2 + W2 ^ 2) + (g * W3 - gp * B) ^ 2) := by
  unfold higgsKineticMassForm
  rw [Fin.sum_univ_two, pp30_action_vacuum_zero, pp30_action_vacuum_one,
    pp30_normSq_components]
  have hSqrtTwo : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hVacSq : (v / Real.sqrt 2) ^ 2 = v ^ 2 / 2 := by rw [div_pow, hSqrtTwo]
  linear_combination ((g ^ 2 * (W1 ^ 2 + W2 ^ 2) + (g * W3 - gp * B) ^ 2) / 4) * hVacSq

/-- The Higgs kinetic term splits into the charged mass term `½ (v²g²/4)(W¹² + W²²)` and the
neutral term `½ xᵀ M x` with `x = (W³, B)` and `M = electroweakNeutralMassSq v g g'`. -/
theorem higgs_kinetic_electroweak_mass_terms (v g gp W1 W2 W3 B : ℝ) :
    higgsKineticMassForm v g gp W1 W2 W3 B =
      1 / 2 * (v ^ 2 * g ^ 2 / 4) * (W1 ^ 2 + W2 ^ 2) +
        1 / 2 * (![W3, B] ⬝ᵥ (electroweakNeutralMassSq v g gp *ᵥ ![W3, B])) := by
  rw [higgs_kinetic_mass_form]
  simp [electroweakNeutralMassSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Tree-level electroweak masses from the Higgs kinetic term: the mass terms are those of the
derived quadratic form, the photon is massless, the Z has mass squared `v²(g²+g'²)/4`, and the
derived charged mass squared `v²g²/4` equals `m_Z² cos² θ_W`. -/
theorem electroweak_masses_from_higgs_kinetic (v : ℝ) {g gp : ℝ} (hg : 0 < g) :
    (∀ W1 W2 W3 B : ℝ, higgsKineticMassForm v g gp W1 W2 W3 B =
      1 / 2 * (v ^ 2 * g ^ 2 / 4) * (W1 ^ 2 + W2 ^ 2) +
        1 / 2 * (![W3, B] ⬝ᵥ (electroweakNeutralMassSq v g gp *ᵥ ![W3, B]))) ∧
    electroweakNeutralMassSq v g gp *ᵥ ![gp, g] = 0 ∧
    electroweakNeutralMassSq v g gp *ᵥ ![g, -gp] =
      (v ^ 2 * (g ^ 2 + gp ^ 2) / 4) • (![g, -gp] : Fin 2 → ℝ) ∧
    v ^ 2 * g ^ 2 / 4 = (v ^ 2 * (g ^ 2 + gp ^ 2) / 4) *
      (g / Real.sqrt (g ^ 2 + gp ^ 2)) ^ 2 :=
  ⟨fun W1 W2 W3 B => higgs_kinetic_electroweak_mass_terms v g gp W1 W2 W3 B,
    (electroweak_neutral_modes v g gp).1, (electroweak_neutral_modes v g gp).2,
    electroweak_mass_relation v hg⟩

end Coelestis.ParticlePhysics
