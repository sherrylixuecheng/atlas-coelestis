import Coelestis.Inorganic.SkeletalElectronPairs

/-!
# Tests for the skeletal MO model of the Wade–Mingos rules (IC-09)

Non-vacuity: the hypotheses of the closo theorem hold together for the octahedron
(`n = 6`, `B₆H₆²⁻`) and the icosahedron (`n = 12`, `B₁₂H₁₂²⁻`) with radial resonance integral
`β = -1` and the King–Rouvray pairing tangential block (`B = -1`, each tangential orbital paired
with one partner). Known answers: entries of the radial block, skeletal electron counts of
`B₆H₆²⁻`, `B₁₂H₁₂²⁻`, `1,2-C₂B₁₀H₁₂`, nido `B₅H₉` and arachno `B₄H₁₀`, and the bonding count of
a two-level pairing block.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic.Test

open Coelestis.Inorganic Matrix

/-- Known answer: an off-diagonal radial entry is `β`, a diagonal one is zero. -/
example : radialHamiltonian 6 (-1) 0 1 = -1 := by
  simp [radialHamiltonian]

example : radialHamiltonian 6 (-1) 2 2 = 0 := by
  simp [radialHamiltonian]

/-- Known answer: the pairing block entry between partners is the coupling. -/
example : chiralTangential (-(1 : Matrix (Fin 6) (Fin 6) ℝ)) (Sum.inl 3) (Sum.inr 3) = -1 := by
  simp [chiralTangential]

/-- Known answer: a single bonding/antibonding pair (ethylene-like dimer) has one bonding level. -/
example : bondingCount (chiralTangential (!![(-1 : ℝ)])) = 1 :=
  chiralTangential_bonding _ (by simp)

/-- Known answers of the vertex bookkeeping. -/
example : skeletalElectrons 6 0 0 (-2) = 14 := by norm_num [skeletalElectrons]
example : skeletalElectrons 12 0 0 (-2) = 26 := by norm_num [skeletalElectrons]
example : skeletalElectrons 10 2 0 0 = 26 := by norm_num [skeletalElectrons]
example : skeletalElectrons 5 0 4 0 = 2 * (5 + 2) := by norm_num [skeletalElectrons]
example : skeletalElectrons 4 0 6 0 = 2 * (4 + 3) := by norm_num [skeletalElectrons]

/-- Radial known answers: the octahedral and icosahedral radial blocks have one bonding level. -/
example : bondingCount (radialHamiltonian 6 (-1)) = 1 := radial_one_bonding (by norm_num) (by norm_num)
example : bondingCount (radialHamiltonian 12 (-1)) = 1 := radial_one_bonding (by norm_num) (by norm_num)

/-- Octahedral skeletal Hamiltonian (`n = 6`): radial `K₆` block and pairing tangential block. -/
noncomputable def octahedronSkeletal :
    Matrix (Fin 6 ⊕ (Fin 6 ⊕ Fin 6)) (Fin 6 ⊕ (Fin 6 ⊕ Fin 6)) ℝ :=
  Matrix.fromBlocks (radialHamiltonian 6 (-1)) 0 0 (chiralTangential (-(1 : Matrix (Fin 6) (Fin 6) ℝ)))

/-- Icosahedral skeletal Hamiltonian (`n = 12`). -/
noncomputable def icosahedronSkeletal :
    Matrix (Fin 12 ⊕ (Fin 12 ⊕ Fin 12)) (Fin 12 ⊕ (Fin 12 ⊕ Fin 12)) ℝ :=
  Matrix.fromBlocks (radialHamiltonian 12 (-1)) 0 0
    (chiralTangential (-(1 : Matrix (Fin 12) (Fin 12) ℝ)))

private lemma neg_one_det_ne_zero (n : ℕ) : (-(1 : Matrix (Fin n) (Fin n) ℝ)).det ≠ 0 := by
  rw [Matrix.det_neg, Matrix.det_one]
  simp

/-- Non-vacuity witness: octahedron, 7 bonding skeletal levels. -/
theorem octahedron_bonding : bondingCount octahedronSkeletal = 7 :=
  closo_skeletal_pairs _ _ (β := -1) (by norm_num) (by norm_num) (by simp)
    (chiralTangential_isHermitian _) (chiralTangential_chiral _)
    (chiralTangential_det_ne_zero _ (neg_one_det_ne_zero 6)) rfl

/-- Non-vacuity witness: icosahedron, 13 bonding skeletal levels. -/
example : bondingCount icosahedronSkeletal = 13 :=
  closo_skeletal_pairs _ _ (β := -1) (by norm_num) (by norm_num) (by simp)
    (chiralTangential_isHermitian _) (chiralTangential_chiral _)
    (chiralTangential_det_ne_zero _ (neg_one_det_ne_zero 12)) rfl

/-- `B₆H₆²⁻` satisfies the closed-shell hypothesis of the octahedral model. -/
example : skeletalElectrons 6 0 0 (-2) = 2 * (bondingCount octahedronSkeletal : ℤ) := by
  rw [octahedron_bonding]
  norm_num [skeletalElectrons]

/-- In the octahedral model any closed-shell `B₆H₆^q` has `q = -2`. -/
example (q : ℤ) (hFill : skeletalElectrons 6 0 0 q = 2 * (bondingCount octahedronSkeletal : ℤ)) :
    q = -2 :=
  closo_borane_dianion octahedronSkeletal _ q (β := -1) (by norm_num) (by norm_num)
    (by simp) (chiralTangential_isHermitian _) (chiralTangential_chiral _)
    (chiralTangential_det_ne_zero _ (neg_one_det_ne_zero 6)) rfl hFill

/-- Nido `B₅H₉` on the octahedral parent: all hypotheses hold and the count is `2(5 + 2)`. -/
example : skeletalElectrons 5 0 4 0 = 2 * ((5 : ℤ) + 2) :=
  nido_electron_count (n := 5) octahedronSkeletal _ 5 0 4 0 rfl (β := -1) (by norm_num)
    (by norm_num) (by simp) (chiralTangential_isHermitian _) (chiralTangential_chiral _)
    (chiralTangential_det_ne_zero _ (neg_one_det_ne_zero 6)) rfl
    (by rw [octahedron_bonding]; norm_num [skeletalElectrons])

/-- Arachno `B₄H₁₀` on the octahedral parent: the count is `2(4 + 3)`. -/
example : skeletalElectrons 4 0 6 0 = 2 * ((4 : ℤ) + 3) :=
  arachno_electron_count (n := 4) octahedronSkeletal _ 4 0 6 0 rfl (β := -1) (by norm_num)
    (by norm_num) (by simp) (chiralTangential_isHermitian _) (chiralTangential_chiral _)
    (chiralTangential_det_ne_zero _ (neg_one_det_ne_zero 6)) rfl
    (by rw [octahedron_bonding]; norm_num [skeletalElectrons])

end Coelestis.Inorganic.Test
