import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.NumberTheory.Real.Irrational
import WeylMagicFrontier.Pillar1_SICRefutation

/-!
# QI-112 · Complex Weyl overlap magnitudes of the qutrit integer witness

Interpret the encoded (3,4,5) fiducial as the complex vector (0,5,−3−4i).
Using an explicit primitive cube root and cyclic shifts, verify directly that
its squared norm is 50 and all eight nonidentity Weyl overlaps have squared
magnitude 625. Dividing by its squared norm in the inner product yields 1/4
for the normalized state's squared overlap. This bridges the encoded
fiducial to physical complex overlap data, without classifying Clifford
stabilizers.
-/

namespace Coelestis.QuantumInformation

open scoped ComplexConjugate

/-- A primitive cube root for the clock phases. -/
noncomputable def qutritCubeRoot : ℂ := (-1 / 2 : ℝ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

/-- The rational-circle complex witness before normalization. -/
def qutritComplexWitness : Fin 3 → ℂ := ![0, 5, -3 - 4 * Complex.I]

/-- The overlap of the unnormalized witness with a cyclic Weyl displacement. -/
noncomputable def qutritWeylOverlap (p q : Fin 3) : ℂ :=
  ∑ j : Fin 3, conj (qutritComplexWitness j) *
    (qutritCubeRoot ^ (q.val * j.val) * qutritComplexWitness (j + p))

/-- The eight nontrivial complex Weyl overlaps of the normalized witness have square 1/4. -/
theorem qutrit_complex_weyl_witness :
    (∑ i : Fin 3, Complex.normSq (qutritComplexWitness i)) = 50 ∧
      ∀ p q : Fin 3, p ≠ 0 ∨ q ≠ 0 →
        Complex.normSq (qutritWeylOverlap p q / 50) = 1 / 4 := by
  sorry

end Coelestis.QuantumInformation

-- ==== appended: R-QI56 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
# QI-56 · The full complex qutrit Clifford group and the stabilizer of the (3,4,5) witness

Appended by Claude Opus 5.5 medium (R-QI56, 2026-12-25) to the QI-112 host. The vendored file
`WeylMagicFrontier.Pillar1_SICRefutation` computes over the exact cyclotomic ring `Zeta12` with an
enumeration `allPCliff3` of 216 encoded elements `(p, q, F)`, `F ∈ SL(2, 𝔽₃)`. Here it is identified
with the complex Clifford group.

Setting: `ℂ³`, the cyclic Weyl operators `W(p,q) = XᵖZ^q` with `ω = e^{2πi/3}`. The complex Clifford
group `IsQutritClifford` consists of the unitaries `U` with `U W U* ∈ ℂ · {W(p',q')}` for every
Weyl operator `W`. Unitary only; antiunitary (extended Clifford) elements are not covered.

Results: a ring map `zeta12ToComplex : Zeta12 → ℂ` (injective, since √3 is irrational) transfers the
vendored exact checks; every enumerated element is a Clifford unitary up to scale (soundness); every
Clifford unitary is a scalar multiple of an enumerated element (completeness); distinct enumerated
elements are distinct modulo phases, so the projective group has 216 elements; and the full complex
Clifford stabilizer of `(0, 5, −3 − 4i)` is, modulo phases, the three diagonal phase elements.

Proof sketch of completeness: `U X U* = c₁W(a,c)` and `U Z U* = c₂W(b,d)`; conjugating `ZX = ωXZ`
gives `ad − bc ≡ 1`, so `F = (a b; c d) ∈ SL(2, 𝔽₃)`. The vendored covariance of the metaplectic
matrix `M_F` makes `V = M_F* U` commute with `X` and `Z` up to cube roots of unity; a Weyl operator
removes those phases and Schur's lemma (a matrix commuting with `X` and `Z` is scalar) gives
`V ∝ W(r,t)`. Moving `W(r,t)` through `M_F` yields `U ∝ W(p,q) M_F`.

Catalogue: QI-56 (extension propositions hosted under QI-112).
-/

namespace Coelestis.QuantumInformation

open scoped ComplexConjugate
open WeylMagicFrontier WeylMagicFrontier.Pillar1

/-- The ring map `ℤ[i, ω] → ℂ` sending the vendored integral basis `(1, i, ω, iω)` to complex
numbers, with `ω = qutritCubeRoot = e^{2πi/3}`. -/
noncomputable def zeta12ToComplex (x : Zeta12) : ℂ :=
  (x.a : ℂ) + (x.b : ℂ) * Complex.I + (x.c : ℂ) * qutritCubeRoot +
    (x.d : ℂ) * Complex.I * qutritCubeRoot

/-- The complex vector of an encoded qutrit vector. -/
noncomputable def vec3ToComplex (v : Vec3) : Fin 3 → ℂ :=
  ![zeta12ToComplex v.v0, zeta12ToComplex v.v1, zeta12ToComplex v.v2]

/-- The Weyl–Heisenberg displacement `W(p,q) = XᵖZ^q` on `ℂ³`: `(W(p,q))_{y,x} = ω^{q x}` when
`y = x + p (mod 3)` and `0` otherwise, matching the vendored `Vec3.actWH`. -/
noncomputable def qutritWeyl (p q : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun y x => if y = x + p then qutritCubeRoot ^ (q.val * x.val) else 0

/-- The complex image of the vendored scaled metaplectic matrix of `F` (`metaEntry`); it is
`√(metaScale F)` times a unitary. -/
noncomputable def qutritMetaplectic (F : SL2F3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun y x => zeta12ToComplex (metaEntry F y.val x.val)

/-- The complex matrix `W(p,q)·M_F` of an encoded element `(p, q, F)` of the enumeration
`allPCliff3`, the matrix of the vendored action `actPCliff3`. -/
noncomputable def pcliff3Matrix (g : PCliff3) : Matrix (Fin 3) (Fin 3) ℂ :=
  qutritWeyl ⟨g.p % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨g.q % 3, Nat.mod_lt _ (by norm_num)⟩ *
    qutritMetaplectic g.F

/-- The complex qutrit Clifford group: unitaries `U ∈ U(3)` that map every Weyl operator, under
conjugation, to a complex multiple of a Weyl operator. Unitary only: antiunitary (extended
Clifford) elements are not included. -/
def IsQutritClifford (U : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
    ∀ p q : Fin 3, ∃ (p' q' : Fin 3) (c : ℂ), U * qutritWeyl p q * star U = c • qutritWeyl p' q'

/-- **Completeness (QI-56).** Every complex qutrit Clifford unitary is, up to a complex scalar,
the matrix of an element of the vendored enumeration `allPCliff3`. -/
theorem qutrit_clifford_complete (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : IsQutritClifford U) :
    ∃ g ∈ allPCliff3, ∃ κ : ℂ, U = κ • pcliff3Matrix g := by
  sorry

/-- **Soundness (QI-56).** Every element of `allPCliff3`, rescaled by `1/√(metaScale F)`, is a
complex qutrit Clifford unitary. -/
theorem pcliff3Matrix_clifford (g : PCliff3) (hg : g ∈ allPCliff3) :
    IsQutritClifford
      ((((Real.sqrt (metaScale g.F : ℝ))⁻¹ : ℝ) : ℂ) • pcliff3Matrix g) := by
  sorry

/-- **Bridge (QI-56).** The ring map `ℤ[i, ω] → ℂ` is injective, so the vendored exact
equalities over `Zeta12` are equivalent to the complex ones. -/
theorem zeta12ToComplex_injective : Function.Injective zeta12ToComplex := by
  sorry

/-- **Bridge (QI-56).** On every element of `allPCliff3`, the vendored encoded action
`actPCliff3` is the complex matrix `pcliff3Matrix`. -/
theorem pcliff3Matrix_mulVec_encoded (g : PCliff3) (hg : g ∈ allPCliff3) (v : Vec3) :
    vec3ToComplex (actPCliff3 g v) = (pcliff3Matrix g).mulVec (vec3ToComplex v) := by
  sorry

/-- **Full complex stabilizer of the (3,4,5) witness (QI-56).** A complex qutrit Clifford unitary
has `(0, 5, −3 − 4i)` as an eigenvector exactly when it is a scalar multiple of the matrix of one
of the three diagonal phase elements `diagPhaseGroup`. -/
theorem qutrit_clifford_stabilizer_v345 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : IsQutritClifford U) :
    (∃ ev : ℂ, U.mulVec qutritComplexWitness = ev • qutritComplexWitness) ↔
      ∃ g ∈ diagPhaseGroup, ∃ κ : ℂ, U = κ • pcliff3Matrix g := by
  sorry

/-- **Distinct modulo phases (QI-56).** Two elements of `allPCliff3` whose matrices agree up to a
scalar are equal; with `allPCliff3_card` and `allPCliff3_nodup` the projective complex qutrit
Clifford group has exactly 216 elements. -/
theorem pcliff3Matrix_proj_injective {g g' : PCliff3} (hg : g ∈ allPCliff3)
    (hg' : g' ∈ allPCliff3) {κ : ℂ} (h : pcliff3Matrix g = κ • pcliff3Matrix g') : g = g' := by
  sorry

end Coelestis.QuantumInformation
