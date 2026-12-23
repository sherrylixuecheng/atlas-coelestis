import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# SY-23 · Crystal-field splitting by branching SO(3) → O (statements)

Bethe's crystal-field splitting is a branching rule: the `(2l + 1)`-dimensional representation
of the rotation group restricted to the octahedral rotation group `O` (order 24) decomposes into
irreducible representations of `O`. For `d` orbitals (`l = 2`) the result is `E ⊕ T₂` (the
`e_g` and `t_{2g}` sets of an octahedral complex). For `f` orbitals (`l = 3`) it is
`A₂ ⊕ T₁ ⊕ T₂`.

Setting. `O` is realized as the 24 signed 3×3 permutation matrices of determinant one
(`octahedralRotations`), the rotations of a cube with faces normal to the coordinate axes.
Its five irreducible characters are given by integer formulas, without class labels
(`octahedralCharacter`): `A₁ = 1`, `A₂ = det |R|` (the sign of the underlying permutation
of axes), `E = tr |R| − 1` (axis permutation character minus the identity), `T₁ = tr R`
(the vector representation) and `T₂ = A₂ · T₁`. Here `|R|` is the entrywise absolute
value. All characters of `O` are real, so the class-function inner product needs no conjugation.

What is derived and what is assumed.
* Derived (finite checks): `|O| = 24`; the five characters are orthonormal
  (`octahedralCharacter_orthonormal`), so each is irreducible once it is known to be the
  character of a representation. Together with `1² + 1² + 2² + 3² + 3² = 24`, they then
  exhaust the irreducibles.
* Derived for `l = 2`: the real `d`-orbital space is modelled as trace-free symmetric 3×3
  matrices `S` (quadratic harmonics) with `R` acting by `S ↦ R S Rᵀ`. In the explicit
  basis `quadrupoleBasis`, the trace of this action on the diagonal sector (`d_{x²−y²}`, `d_{z²}`) is
  `χ_E`, on the off-diagonal sector (`d_{xy}`, `d_{xz}`, `d_{yz}`) is `χ_{T₂}`, and in total
  it is the `l = 2` rotation character (`quadrupole_sector_characters`). The sector
  invariance itself is SY-20.
* Assumed: for general `l` the character of the rotation group on the `l` representation
  is applied as Bethe's formula, `χ_l(θ) = Σ_{|m| ≤ l} e^{imθ} = sin((l + ½)θ) / sin(θ/2)`.
  It is evaluated through the trace by `tr R = 1 + 2 cos θ`, so `u = tr R − 1 = 2 cos θ` and
  `2 cos(mθ)` is the Chebyshev–Lucas value `cosMultiple u m`. The identity with Bethe's
  sine ratio is the statement `rotationCharacter_mul_sin_half`. The rotation angle–trace
  relation and the SO(3) character formula are not derived from a construction of the
  `l` representation; for `l = 3` the decomposition rests on them.

Version: finite group `O` (proper rotations only), complex characters with integer values,
multiplicities `⟨χ_l, χ_Γ⟩ = (1/24) Σ_{R ∈ O} χ_l(R) χ_Γ(R)`.

Not covered: the full group `O_h = O × {E, i}` and the `g`/`u` labels (parity of `l`), double
groups and half-integer `j`, other point groups (`T_d`, `D_{4h}`, …), the energy ordering
and magnitude of the splitting (`Δ_o`, IC-03), and irreducibility of `O`-representations
built by other means.

Catalogue: candidate for SY-12 (crystal-field splitting) and the splitting assumption used by
IC-03; not yet registered.
-/

set_option autoImplicit false

namespace Coelestis.Symmetry

open Matrix Finset

/-- The signed permutation matrix sending the basis vector `e_j` to `s_j e_{σ j}`. -/
def signedPermMatrix (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if σ j = i then (s j : ℤ) else 0

/-- The octahedral rotation group `O`: signed permutation matrices of determinant one. -/
def octahedralRotations : Finset (Matrix (Fin 3) (Fin 3) ℤ) :=
  ((Finset.univ : Finset (Equiv.Perm (Fin 3) × (Fin 3 → ℤˣ))).filter
    (fun p => (signedPermMatrix p.1 p.2).det = 1)).image
    (fun p => signedPermMatrix p.1 p.2)

/-- Irreducible representations of `O` in Mulliken notation. -/
inductive OctahedralIrrep
  | A1
  | A2
  | E
  | T1
  | T2
  deriving DecidableEq

/-- The irreducible characters of `O`, as integer class functions of the rotation matrix. -/
def octahedralCharacter : OctahedralIrrep → Matrix (Fin 3) (Fin 3) ℤ → ℤ
  | .A1, _ => 1
  | .A2, R => (R.map fun a => |a|).det
  | .E, R => (R.map fun a => |a|).trace - 1
  | .T1, R => R.trace
  | .T2, R => (R.map fun a => |a|).det * R.trace

/-- Class-function inner product `(1/|O|) Σ_{R ∈ O} χ(R) ψ(R)` for real (integer) characters. -/
def octahedralInner (χ ψ : Matrix (Fin 3) (Fin 3) ℤ → ℤ) : ℚ :=
  ((∑ R ∈ octahedralRotations, χ R * ψ R : ℤ) : ℚ) / octahedralRotations.card

/-- `cosMultiple u m` is `2 cos(mθ)` written as a polynomial in `u = 2 cos θ`
(`C₀ = 2`, `C₁ = u`, `C_{m+2} = u C_{m+1} − C_m`). -/
def cosMultiple {α : Type*} [CommRing α] (u : α) : ℕ → α
  | 0 => 2
  | 1 => u
  | m + 2 => u * cosMultiple u (m + 1) - cosMultiple u m

/-- The SO(3) character `χ_l = 1 + Σ_{m=1}^{l} 2 cos(mθ)`, as a polynomial in `u = 2 cos θ`. -/
def rotationCharacter {α : Type*} [CommRing α] (l : ℕ) (u : α) : α :=
  1 + ∑ m ∈ Finset.range l, cosMultiple u (m + 1)

/-- The `l` rotation character of a rotation matrix, through `2 cos θ = tr R − 1`. -/
def sphericalCharacter (l : ℕ) (R : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  rotationCharacter l (R.trace - 1)

/-- Basis of the trace-free symmetric matrices (real `d` orbitals):
`x² − y²`, `2z² − x² − y²` (up to sign), `xy`, `xz`, `yz`. -/
def quadrupoleBasis : Fin 5 → Matrix (Fin 3) (Fin 3) ℚ :=
  ![!![1, 0, 0; 0, -1, 0; 0, 0, 0],
    !![1, 0, 0; 0, 1, 0; 0, 0, -2],
    !![0, 1, 0; 1, 0, 0; 0, 0, 0],
    !![0, 0, 1; 0, 0, 0; 1, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, 1, 0]]

/-- Coordinates of a trace-free symmetric matrix in `quadrupoleBasis` (the dual basis). -/
def quadrupoleCoord (S : Matrix (Fin 3) (Fin 3) ℚ) : Fin 5 → ℚ :=
  ![(S 0 0 - S 1 1) / 2, -S 2 2 / 2, S 0 1, S 0 2, S 1 2]

/-- Trace of `S ↦ R S Rᵀ` restricted to the span of the basis vectors indexed by `J`. -/
def quadrupoleSectorCharacter (J : Finset (Fin 5)) (R : Matrix (Fin 3) (Fin 3) ℤ) : ℚ :=
  ∑ j ∈ J, quadrupoleCoord (R.map (Int.cast : ℤ → ℚ) * quadrupoleBasis j *
    (R.map (Int.cast : ℤ → ℚ))ᵀ) j

/-- The octahedral rotation group has 24 elements. -/
theorem octahedralRotations_card : octahedralRotations.card = 24 := by
  sorry

/-- **Character table of `O`.** The five characters are orthonormal. -/
theorem octahedralCharacter_orthonormal (Γ Γ' : OctahedralIrrep) :
    octahedralInner (octahedralCharacter Γ) (octahedralCharacter Γ') =
      if Γ = Γ' then 1 else 0 := by
  sorry

/-- **Bethe's character formula.** At `u = 2 cos θ`, `χ_l · sin(θ/2) = sin((l + ½) θ)`. -/
theorem rotationCharacter_mul_sin_half (l : ℕ) (θ : ℝ) :
    rotationCharacter l (2 * Real.cos θ) * Real.sin (θ / 2) =
      Real.sin (((l : ℝ) + 1 / 2) * θ) := by
  sorry

/-- **The `d`-orbital representation on `O`.** On quadratic harmonics the diagonal sector
carries `χ_E`, the off-diagonal sector carries `χ_{T₂}`, and the total trace is the
`l = 2` rotation character. -/
theorem quadrupole_sector_characters (R : Matrix (Fin 3) (Fin 3) ℤ)
    (hR : R ∈ octahedralRotations) :
    quadrupoleSectorCharacter {0, 1} R = octahedralCharacter .E R ∧
      quadrupoleSectorCharacter {2, 3, 4} R = octahedralCharacter .T2 R ∧
      quadrupoleSectorCharacter Finset.univ R = sphericalCharacter 2 R := by
  sorry

/-- **Crystal-field splitting of `d` orbitals: `D⁽²⁾ ↓ O = E ⊕ T₂`.** -/
theorem d_orbital_branching :
    (∀ R ∈ octahedralRotations,
      sphericalCharacter 2 R = octahedralCharacter .E R + octahedralCharacter .T2 R) ∧
    ∀ Γ : OctahedralIrrep,
      octahedralInner (sphericalCharacter 2) (octahedralCharacter Γ) =
        if Γ = .E ∨ Γ = .T2 then 1 else 0 := by
  sorry

/-- **Crystal-field splitting of `f` orbitals: `D⁽³⁾ ↓ O = A₂ ⊕ T₁ ⊕ T₂`** (through Bethe's
character formula). -/
theorem f_orbital_branching :
    (∀ R ∈ octahedralRotations,
      sphericalCharacter 3 R = octahedralCharacter .A2 R + octahedralCharacter .T1 R +
        octahedralCharacter .T2 R) ∧
    ∀ Γ : OctahedralIrrep,
      octahedralInner (sphericalCharacter 3) (octahedralCharacter Γ) =
        if Γ = .A2 ∨ Γ = .T1 ∨ Γ = .T2 then 1 else 0 := by
  sorry

end Coelestis.Symmetry
