import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Polyhedral skeletal electron pair (Wade–Mingos) rules (skeletal molecular-orbital model) (IC-09)

**The empirical rule.** Wade (1971) and Mingos (1972): a borane or carborane cage with `n`
skeletal vertices adopts a closo deltahedral structure with `n + 1` skeletal electron pairs, a
nido structure (a closo deltahedron with one vertex missing) with `n + 2` pairs, and an arachno
structure (two vertices missing) with `n + 3` pairs. As a structural rule it is empirical and is
not formalized here.

**What is formalized (theoretical model).** The accepted molecular-orbital justification of the
closo count, in a Hückel-type form of the graph-theoretic (King–Rouvray) and tensor surface
harmonic (Stone) pictures. Each BH or CH vertex of a closo deltahedron with `n` vertices supplies
one inward-pointing radial orbital and two tangential orbitals, `3n` skeletal orbitals in all.
Energies are measured from the common Coulomb integral, so an orbital is *bonding* when its
energy is negative; `bondingCount H` counts the negative roots of the characteristic polynomial
of `H` with multiplicity (for a real symmetric `H` these are its negative eigenvalues).

Model hypotheses, each an explicit argument of the theorems below:
* radial block: the `n` radial orbitals interact pairwise with one resonance integral `β < 0`
  (complete graph `K_n`, all radial orbitals point at the cage centre); `n ≥ 2`;
* tangential block: a real symmetric `2n × 2n` matrix `T` with a pairing (chiral) symmetry,
  `S T S⁻¹ = -T` for some invertible `S` (Stone's pairing of the two tangential families of
  opposite parity), and no nonbonding tangential level (`det T ≠ 0`);
* no radial–tangential mixing: the skeletal Hamiltonian is block diagonal;
* closed shell: the skeletal electrons exactly fill the bonding levels, two per level;
* nido/arachno: Wade's parent hypothesis that a cage with `n` vertices derived from a closo
  parent with `n + k` vertices keeps the parent's skeletal bonding levels.

Derived: `K_n` has exactly one bonding radial level; a nonsingular chiral tangential block has
exactly half of its levels bonding; hence a closo cage has exactly `n + 1` bonding skeletal
levels, needs `2n + 2` skeletal electrons, and the all-boron cage is `BₙHₙ²⁻`; a cage obtained
by removing `k` vertices from a closo parent needs `n + k + 1` pairs (`n + 2` nido, `n + 3`
arachno). The concrete octahedral (`n = 6`) and icosahedral (`n = 12`) cases are checked in the
test file with a pairing tangential block.

Proof sketch: eigenvectors of the radial matrix satisfy `(λ + β)(λ - (n-1)β) = 0` and the trace
vanishes, which fixes the multiplicity of `(n-1)β` at one; the chiral symmetry gives
`charpoly (-T) = charpoly T`, so the eigenvalue multiset is symmetric under negation and has no
zero; block-diagonal characteristic polynomials multiply, so bonding counts add.

Not covered: why real clusters obey the model hypotheses (radial–tangential mixing, the size of
tangential overlaps, non-deltahedral or capped and fused cages, transition-metal fragments and
Mingos's PSEPT extensions); the geometric statement that a given electron count forces a given
cage shape; the derivation of the parent hypothesis for nido and arachno cages.

Catalogue id: IC-09. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open Matrix Polynomial

/-- Number of bonding levels of a skeletal Hamiltonian `H` (energies measured from the Coulomb
integral): the negative roots of its characteristic polynomial, counted with multiplicity. -/
noncomputable def bondingCount {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) : ℕ :=
  H.charpoly.roots.countP (· < 0)

/-- Radial Hückel block of `n` inward-pointing orbitals: resonance integral `β` between every
pair of distinct vertices (complete graph `K_n`), zero on the diagonal. -/
noncomputable def radialHamiltonian (n : ℕ) (β : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  β • (Matrix.of (fun _ _ => (1 : ℝ)) - 1)

/-- Tangential block with the pairing (chiral) structure: two families of `n` tangential
orbitals coupled only across families through `B`. -/
def chiralTangential {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 B Bᵀ 0

/-- Valence electrons available for skeletal bonding in a borane or carborane cage with
`boron` BH and `carbon` CH vertices, `extraH` further hydrogens and overall charge `charge`,
after one two-electron exo B–H or C–H bond per vertex. -/
def skeletalElectrons (boron carbon extraH : ℕ) (charge : ℤ) : ℤ :=
  3 * (boron : ℤ) + 4 * (carbon : ℤ) + ((boron : ℤ) + (carbon : ℤ) + (extraH : ℤ)) -
    charge - 2 * ((boron : ℤ) + (carbon : ℤ))

/-- For a real symmetric Hamiltonian the bonding count is the number of negative eigenvalues. -/
theorem bondingCount_eq_card_eigenvalues_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hHerm : H.IsHermitian) :
    bondingCount H = (Finset.univ.filter fun i => hHerm.eigenvalues i < 0).card := by
  sorry

/-- Bonding counts add over decoupled (block-diagonal) Hamiltonians. -/
theorem bondingCount_fromBlocks {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (R : Matrix ι ι ℝ) (T : Matrix κ κ ℝ) :
    bondingCount (Matrix.fromBlocks R 0 0 T) = bondingCount R + bondingCount T := by
  sorry

/-- Every eigenvalue of the complete-graph radial block is `(n - 1)β` or `-β`. -/
theorem radial_eigenvalue_mem {n : ℕ} {β : ℝ}
    (hHerm : (radialHamiltonian n β).IsHermitian) (i : Fin n) :
    hHerm.eigenvalues i = ((n : ℝ) - 1) * β ∨ hHerm.eigenvalues i = -β := by
  sorry

/-- The radial block is real symmetric. -/
theorem radialHamiltonian_isHermitian (n : ℕ) (β : ℝ) :
    (radialHamiltonian n β).IsHermitian := by
  sorry

/-- **Radial count.** With `β < 0` and at least two vertices, the complete-graph radial block has
exactly one bonding level. -/
theorem radial_one_bonding {n : ℕ} {β : ℝ} (hNeg : β < 0) (hTwo : 2 ≤ n) :
    bondingCount (radialHamiltonian n β) = 1 := by
  sorry

open Unitary in
/-- **Tangential count.** A real symmetric matrix anticommuting with an invertible matrix (up to
conjugation) and with no zero eigenvalue has exactly half of its levels bonding. -/
theorem chiral_half_bonding {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix ι ι ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0) : 2 * bondingCount T = Fintype.card ι := by
  sorry

/-- The pairing tangential block is real symmetric. -/
theorem chiralTangential_isHermitian {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (chiralTangential B).IsHermitian := by
  sorry

/-- The pairing tangential block anticommutes with the family grading `diag(1, -1)`. -/
theorem chiralTangential_chiral {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ S : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ˣ,
      S.val * chiralTangential B * S.val⁻¹ = -chiralTangential B := by
  sorry

/-- A nonsingular coupling gives a nonsingular pairing tangential block. -/
theorem chiralTangential_det_ne_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hDet : B.det ≠ 0) : (chiralTangential B).det ≠ 0 := by
  sorry

/-- A pairing tangential block with nonsingular coupling has exactly `n` bonding levels out of
`2n`. -/
theorem chiralTangential_bonding {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hDet : B.det ≠ 0) :
    bondingCount (chiralTangential B) = n := by
  sorry

/-- **Closo count.** In the skeletal MO model a closo deltahedron with `n` vertices has exactly
`n + 1` bonding skeletal levels. -/
theorem closo_skeletal_pairs {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin n ⊕ κ) (Fin n ⊕ κ) ℝ) (T : Matrix κ κ ℝ)
    (hNeg : β < 0) (hTwo : 2 ≤ n) (hCard : Fintype.card κ = 2 * n)
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hDecoupled : H = Matrix.fromBlocks (radialHamiltonian n β) 0 0 T) :
    bondingCount H = n + 1 := by
  sorry

/-- **Closo electron count.** If the skeletal electrons of a BH/CH cage with `n` vertices exactly
fill the bonding levels of the closo skeletal model, there are `2n + 2` skeletal electrons. -/
theorem closo_electron_count {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin n ⊕ κ) (Fin n ⊕ κ) ℝ) (T : Matrix κ κ ℝ)
    (boron carbon extraH : ℕ) (charge : ℤ)
    (hNeg : β < 0) (hTwo : 2 ≤ n) (hCard : Fintype.card κ = 2 * n)
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hDecoupled : H = Matrix.fromBlocks (radialHamiltonian n β) 0 0 T)
    (hClosedShell : skeletalElectrons boron carbon extraH charge = 2 * (bondingCount H : ℤ)) :
    skeletalElectrons boron carbon extraH charge = 2 * (n : ℤ) + 2 := by
  sorry

/-- **Closo boranes are dianions.** An all-BH closo cage `BₙHₙ^q` that fills exactly the bonding
skeletal levels has charge `q = -2`. -/
theorem closo_borane_dianion {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin n ⊕ κ) (Fin n ⊕ κ) ℝ) (T : Matrix κ κ ℝ) (charge : ℤ)
    (hNeg : β < 0) (hTwo : 2 ≤ n) (hCard : Fintype.card κ = 2 * n)
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hDecoupled : H = Matrix.fromBlocks (radialHamiltonian n β) 0 0 T)
    (hClosedShell : skeletalElectrons n 0 0 charge = 2 * (bondingCount H : ℤ)) :
    charge = -2 := by
  sorry

/-- **Parent-cage count (nido, arachno).** Under Wade's parent hypothesis, a cage with `n`
vertices whose skeletal levels are those of a closo parent with `n + k` vertices needs
`n + k + 1` skeletal electron pairs when it fills exactly the bonding levels. -/
theorem parent_cage_electron_count {n k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin (n + k) ⊕ κ) (Fin (n + k) ⊕ κ) ℝ) (T : Matrix κ κ ℝ)
    (boron carbon extraH : ℕ) (charge : ℤ)
    (hVertices : boron + carbon = n)
    (hNeg : β < 0) (hTwo : 2 ≤ n + k) (hCard : Fintype.card κ = 2 * (n + k))
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hParent : H = Matrix.fromBlocks (radialHamiltonian (n + k) β) 0 0 T)
    (hClosedShell : skeletalElectrons boron carbon extraH charge = 2 * (bondingCount H : ℤ)) :
    skeletalElectrons boron carbon extraH charge = 2 * ((boron + carbon : ℕ) + k + 1 : ℤ) := by
  sorry

/-- **Nido count.** A cage with `n` vertices on a closo parent with `n + 1` vertices needs
`n + 2` skeletal electron pairs. -/
theorem nido_electron_count {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin (n + 1) ⊕ κ) (Fin (n + 1) ⊕ κ) ℝ) (T : Matrix κ κ ℝ)
    (boron carbon extraH : ℕ) (charge : ℤ)
    (hVertices : boron + carbon = n)
    (hNeg : β < 0) (hTwo : 2 ≤ n + 1) (hCard : Fintype.card κ = 2 * (n + 1))
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hParent : H = Matrix.fromBlocks (radialHamiltonian (n + 1) β) 0 0 T)
    (hClosedShell : skeletalElectrons boron carbon extraH charge = 2 * (bondingCount H : ℤ)) :
    skeletalElectrons boron carbon extraH charge = 2 * ((n : ℤ) + 2) := by
  sorry

/-- **Arachno count.** A cage with `n` vertices on a closo parent with `n + 2` vertices needs
`n + 3` skeletal electron pairs. -/
theorem arachno_electron_count {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin (n + 2) ⊕ κ) (Fin (n + 2) ⊕ κ) ℝ) (T : Matrix κ κ ℝ)
    (boron carbon extraH : ℕ) (charge : ℤ)
    (hVertices : boron + carbon = n)
    (hNeg : β < 0) (hTwo : 2 ≤ n + 2) (hCard : Fintype.card κ = 2 * (n + 2))
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hParent : H = Matrix.fromBlocks (radialHamiltonian (n + 2) β) 0 0 T)
    (hClosedShell : skeletalElectrons boron carbon extraH charge = 2 * (bondingCount H : ℤ)) :
    skeletalElectrons boron carbon extraH charge = 2 * ((n : ℤ) + 3) := by
  sorry

end Coelestis.Inorganic
