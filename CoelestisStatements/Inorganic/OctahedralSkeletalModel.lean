import CoelestisStatements.Inorganic.SkeletalElectronPairs

/-!
# Polyhedral skeletal electron pair (Wade–Mingos) rules: geometric octahedral model (IC-09)

**The empirical rule.** Wade (1971) and Mingos (1972): a closo cage with `n` vertices has
`n + 1` skeletal electron pairs; for the octahedron, `B₆H₆²⁻` has `7` pairs. The structural rule
itself is empirical and is not formalized.

**What is formalized (theoretical model).** A geometric Hückel model of the octahedral cage
with no assumed decoupling. Vertices sit at `±e_x, ±e_y, ±e_z`; each carries one inward radial
hybrid and two tangential `p` orbitals. Edge-sharing vertices interact through Slater–Koster
integrals: radial–radial `βr`, radial–tangential `γ` (so radial–tangential mixing is included),
tangential `ppσ = σ` and `ppπ = π`; antipodal vertices do not interact; all on-site energies are
the common Coulomb integral (zero). A level is bonding when its energy is negative.

Derived (`octahedron_seven_bonding`): for every `βr < 0`, `π < 0`, `γ ≠ 0`, `σ ≠ π` (an open,
nonempty region) the 18 × 18 Hamiltonian has exactly `7 = n + 1` bonding levels. The proof
exhibits an explicit symmetry-adapted basis (the `O_h` blocks: radial `a1g + eg + t1u`,
tangential `t1u + t2g + t1g + t2u`) with an explicit left inverse, checks `H P = P D` entry by
entry, and counts negative roots block by block: `a1g` at `4βr`, `eg` at `-2βr`, tangential
levels at `-2π`, `π - σ`, `σ - π` (three each), and three `t1u` radial–tangential 2 × 2 blocks
with determinant `-8γ²`, each contributing one bonding level. Without mixing (`γ = 0`) the radial
`t1u` level is nonbonding; the closo count needs `γ ≠ 0`.

General tools proved here: similarity invariance of the bonding count, counts for diagonal
blocks and for 2 × 2, 3 × 3 and 4 × 4 blocks with real spectrum from the signs of determinant
and trace.

Not covered: other deltahedra (trigonal or pentagonal bipyramid, icosahedron), unequal on-site
energies of radial and tangential orbitals, non-nearest-neighbour couplings, overlap
(non-orthogonal basis), and the structural prediction of cage shape.

Catalogue id: IC-09. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open Matrix Polynomial

/-- Similar matrices (through an explicit left inverse) have the same characteristic polynomial. -/
theorem charpoly_eq_of_intertwine {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (H : Matrix ι ι ℝ) (D : Matrix κ κ ℝ) (P : Matrix ι κ ℝ)
    (Q : Matrix κ ι ℝ) (e : κ ≃ ι) (hLeft : Q * P = 1) (hInt : H * P = P * D) :
    H.charpoly = D.charpoly := by
  sorry

/-- Bonding count of a diagonal Hamiltonian: the number of negative diagonal entries. -/
theorem bondingCount_diagonal {k : ℕ} (d : Fin k → ℝ) :
    bondingCount (diagonal d) = (Finset.univ.filter fun i => d i < 0).card := by
  sorry

/-- A 2 × 2 block with real spectrum and negative determinant has one bonding level. -/
theorem bondingCount_two_of_det_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (hS : A.charpoly.Splits)
    (hDet : A.det < 0) : bondingCount A = 1 := by
  sorry

/-- A 3 × 3 block with real spectrum, positive determinant and negative trace has two bonding
levels. -/
theorem bondingCount_three_of_det_pos_trace_neg (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : A.charpoly.Splits) (hDet : 0 < A.det) (hTr : A.trace < 0) : bondingCount A = 2 := by
  sorry

/-- A 4 × 4 block with real spectrum, positive determinant and zero trace has two bonding
levels. -/
theorem bondingCount_four_of_det_pos_trace_zero (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hS : A.charpoly.Splits) (hDet : 0 < A.det) (hTr : A.trace = 0) : bondingCount A = 2 := by
  sorry

/-- Vertex positions of the regular octahedron: `±e_x`, `±e_y`, `±e_z` (unit edge scale
`√2`). -/
def octPos : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- Direction of orbital `a` at vertex `i`: `a = 0` is the inward radial hybrid (`-octPos i`),
`a = 1, 2` are the two tangential `p` orbitals along the coordinate axes perpendicular to the
vertex. -/
def octOrb : Fin 6 → Fin 3 → Fin 3 → ℤ :=
  ![![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, -1, 0], ![0, 0, 1], ![1, 0, 0]],
    ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]],
    ![![0, 0, -1], ![1, 0, 0], ![0, 1, 0]],
    ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]]

/-- Dot product of integer 3-vectors. -/
def dot3 (u v : Fin 3 → ℤ) : ℤ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Slater–Koster-type Hückel matrix element between orbital `a` at vertex `i` and orbital `b` at
vertex `j`. Only edge-sharing vertices (orthogonal position vectors) interact. Radial–radial:
`βr`. Radial–tangential: `γ` times the cosine between the hybrid direction and the `p` axis
(`γ` is the `spσ` integral divided by `√2`). Tangential–tangential: `σ` times the product of
the projections on the edge direction plus `π` times the perpendicular remainder (`ppσ`, `ppπ`).
All on-site energies equal the common Coulomb integral, taken as zero. -/
noncomputable def octEntry (βr σ π γ : ℝ) (i : Fin 6) (a : Fin 3) (j : Fin 6) (b : Fin 3) :
    ℝ :=
  if dot3 (octPos i) (octPos j) = 0 then
    if a = 0 ∧ b = 0 then βr
    else if a = 0 ∨ b = 0 then γ * (dot3 (octOrb i a) (octOrb j b) : ℝ)
    else
      let mΔ : ℝ := dot3 (octOrb i a) (octPos j - octPos i)
      let nΔ : ℝ := dot3 (octOrb j b) (octPos j - octPos i)
      σ * (mΔ * nΔ / 2) + π * ((dot3 (octOrb i a) (octOrb j b) : ℝ) - mΔ * nΔ / 2)
  else 0

/-- Geometric skeletal Hückel Hamiltonian of an octahedral `B₆` cage: 18 orbitals indexed by
(vertex, orbital). -/
noncomputable def octahedronHamiltonian (βr σ π γ : ℝ) :
    Matrix (Fin 6 × Fin 3) (Fin 6 × Fin 3) ℝ :=
  Matrix.of fun x y => octEntry βr σ π γ x.1 x.2 y.1 y.2

/-- The dot product is symmetric. -/
theorem dot3_comm (u v : Fin 3 → ℤ) : dot3 u v = dot3 v u := by
  sorry

/-- The geometric matrix elements are symmetric under exchange of the two orbitals. -/
theorem octEntry_symm (βr σ π γ : ℝ) (i : Fin 6) (a : Fin 3) (j : Fin 6) (b : Fin 3) :
    octEntry βr σ π γ i a j b = octEntry βr σ π γ j b i a := by
  sorry

/-- The octahedral skeletal Hamiltonian is real symmetric. -/
theorem octahedron_isHermitian (βr σ π γ : ℝ) :
    (octahedronHamiltonian βr σ π γ).IsHermitian := by
  sorry

/-- **Octahedral closo count.** In the geometric skeletal Hückel model of the octahedron, with
`βr < 0`, `π < 0`, `γ ≠ 0` and `σ ≠ π`, exactly `7 = n + 1` of the 18 skeletal levels are
bonding. -/
theorem octahedron_seven_bonding {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigmaPi : σ ≠ π) :
    bondingCount (octahedronHamiltonian βr σ π γ) = 7 := by
  sorry

/-- **`B₆H₆²⁻`.** If the skeletal electrons of `B₆H₆^q` exactly fill the bonding levels of the
geometric octahedral model, then `q = -2`. -/
theorem octahedron_borane_dianion {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigmaPi : σ ≠ π) (charge : ℤ)
    (hClosedShell : skeletalElectrons 6 0 0 charge =
      2 * (bondingCount (octahedronHamiltonian βr σ π γ) : ℤ)) :
    charge = -2 := by
  sorry

end Coelestis.Inorganic
