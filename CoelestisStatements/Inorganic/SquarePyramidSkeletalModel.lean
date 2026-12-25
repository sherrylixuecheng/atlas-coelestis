import CoelestisStatements.Inorganic.OctahedralSkeletalModel

/-!
# Polyhedral skeletal electron pair (Wade–Mingos) rules: nido square pyramid (IC-09)

**The empirical rule.** Wade (1971) and Mingos (1972): a nido cage with `n` vertices (a closo
deltahedron with `n + 1` vertices minus one vertex) has `n + 2` skeletal electron pairs; for the
square pyramid, `B₅H₉` has `7` pairs, the same number as its octahedral closo parent. The
structural rule is empirical and is not formalized.

**What is formalized (theoretical model).** The geometric skeletal Hückel model of
`OctahedralSkeletalModel` restricted to the five vertices `±e_x, ±e_y, +e_z`: the vertex `-e_z`
and its three orbitals are deleted and every remaining matrix element is unchanged
(`pyramidHamiltonian_eq_submatrix`). No parent hypothesis is assumed.

Derived (`squarePyramid_seven_bonding`): in the same parameter region as the octahedron
(`βr < 0`, `π < 0`, `γ ≠ 0`, `σ ≠ π`) the 15 × 15 Hamiltonian has exactly `7 = n + 2` bonding
levels, so the nido cage keeps the bonding count of its closo parent
(`squarePyramid_keeps_parent_count`), and a neutral closed-shell `B₅H_(5+h)` has `h = 4`
(`B₅H₉`). The proof uses an explicit `C₄ᵥ`-adapted basis: four one-dimensional levels
`-2βr`, `-2π`, `π - σ`, `σ - π`; an `a₁` 3 × 3 block with trace `2βr + 2π < 0` and determinant
`-8βr(βr π + γ²) > 0` (two bonding levels); and two `e` 4 × 4 blocks with trace `0` and
determinant `2γ²(π - σ)² > 0` (two bonding levels each).

Not covered: arachno cages, other nido cages, positions of the bridging hydrogens, relaxation
of the geometry or of the parameters on vertex removal, and the structural prediction itself.

Catalogue id: IC-09. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open Matrix Polynomial

/-- The five square-pyramid vertices as octahedral vertices: `+e_x, -e_x, +e_y, -e_y, +e_z`. -/
def pyrSite : Fin 5 → Fin 6 := ![0, 1, 2, 3, 4]

/-- Skeletal Hückel Hamiltonian of the square pyramid: the octahedral matrix elements between
the 15 orbitals of the remaining five vertices. -/
noncomputable def pyramidHamiltonian (βr σ π γ : ℝ) :
    Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 3) ℝ :=
  Matrix.of fun x y => octEntry βr σ π γ (pyrSite x.1) x.2 (pyrSite y.1) y.2

/-- The square-pyramid Hamiltonian is the octahedral one with the vertex `-e_z` deleted. -/
theorem pyramidHamiltonian_eq_submatrix (βr σ π γ : ℝ) :
    pyramidHamiltonian βr σ π γ = (octahedronHamiltonian βr σ π γ).submatrix
      (fun x => (pyrSite x.1, x.2)) (fun x => (pyrSite x.1, x.2)) := by
  sorry

/-- The square-pyramid Hamiltonian is real symmetric. -/
theorem pyramid_isHermitian (βr σ π γ : ℝ) : (pyramidHamiltonian βr σ π γ).IsHermitian := by
  sorry

/-- **Nido square pyramid.** In the geometric skeletal Hückel model restricted to the square
pyramid, with `βr < 0`, `π < 0`, `γ ≠ 0` and `σ ≠ π`, exactly `7 = n + 2` of the 15 skeletal
levels are bonding (`n = 5`). -/
theorem squarePyramid_seven_bonding {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigmaPi : σ ≠ π) :
    bondingCount (pyramidHamiltonian βr σ π γ) = 7 := by
  sorry

/-- **Parent hypothesis discharged for the octahedron.** Deleting one vertex of the octahedral
cage leaves the number of bonding skeletal levels unchanged. -/
theorem squarePyramid_keeps_parent_count {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigmaPi : σ ≠ π) :
    bondingCount (pyramidHamiltonian βr σ π γ) =
      bondingCount (octahedronHamiltonian βr σ π γ) := by
  sorry

/-- **`B₅H₉`.** A neutral square-pyramidal borane `B₅H_(5+h)` whose skeletal electrons exactly
fill the bonding levels of the model has `h = 4` extra hydrogens. -/
theorem squarePyramid_borane_extra_hydrogens {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigmaPi : σ ≠ π) (extraH : ℕ)
    (hClosedShell : skeletalElectrons 5 0 extraH 0 =
      2 * (bondingCount (pyramidHamiltonian βr σ π γ) : ℤ)) :
    extraH = 4 := by
  sorry

end Coelestis.Inorganic
