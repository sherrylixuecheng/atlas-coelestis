import CoelestisStatements.SolidState.OrthorhombicCentering

/-!
# Similarity distinguishes primitive, body-centred and face-centred cubic grids (SS-11)

The grids use doubled conventional cubic coordinates. Their coordinates are integers,
and the residues modulo two prescribe the centring. A similarity sends the set of
shortest nonzero lattice vectors bijectively onto the shortest shell of the image
lattice. The shell sizes distinguish the three cubic centring types.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

/-- The squared Euclidean length of a Cartesian coordinate triple. -/
def cubicSquaredRadius (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

/-- The three residues of a doubled conventional coordinate triple. -/
def cubicCoordinateResidues (p : ℤ × ℤ × ℤ) : OrthoParity :=
  let residue (n : ℤ) : Fin 2 := if n % 2 = 0 then 0 else 1
  (residue p.1, residue p.2.1, residue p.2.2)

/-- The grid in doubled conventional coordinates, with the prescribed centring cosets. -/
def cubicDoubledGrid (S : Set OrthoParity) : Set (ℝ × ℝ × ℝ) :=
  (fun p : ℤ × ℤ × ℤ => ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ))) ''
    {p | cubicCoordinateResidues p ∈ S}

/-- Vectors of least positive length in a Cartesian grid. -/
def cubicShortestShell (L : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  {x | x ∈ L ∧ x ≠ 0 ∧ ∀ y ∈ L, y ≠ 0 → cubicSquaredRadius x ≤ cubicSquaredRadius y}

/-- A similarity mapping a lattice onto a lattice maps the full shortest shell onto the
full shortest shell, with a positive squared scale factor. -/
theorem cubic_shortest_shell_similarity (L K : Set (ℝ × ℝ × ℝ))
    (e : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)) (s : ℝ) (hPos : 0 < s)
    (hScale : ∀ x, cubicSquaredRadius (e x) = s * cubicSquaredRadius x)
    (hGrid : e '' L = K) : e '' cubicShortestShell L = cubicShortestShell K := by
  sorry

/-- The shortest shells of the three cubic centring types contain 6, 8 and 12 vectors. -/
theorem cubic_centering_shortest_shell_counts :
    (cubicShortestShell (cubicDoubledGrid orthoP)).ncard = 6 ∧
    (cubicShortestShell (cubicDoubledGrid orthoI)).ncard = 8 ∧
    (cubicShortestShell (cubicDoubledGrid orthoF)).ncard = 12 := by
  sorry

/-- Distinct cubic centring types cannot be carried onto each other by a similarity. -/
theorem cubic_centering_distinct_up_to_similarity (S T : Set OrthoParity)
    (hS : S = orthoP ∨ S = orthoI ∨ S = orthoF)
    (hT : T = orthoP ∨ T = orthoI ∨ T = orthoF) (hDistinct : S ≠ T)
    (e : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)) (s : ℝ) (hPos : 0 < s)
    (hScale : ∀ x, cubicSquaredRadius (e x) = s * cubicSquaredRadius x) :
    e '' cubicDoubledGrid S ≠ cubicDoubledGrid T := by
  sorry

end Coelestis.SolidState
