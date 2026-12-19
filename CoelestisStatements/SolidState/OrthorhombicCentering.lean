import Mathlib

/-!
# SS-11 · Orthorhombic conventional-cell centering

In coordinates normalized by the three axial periods, subtracting each sign
reflection forces twice every coordinate to be integral. In doubled coordinates,
reduce the additive subgroup modulo two. Primitive axis periods exclude all
three weight-one residues. Two distinct face centers force the third, while a
body center excludes any face center. Cycling the axes identifies A, B and C.
This classifies the centering patterns P, C, I, F, without asserting that every
three-dimensional Bravais lattice has orthorhombic holohedry.
-/

set_option autoImplicit false
namespace Coelestis.SolidState

abbrev OrthoParity := Fin 2 × Fin 2 × Fin 2

def orthoP : Set OrthoParity := {0}
def orthoC : Set OrthoParity := {0, (1, 1, 0)}
def orthoI : Set OrthoParity := {0, (1, 1, 1)}
def orthoF : Set OrthoParity := {0, (1, 1, 0), (1, 0, 1), (0, 1, 1)}

def orthoCycle (x : OrthoParity) : OrthoParity := (x.2.1, x.2.2, x.1)

/-- The conventional cell is normalized so that every pure axial translation
has integral coordinate. -/
theorem orthorhombic_half_grid (L : AddSubgroup (ℝ × ℝ × ℝ))
    (hx : ∀ a : ℝ, (a, 0, 0) ∈ L → ∃ i : ℤ, a = i)
    (hy : ∀ b : ℝ, (0, b, 0) ∈ L → ∃ j : ℤ, b = j)
    (hz : ∀ c : ℝ, (0, 0, c) ∈ L → ∃ k : ℤ, c = k)
    (a b c : ℝ) (h : (a,b,c) ∈ L) (hrx : (-a,b,c) ∈ L)
    (hry : (a,-b,c) ∈ L) (hrz : (a,b,-c) ∈ L) :
    (∃ i : ℤ, 2 * a = i) ∧ (∃ j : ℤ, 2 * b = j) ∧ (∃ k : ℤ, 2 * c = k) := by
  sorry

/-- Classify the quotient by conventional translations. A single occupied face
pair is listed in each axial orientation, to be identified by axis cycling. -/
theorem orthorhombic_centering_cases (S : Set OrthoParity) (h0 : 0 ∈ S)
    (hadd : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S)
    (hx : (1,0,0) ∉ S) (hy : (0,1,0) ∉ S) (hz : (0,0,1) ∉ S) :
    S = orthoP ∨ S = orthoC ∨ S = {0, (1,0,1)} ∨ S = {0, (0,1,1)} ∨
      S = orthoI ∨ S = orthoF := by
  sorry

/-- Cycling the conventional axes reduces the three face-pair orientations to C. -/
theorem orthorhombic_centering (S : Set OrthoParity) (h0 : 0 ∈ S)
    (hadd : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S)
    (hx : (1,0,0) ∉ S) (hy : (0,1,0) ∉ S) (hz : (0,0,1) ∉ S) :
    S = orthoP ∨ S = orthoI ∨ S = orthoF ∨ S = orthoC ∨
      orthoCycle '' S = orthoC ∨ orthoCycle '' (orthoCycle '' S) = orthoC := by
  sorry

/-- Half-cell representatives in conventional coordinates. -/
noncomputable def orthoHalf (u : Fin 2) : ℝ := if u = 0 then 0 else 1 / 2

noncomputable def orthoSite (u : OrthoParity) : ℝ × ℝ × ℝ :=
  (orthoHalf u.1, orthoHalf u.2.1, orthoHalf u.2.2)

def orthoCenters (L : AddSubgroup (ℝ × ℝ × ℝ)) : Set OrthoParity :=
  {u | orthoSite u ∈ L}

/-- Closure modulo conventional translations follows from the real lattice
subgroup. Primitive axis periods rule out the three axial half-translations. -/
theorem orthorhombic_lattice_centering (L : AddSubgroup (ℝ × ℝ × ℝ))
    (hperiod : ∀ i j k : ℤ, ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ L)
    (hx : (1/2,0,0) ∉ L) (hy : (0,1/2,0) ∉ L) (hz : (0,0,1/2) ∉ L) :
    orthoCenters L = orthoP ∨ orthoCenters L = orthoI ∨ orthoCenters L = orthoF ∨
      orthoCenters L = orthoC ∨ orthoCycle '' orthoCenters L = orthoC ∨
      orthoCycle '' (orthoCycle '' orthoCenters L) = orthoC := by
  sorry

end Coelestis.SolidState
