import Coelestis.Microstructure.TrivalentMapMeanSides

/-!
# Tests for MK-21: trivalent combinatorial maps

The witness is the smallest honeycomb quotient on the torus: one hexagonal face, two trivalent
vertices `u`, `w` and three edges `a`, `b`, `c` each joining `u` to `w`. Darts `0, 1, 2` are the
ends of `a, b, c` at `u`, darts `3, 4, 5` their ends at `w`. With `φ = σ ∘ α` the face permutation
is the single 6-cycle `(0 4 2 3 1 5)`, so `V = 2`, `E = 3`, `F = 1` and `V - E + F = 0`.
-/

set_option autoImplicit false

namespace CoelestisTest.Microstructure.TrivalentMapMeanSides

open Equiv Coelestis.Microstructure Coelestis.Microstructure.CombinatorialMap

/-- Edge involution: dart `i` at `u` is paired with dart `i + 3` at `w`. -/
def hexEdge : Perm (Fin 6) := ⟨![3, 4, 5, 0, 1, 2], ![3, 4, 5, 0, 1, 2], by decide, by decide⟩

/-- Rotation system: `(0 1 2)` around `u` and `(3 4 5)` around `w`. -/
def hexVertex : Perm (Fin 6) := ⟨![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], by decide, by decide⟩

/-- One-hexagon honeycomb quotient on the torus. -/
def hexTorus : CombinatorialMap (Fin 6) where
  edgeInv := hexEdge
  vertexRot := hexVertex
  edgeInv_involutive := by decide
  edgeInv_ne := by decide

/-- Known answer: the face permutation is the 6-cycle `0 → 4 → 2 → 3 → 1 → 5 → 0`. -/
example : hexTorus.faceRot 0 = 4 ∧ hexTorus.faceRot 4 = 2 ∧ hexTorus.faceRot 2 = 3 ∧
    hexTorus.faceRot 3 = 1 ∧ hexTorus.faceRot 1 = 5 ∧ hexTorus.faceRot 5 = 0 := by decide

theorem hexTorus_trivalent : hexTorus.IsTrivalent := by
  intro d
  rw [vertexDegree, Nat.card_eq_fintype_card]
  revert d
  decide

theorem hexTorus_faceRot_sameCycle : ∀ d e : Fin 6, hexTorus.faceRot.SameCycle d e := by
  decide

theorem hexTorus_numFaces : hexTorus.numFaces = 1 := by
  rw [numFaces, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun p q => ?_⟩, ⟨⟦0⟧⟩⟩
  induction p using Quotient.inductionOn with
  | h d =>
    induction q using Quotient.inductionOn with
    | h e => exact Quotient.sound (hexTorus_faceRot_sameCycle d e)

/-- Known answers derived from the dart counts: `E = 3`, `V = 2`. -/
theorem hexTorus_numEdges : hexTorus.numEdges = 3 := by
  have hCount := hexTorus.card_darts_eq_two_mul_numEdges
  simp only [Fintype.card_fin] at hCount
  omega

theorem hexTorus_numVertices : hexTorus.numVertices = 2 := by
  have hCount := hexTorus.card_darts_eq_three_mul_numVertices hexTorus_trivalent
  simp only [Fintype.card_fin] at hCount
  omega

/-- The witness has genus one: `V - E + F = 2 - 3 + 1 = 0`. -/
theorem hexTorus_eulerChar : hexTorus.eulerChar = 0 := by
  rw [eulerChar, hexTorus_numVertices, hexTorus_numEdges, hexTorus_numFaces]
  norm_num

/-- Non-vacuity: all hypotheses of the torus theorem hold together, giving mean six. -/
example : hexTorus.meanSides = 6 :=
  hexTorus.meanSides_eq_six_of_torus hexTorus_trivalent hexTorus_eulerChar

/-- Known answer: the single face is a hexagon. -/
example : ∀ f : hexTorus.Face, hexTorus.faceSides f = 6 := by
  intro f
  have hSum := hexTorus.sum_faceSides_eq_card_darts
  obtain ⟨hSub, -⟩ := Nat.card_eq_one_iff_unique.mp hexTorus_numFaces
  rw [Finset.sum_eq_single f (fun g _ hNe => absurd (Subsingleton.elim g f) hNe) (by simp),
    Fintype.card_fin] at hSum
  exact hSum


/-! ### Sphere witness: the theta graph -/

/-- Rotation system of the theta graph on the sphere: `(0 1 2)` around `u`, `(3 5 4)` around `w`. -/
def thetaVertex : Perm (Fin 6) := ⟨![1, 2, 0, 5, 3, 4], ![2, 0, 1, 4, 5, 3], by decide, by decide⟩

/-- Theta graph on the sphere: two trivalent vertices, three edges and three digon faces. -/
def thetaSphere : CombinatorialMap (Fin 6) where
  edgeInv := hexEdge
  vertexRot := thetaVertex
  edgeInv_involutive := by decide
  edgeInv_ne := by decide

theorem thetaSphere_trivalent : thetaSphere.IsTrivalent := by
  intro d
  rw [vertexDegree, Nat.card_eq_fintype_card]
  revert d
  decide

theorem thetaSphere_faceSides (f : thetaSphere.Face) : thetaSphere.faceSides f = 2 := by
  induction f using Quotient.inductionOn with
  | h d =>
    rw [faceSides_mk]
    refine orbit_card_eq_of_period _ 2 (by norm_num) d ?_ ?_
    · revert d; decide
    · intro s hPos hLt
      interval_cases s
      revert d; decide

theorem thetaSphere_numFaces : thetaSphere.numFaces = 3 := by
  have hSum := thetaSphere.sum_faceSides_eq_card_darts
  simp only [thetaSphere_faceSides, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_fin] at hSum
  rw [numFaces, Nat.card_eq_fintype_card]
  omega

theorem thetaSphere_eulerChar : thetaSphere.eulerChar = 2 := by
  have hE := thetaSphere.card_darts_eq_two_mul_numEdges
  have hV := thetaSphere.card_darts_eq_three_mul_numVertices thetaSphere_trivalent
  simp only [Fintype.card_fin] at hE hV
  rw [eulerChar, thetaSphere_numFaces]
  omega

/-- Non-vacuity of the sphere formula: three digons, mean `2 = 6 - 12/3`. -/
example : thetaSphere.meanSides = 2 := by
  rw [thetaSphere.meanSides_eq_of_sphere thetaSphere_trivalent thetaSphere_eulerChar,
    thetaSphere_numFaces]
  norm_num

/-- Non-vacuity of the planar inner-face formula: with one digon as outer face, the two inner
faces are digons, `6 - (6 + 2)/(3 - 1) = 2`. -/
example (outer : thetaSphere.Face) : thetaSphere.innerMeanSides outer = 2 := by
  rw [thetaSphere.innerMeanSides_eq_of_sphere thetaSphere_trivalent thetaSphere_eulerChar outer
    (by rw [thetaSphere_numFaces]; norm_num), thetaSphere_numFaces, thetaSphere_faceSides]
  norm_num

/-! ### The honeycomb family on the `m × n` torus -/

/-- Known answer: on the `2 × 3` honeycomb torus the face permutation sends the `A`-dart of
direction `0` in cell `(0, 0)` to the `B`-dart of direction `1` in the same cell. -/
example : (honeycombTorus 2 3).faceRot ((0, 0), 0, 0) = ((0, 0), 1, 1) := by decide

/-- Known answer: the `2 × 3` honeycomb torus has `6` hexagonal faces, `18` edges, `12` vertices. -/
example : (honeycombTorus 2 3).numFaces = 6 ∧ (honeycombTorus 2 3).numEdges = 18 ∧
    (honeycombTorus 2 3).numVertices = 12 := by
  obtain ⟨hF, hE, hV, -⟩ := honeycombTorus_spec 2 3
  exact ⟨hF, hE, hV⟩

/-- Non-vacuity of the limit theorem: the `(n+1) × (n+1)` honeycomb tori have `χ = 0` and
`F → ∞`, so their mean tends to six. -/
example : Filter.Tendsto (fun n : ℕ => ((honeycombTorus (n + 1) (n + 1)).meanSides : ℝ))
    Filter.atTop (nhds 6) := by
  refine meanSides_tendsto_six (fun n : ℕ => honeycombTorus (n + 1) (n + 1))
    (fun n => honeycomb_isTrivalent _ _) 0 (fun n => (honeycombTorus_spec (n + 1) (n + 1)).2.2.2.1) ?_
  refine Filter.tendsto_atTop_mono (fun n => ?_) Filter.tendsto_id
  rw [(honeycombTorus_spec (n + 1) (n + 1)).1]
  simp only [id]
  nlinarith

end CoelestisTest.Microstructure.TrivalentMapMeanSides
