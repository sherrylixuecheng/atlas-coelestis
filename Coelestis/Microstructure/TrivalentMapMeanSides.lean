import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Mean of six sides per cell in a trivalent map on the torus (MK-21)

A two-dimensional cellular network (a grain or foam microstructure, a soap froth) is modelled as a
finite *combinatorial map*: a finite set `D` of darts (half-edges) with

* a fixed-point-free involution `edgeInv` (written α); its orbits are the edges,
* a permutation `vertexRot` (written σ) giving the cyclic order of darts around each vertex;
  its orbits are the vertices,
* the face permutation `faceRot = σ * α` (φ d = σ (α d)); its orbits are the faces, and the number
  of sides of a face is the number of darts in its orbit.

The Euler characteristic is `χ = V - E + F`. Following the standard Heffter–Edmonds convention
for combinatorial maps (rotation systems), the genus `g` of the orientable surface carrying a
connected map is *defined* by `χ = 2 - 2g`. Mathlib has no theory of surfaces or cell
decompositions, so the topological Euler formula is not available; on the torus (`g = 1`) the
relation `V - E + F = 0` is the definition of genus one in this model and enters the general
theorems only as the explicit hypothesis `hTorus : M.eulerChar = 0` (or `hGenus`, `hSphere`).
For the explicit honeycomb family below, `V - E + F = 0` is *computed* from the permutations.

Setting and assumptions: `D` finite with decidable equality; `edgeInv` an involution with no fixed
point (the hypotheses are fields of the structure); trivalence `IsTrivalent` (every vertex has
exactly three darts) is an explicit hypothesis; `D` nonempty so that there is at least one face.
Loops, multiple edges and faces meeting themselves are allowed and counted with multiplicity.

Derived from the permutation structure (not assumed): `|D| = 2E` (orbits of a fixed-point-free
involution have size two), `|D| = 3V` for a trivalent map, and `Σ_faces sides = |D| = 2E` (the faces
partition the darts). Hence the mean number of sides per face is
`2E / F = 6 - 6χ/F = 6 - 12(1 - g)/F`, exactly `6` on the torus.

Sphere and plane: on the sphere (`χ = 2`) the mean is `6 - 12/F`, and for any family of trivalent
maps of fixed `χ` with `F → ∞` the mean tends to `6`. A planar network is a sphere map with one
chosen outer face; the mean over the inner faces is `6 - (6 + s)/(F - 1)` (`s` the outer-face side
count) and tends to `6` when `F → ∞` and `s/F → 0`.

Honeycomb family: for any finite abelian group `G` of unit cells and periods `a`, `b`, the
honeycomb map on darts `G × Fin 2 × Fin 3` is trivalent, every face is a hexagon (`φ⁶ = 1` and the
six iterates are distinct), `F = |G|`, `E = 3|G|`, `V = 2|G|`, `V - E + F = 0` and the mean is
`6`; the `m × n` torus is `G = ZMod m × ZMod n` with periods `(1, 0)`, `(0, 1)`, for all
`m, n ≥ 1`.

Proof sketch: the orbits of any permutation partition the darts, so `|D|` is the sum of the orbit
sizes; constant orbit size `k` gives `|D| = k · #orbits`; the rest is linear algebra in `ℚ` and
limits in `ℝ`. For the honeycomb the `(Fin 2 × Fin 3)` label advances by `(1, 1)` under `φ`, which
makes the six iterates distinct, and the lattice shifts cancel over six steps.

Not covered: the topological Euler formula for cell decompositions of a surface (genus is defined
combinatorially); connectedness of the honeycomb family (it holds when `a`, `b` generate `G`, as for
the `m × n` torus, but is not proved and not needed for the counts); non-orientable surfaces;
three-dimensional networks.
Catalogue id: MK-21. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Equiv

/-- A combinatorial map on darts `D`: `edgeInv` (α) pairs the two darts of each edge and has no
fixed point; `vertexRot` (σ) is the cyclic order of darts around each vertex. -/
structure CombinatorialMap (D : Type*) where
  edgeInv : Perm D
  vertexRot : Perm D
  edgeInv_involutive : ∀ d, edgeInv (edgeInv d) = d
  edgeInv_ne : ∀ d, edgeInv d ≠ d

namespace CombinatorialMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The orbits of a permutation of a finite type form a finite type. -/
instance orbitFintype (f : Perm D) : Fintype (Quotient (Perm.SameCycle.setoid f)) :=
  @Quotient.fintype _ _ (Perm.SameCycle.setoid f) (inferInstanceAs (DecidableRel (Perm.SameCycle f)))

/-- The face permutation `φ = σ ∘ α`: `faceRot d = vertexRot (edgeInv d)`. -/
def faceRot (M : CombinatorialMap D) : Perm D := M.vertexRot * M.edgeInv

/-- Vertices: orbits of `vertexRot`. -/
abbrev Vertex (M : CombinatorialMap D) : Type _ := Quotient (Perm.SameCycle.setoid M.vertexRot)
/-- Edges: orbits of `edgeInv`. -/
abbrev Edge (M : CombinatorialMap D) : Type _ := Quotient (Perm.SameCycle.setoid M.edgeInv)
/-- Faces: orbits of `faceRot`. -/
abbrev Face (M : CombinatorialMap D) : Type _ := Quotient (Perm.SameCycle.setoid M.faceRot)

/-- Number of vertices `V`. -/
noncomputable def numVertices (M : CombinatorialMap D) : ℕ := Nat.card M.Vertex
/-- Number of edges `E`. -/
noncomputable def numEdges (M : CombinatorialMap D) : ℕ := Nat.card M.Edge
/-- Number of faces `F`. -/
noncomputable def numFaces (M : CombinatorialMap D) : ℕ := Nat.card M.Face

/-- Euler characteristic `χ = V - E + F`; genus `g` means `χ = 2 - 2g`. -/
noncomputable def eulerChar (M : CombinatorialMap D) : ℤ :=
  (M.numVertices : ℤ) - M.numEdges + M.numFaces

/-- Degree of the vertex containing dart `d`: the number of darts in its `vertexRot`-orbit. -/
noncomputable def vertexDegree (M : CombinatorialMap D) (d : D) : ℕ :=
  Nat.card {e : D // M.vertexRot.SameCycle d e}

/-- Trivalence: every vertex carries exactly three darts. -/
def IsTrivalent (M : CombinatorialMap D) : Prop := ∀ d : D, M.vertexDegree d = 3

/-- Number of sides of face `f`: the number of darts in the `faceRot`-orbit `f`. -/
noncomputable def faceSides (M : CombinatorialMap D) (f : M.Face) : ℕ :=
  Nat.card {d : D // (⟦d⟧ : M.Face) = f}

/-- Mean number of sides per face, `(Σ_f sides f) / F`. -/
noncomputable def meanSides (M : CombinatorialMap D) : ℚ :=
  (∑ f : M.Face, (M.faceSides f : ℚ)) / M.numFaces

/-- The orbits of any permutation partition the darts. -/
theorem card_eq_sum_orbit_card (f : Perm D) :
    Fintype.card D = ∑ q : Quotient (Perm.SameCycle.setoid f),
      Nat.card {d : D // (⟦d⟧ : Quotient (Perm.SameCycle.setoid f)) = q} := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_sigma,
    Nat.card_congr (Equiv.sigmaFiberEquiv (fun d : D => (⟦d⟧ : Quotient (Perm.SameCycle.setoid f))))]

private theorem orbit_card_of_uniform (f : Perm D) (k : ℕ)
    (hUniform : ∀ d : D, Nat.card {e : D // f.SameCycle d e} = k) :
    Fintype.card D = k * Nat.card (Quotient (Perm.SameCycle.setoid f)) := by
  rw [card_eq_sum_orbit_card f]
  have hFiber : ∀ q : Quotient (Perm.SameCycle.setoid f),
      Nat.card {d : D // (⟦d⟧ : Quotient (Perm.SameCycle.setoid f)) = q} = k := by
    intro q
    induction q using Quotient.inductionOn with
    | h d0 =>
      rw [← hUniform d0]
      apply Nat.card_congr
      refine Equiv.subtypeEquivRight (fun d => ?_)
      rw [Quotient.eq]
      exact ⟨fun h => Perm.SameCycle.symm h, fun h => Perm.SameCycle.symm h⟩
  simp only [hFiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  ring

omit [DecidableEq D] in
private theorem edge_orbit_iff (M : CombinatorialMap D) (d e : D) :
    M.edgeInv.SameCycle d e ↔ e = d ∨ e = M.edgeInv d := by
  constructor
  · intro hSame
    obtain ⟨n, hn⟩ := hSame.exists_nat_pow_eq
    rw [← hn]
    clear hn
    induction n with
    | zero => left; simp
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with h | h
      · right; rw [h]
      · left; rw [h, M.edgeInv_involutive]
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩

/-- Each edge consists of exactly two darts, derived from `α² = 1` and `α d ≠ d`. -/
theorem edge_orbit_card (M : CombinatorialMap D) (d : D) :
    Nat.card {e : D // M.edgeInv.SameCycle d e} = 2 := by
  have hEquiv : {e : D // M.edgeInv.SameCycle d e} ≃ {e : D // e ∈ ({d, M.edgeInv d} : Finset D)} :=
    Equiv.subtypeEquivRight (fun e => by
      rw [edge_orbit_iff]; simp)
  rw [Nat.card_congr hEquiv, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_pair (M.edgeInv_ne d).symm]

/-- `|D| = 2E`. (MK-21.3) -/
theorem card_darts_eq_two_mul_numEdges (M : CombinatorialMap D) :
    Fintype.card D = 2 * M.numEdges :=
  orbit_card_of_uniform M.edgeInv 2 (edge_orbit_card M)

/-- For a trivalent map `|D| = 3V`, hence `3V = 2E`. (MK-21.4) -/
theorem card_darts_eq_three_mul_numVertices (M : CombinatorialMap D) (hTri : M.IsTrivalent) :
    Fintype.card D = 3 * M.numVertices :=
  orbit_card_of_uniform M.vertexRot 3 hTri

/-- The faces partition the darts: `Σ_f sides f = |D|`. (MK-21.5) -/
theorem sum_faceSides_eq_card_darts (M : CombinatorialMap D) :
    ∑ f : M.Face, M.faceSides f = Fintype.card D :=
  (card_eq_sum_orbit_card M.faceRot).symm

/-- `Σ_f sides f = 2E`. (MK-21.5) -/
theorem sum_faceSides_eq_two_mul_numEdges (M : CombinatorialMap D) :
    ∑ f : M.Face, M.faceSides f = 2 * M.numEdges := by
  rw [sum_faceSides_eq_card_darts, card_darts_eq_two_mul_numEdges]

omit [DecidableEq D] in
/-- A map with at least one dart has at least one face. -/
theorem numFaces_pos (M : CombinatorialMap D) [Nonempty D] : 0 < M.numFaces := by
  have : Nonempty M.Face := ⟨⟦Classical.arbitrary D⟧⟩
  exact Nat.card_pos

/-- Trivalent map of Euler characteristic `χ`: mean sides `= 6 - 6χ/F`. (MK-21.6) -/
theorem meanSides_eq (M : CombinatorialMap D) [Nonempty D] (hTri : M.IsTrivalent) :
    M.meanSides = 6 - 6 * (M.eulerChar : ℚ) / M.numFaces := by
  have hF : (0 : ℚ) < M.numFaces := by exact_mod_cast M.numFaces_pos
  have hSum : (∑ f : M.Face, (M.faceSides f : ℚ)) = (Fintype.card D : ℚ) := by
    exact_mod_cast M.sum_faceSides_eq_card_darts
  have hE : (Fintype.card D : ℚ) = 2 * M.numEdges := by
    exact_mod_cast M.card_darts_eq_two_mul_numEdges
  have hV : (Fintype.card D : ℚ) = 3 * M.numVertices := by
    exact_mod_cast M.card_darts_eq_three_mul_numVertices hTri
  unfold meanSides eulerChar
  rw [hSum]
  push_cast
  field_simp
  linarith

/-- Genus form: if `χ = 2 - 2g`, mean sides `= 6 - 12(1 - g)/F`. (MK-21.6) -/
theorem meanSides_eq_of_genus (M : CombinatorialMap D) [Nonempty D] (hTri : M.IsTrivalent)
    (g : ℕ) (hGenus : M.eulerChar = 2 - 2 * (g : ℤ)) :
    M.meanSides = 6 - 12 * (1 - (g : ℚ)) / M.numFaces := by
  rw [M.meanSides_eq hTri, hGenus]
  push_cast
  ring

/-- On the torus (`V - E + F = 0`) a trivalent map has exactly six sides per face on
average. (MK-21.7) -/
theorem meanSides_eq_six_of_torus (M : CombinatorialMap D) [Nonempty D] (hTri : M.IsTrivalent)
    (hTorus : M.eulerChar = 0) : M.meanSides = 6 := by
  rw [M.meanSides_eq hTri, hTorus]
  simp

/-! ### Sphere and plane: mean `6 - 12/F` and its limit -/

/-- Sphere (`χ = 2`, genus zero): mean sides `= 6 - 12/F`. (MK-21.8) -/
theorem meanSides_eq_of_sphere (M : CombinatorialMap D) [Nonempty D] (hTri : M.IsTrivalent)
    (hSphere : M.eulerChar = 2) : M.meanSides = 6 - 12 / M.numFaces := by
  rw [M.meanSides_eq hTri, hSphere]
  push_cast
  ring

/-- For any family of trivalent maps with the same Euler characteristic `χ` (for instance
spheres, `χ = 2`) whose number of faces tends to infinity, the mean number of sides tends to six.
(MK-21.8) -/
theorem meanSides_tendsto_six {ι : Type*} {l : Filter ι} {Ds : ι → Type*}
    [∀ i, Fintype (Ds i)] [∀ i, DecidableEq (Ds i)] [∀ i, Nonempty (Ds i)]
    (Ms : ∀ i, CombinatorialMap (Ds i)) (hTri : ∀ i, (Ms i).IsTrivalent) (χ : ℤ)
    (hChi : ∀ i, (Ms i).eulerChar = χ)
    (hFaces : Filter.Tendsto (fun i => (Ms i).numFaces) l Filter.atTop) :
    Filter.Tendsto (fun i => ((Ms i).meanSides : ℝ)) l (nhds 6) := by
  have hZero : Filter.Tendsto (fun i => (6 * χ : ℝ) / ((Ms i).numFaces : ℝ)) l (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (6 * χ : ℝ)).comp hFaces
  have hLim := (tendsto_const_nhds (x := (6 : ℝ))).sub hZero
  rw [sub_zero] at hLim
  refine hLim.congr (fun i => ?_)
  rw [(Ms i).meanSides_eq (hTri i), hChi i]
  push_cast
  ring

/-- Faces can be compared for equality. -/
instance orbitDecidableEq (f : Perm D) : DecidableEq (Quotient (Perm.SameCycle.setoid f)) :=
  @Quotient.decidableEq _ (Perm.SameCycle.setoid f)
    (inferInstanceAs (DecidableRel (Perm.SameCycle f)))

/-- Mean number of sides over the inner faces of a planar network: all faces except a chosen
outer face. -/
noncomputable def innerMeanSides (M : CombinatorialMap D) (outer : M.Face) : ℚ :=
  (∑ f ∈ Finset.univ.erase outer, (M.faceSides f : ℚ)) / ((M.numFaces : ℚ) - 1)

/-- Planar network (sphere map, `χ = 2`) with an outer face of `s` sides: the inner faces have
mean `6 - (6 + s)/(F - 1)` sides. (MK-21.9) -/
theorem innerMeanSides_eq_of_sphere (M : CombinatorialMap D) (hTri : M.IsTrivalent)
    (hSphere : M.eulerChar = 2) (outer : M.Face) (hTwo : 2 ≤ M.numFaces) :
    M.innerMeanSides outer = 6 - (6 + (M.faceSides outer : ℚ)) / ((M.numFaces : ℚ) - 1) := by
  have hF : (2 : ℚ) ≤ M.numFaces := by exact_mod_cast hTwo
  have hSum : (M.faceSides outer : ℚ) + ∑ f ∈ Finset.univ.erase outer, (M.faceSides f : ℚ) =
      (Fintype.card D : ℚ) := by
    rw [Finset.add_sum_erase Finset.univ (fun f => (M.faceSides f : ℚ)) (Finset.mem_univ outer)]
    exact_mod_cast M.sum_faceSides_eq_card_darts
  have hE : (Fintype.card D : ℚ) = 2 * M.numEdges := by
    exact_mod_cast M.card_darts_eq_two_mul_numEdges
  have hV : (Fintype.card D : ℚ) = 3 * M.numVertices := by
    exact_mod_cast M.card_darts_eq_three_mul_numVertices hTri
  have hChi : (M.numVertices : ℚ) - M.numEdges + M.numFaces = 2 := by
    have hCast : ((M.eulerChar : ℤ) : ℚ) = 2 := by rw [hSphere]; norm_num
    rw [eulerChar] at hCast
    push_cast at hCast
    linarith
  have hDen : (M.numFaces : ℚ) - 1 ≠ 0 := by linarith
  unfold innerMeanSides
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hDen]
  linarith

/-- Planar limit: for trivalent planar networks (sphere maps) whose number of faces tends to
infinity while the outer boundary is small, `s/F → 0`, the mean number of sides of the inner
faces tends to six. (MK-21.9) -/
theorem innerMeanSides_tendsto_six {ι : Type*} {l : Filter ι} {Ds : ι → Type*}
    [∀ i, Fintype (Ds i)] [∀ i, DecidableEq (Ds i)]
    (Ms : ∀ i, CombinatorialMap (Ds i)) (hTri : ∀ i, (Ms i).IsTrivalent)
    (hSphere : ∀ i, (Ms i).eulerChar = 2) (outer : ∀ i, (Ms i).Face)
    (hFaces : Filter.Tendsto (fun i => (Ms i).numFaces) l Filter.atTop)
    (hBoundary : Filter.Tendsto
      (fun i => ((Ms i).faceSides (outer i) : ℝ) / ((Ms i).numFaces : ℝ)) l (nhds 0)) :
    Filter.Tendsto (fun i => ((Ms i).innerMeanSides (outer i) : ℝ)) l (nhds 6) := by
  have hTwo : ∀ᶠ i in l, 2 ≤ (Ms i).numFaces := hFaces.eventually_ge_atTop 2
  have hTwelve : Filter.Tendsto (fun i => (12 : ℝ) / ((Ms i).numFaces : ℝ)) l (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (12 : ℝ)).comp hFaces
  have hUpper := hTwelve.add (hBoundary.const_mul 2)
  rw [mul_zero, add_zero] at hUpper
  have hCorr : Filter.Tendsto
      (fun i => (6 + ((Ms i).faceSides (outer i) : ℝ)) / (((Ms i).numFaces : ℝ) - 1)) l
      (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
    · filter_upwards [hTwo] with i hi
      have hFi : (2 : ℝ) ≤ (Ms i).numFaces := by exact_mod_cast hi
      apply div_nonneg <;> [positivity; linarith]
    · filter_upwards [hTwo] with i hi
      have hFi : (2 : ℝ) ≤ (Ms i).numFaces := by exact_mod_cast hi
      have hS : (0 : ℝ) ≤ (Ms i).faceSides (outer i) := by positivity
      rw [div_le_iff₀ (by linarith), mul_div_assoc', ← add_div, div_mul_eq_mul_div,
        le_div_iff₀ (by linarith)]
      nlinarith
  have hLim := (tendsto_const_nhds (x := (6 : ℝ))).sub hCorr
  rw [sub_zero] at hLim
  refine hLim.congr' ?_
  filter_upwards [hTwo] with i hi
  rw [(Ms i).innerMeanSides_eq_of_sphere (hTri i) (hSphere i) (outer i) hi]
  push_cast
  ring

/-! ### Orbits of known period -/

omit [DecidableEq D] in
/-- If `f^k` fixes `d` and no smaller positive power does, the orbit of `d` has `k` darts. -/
theorem orbit_card_eq_of_period (f : Perm D) (k : ℕ) (hk : 0 < k) (d : D)
    (hPeriod : (f ^ k) d = d) (hMinimal : ∀ s, 0 < s → s < k → (f ^ s) d ≠ d) :
    Nat.card {e : D // f.SameCycle d e} = k := by
  classical
  have hPowMul : ∀ q : ℕ, (f ^ (k * q)) d = d := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hPeriod, ih]
  have hIff : ∀ e, f.SameCycle d e ↔ e ∈ (Finset.range k).image (fun s => (f ^ s) d) := by
    intro e
    constructor
    · intro hSame
      obtain ⟨n, hn⟩ := hSame.exists_nat_pow_eq
      refine Finset.mem_image.mpr ⟨n % k, Finset.mem_range.mpr (Nat.mod_lt _ hk), ?_⟩
      rw [← hn]
      conv_rhs => rw [← Nat.mod_add_div n k, pow_add, Perm.mul_apply, hPowMul]
    · intro hMem
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hMem
      exact ⟨s, by simp⟩
  have hInj : Set.InjOn (fun s => (f ^ s) d) (Finset.range k : Set ℕ) := by
    have hKey : ∀ a b, a < b → b < k → (f ^ a) d ≠ (f ^ b) d := by
      intro a b hab hb hEq
      apply hMinimal (b - a) (by omega) (by omega)
      apply (f ^ a).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le, ← hEq]
    intro a ha b hb hEq
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd hEq (hKey a b hlt hb)
    · exact heq
    · exact absurd hEq.symm (hKey b a hgt ha)
  rw [Nat.card_congr (Equiv.subtypeEquivRight hIff), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_image_of_injOn hInj, Finset.card_range]

omit [Fintype D] [DecidableEq D] in
/-- The number of darts of a face is the size of the `faceRot`-orbit of any of its darts. -/
theorem faceSides_mk (M : CombinatorialMap D) (d : D) :
    M.faceSides ⟦d⟧ = Nat.card {e : D // M.faceRot.SameCycle d e} := by
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun e => ?_)
  rw [Quotient.eq]
  exact ⟨fun h => Perm.SameCycle.symm h, fun h => Perm.SameCycle.symm h⟩

end CombinatorialMap

/-! ### The honeycomb on a torus

Darts `(x, t, k) : G × Fin 2 × Fin 3` for a finite abelian group `G` (the translation lattice
modulo the torus periods): `x` labels a unit cell, `t = 0, 1` its two vertices `A`, `B`, and
`k` the three edge directions. Edge `k` joins `A(x)` to `B(x - δ k)`, with `δ 0 = 0`, `δ 1 = a`,
`δ 2 = b`; the rotation at every vertex is `k ↦ k + 1`. -/

section Honeycomb

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Lattice shifts of the three edge directions. -/
def honeyShift (a b : G) : Fin 3 → G := ![0, a, b]

/-- The edge involution of the honeycomb as a function. -/
def honeyEdgeFun (a b : G) (d : G × Fin 2 × Fin 3) : G × Fin 2 × Fin 3 :=
  if d.2.1 = 0 then (d.1 - honeyShift a b d.2.2, 1, d.2.2)
  else (d.1 + honeyShift a b d.2.2, 0, d.2.2)

/-- The edge involution of the honeycomb. -/
def honeyEdge (a b : G) : Perm (G × Fin 2 × Fin 3) where
  toFun := honeyEdgeFun a b
  invFun := honeyEdgeFun a b
  left_inv := by
    rintro ⟨x, t, k⟩
    fin_cases t <;> simp [honeyEdgeFun]
  right_inv := by
    rintro ⟨x, t, k⟩
    fin_cases t <;> simp [honeyEdgeFun]

/-- The vertex rotation of the honeycomb: `k ↦ k + 1` at every vertex. -/
def honeyVertex : Perm (G × Fin 2 × Fin 3) :=
  Equiv.prodCongr (Equiv.refl G) (Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.addRight 1))

/-- The honeycomb map on the torus `G` with periods generated by `a`, `b`. -/
def honeycomb (a b : G) : CombinatorialMap (G × Fin 2 × Fin 3) where
  edgeInv := honeyEdge a b
  vertexRot := honeyVertex
  edgeInv_involutive := (honeyEdge a b).left_inv
  edgeInv_ne := by
    rintro ⟨x, t, k⟩ hEq
    have hT := congrArg (fun d : G × Fin 2 × Fin 3 => d.2.1) hEq
    fin_cases t <;> simp [honeyEdge, honeyEdgeFun] at hT

end Honeycomb

section HoneycombProofs

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

open CombinatorialMap

omit [Fintype G] [DecidableEq G] in
private theorem honeycomb_faceRot_snd (a b : G) (d : G × Fin 2 × Fin 3) :
    ((honeycomb a b).faceRot d).2 = (d.2.1 + 1, d.2.2 + 1) := by
  obtain ⟨x, t, k⟩ := d
  fin_cases t <;> simp [faceRot, honeycomb, honeyEdge, honeyEdgeFun, honeyVertex]

omit [Fintype G] [DecidableEq G] in
private theorem honeycomb_faceRot_pow_snd (a b : G) (d : G × Fin 2 × Fin 3) (s : ℕ) :
    (((honeycomb a b).faceRot ^ s) d).2 =
      (fun p : Fin 2 × Fin 3 => (p.1 + 1, p.2 + 1))^[s] d.2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', Perm.mul_apply, honeycomb_faceRot_snd, ih, Function.iterate_succ_apply']

omit [Fintype G] [DecidableEq G] in
private theorem honeycomb_faceRot_pow_six (a b : G) (d : G × Fin 2 × Fin 3) :
    ((honeycomb a b).faceRot ^ 6) d = d := by
  obtain ⟨x, t, k⟩ := d
  simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply]
  fin_cases t <;> fin_cases k <;>
    simp [faceRot, honeycomb, honeyEdge, honeyEdgeFun, honeyVertex, honeyShift] <;> abel

omit [DecidableEq G] in
/-- Every face of the honeycomb is a hexagon, derived from the permutations. (MK-21.10) -/
theorem honeycomb_faceSides (a b : G) (f : (honeycomb a b).Face) :
    (honeycomb a b).faceSides f = 6 := by
  induction f using Quotient.inductionOn with
  | h d =>
    rw [faceSides_mk]
    refine orbit_card_eq_of_period _ 6 (by norm_num) d (honeycomb_faceRot_pow_six a b d) ?_
    intro s hPos hLt hEq
    have hSnd := congrArg Prod.snd hEq
    rw [honeycomb_faceRot_pow_snd] at hSnd
    obtain ⟨x, t, k⟩ := d
    dsimp only at hSnd
    interval_cases s <;> fin_cases t <;> fin_cases k <;> revert hSnd <;> decide

omit [DecidableEq G] in
/-- Every vertex of the honeycomb is trivalent. (MK-21.10) -/
theorem honeycomb_isTrivalent (a b : G) : (honeycomb a b).IsTrivalent := by
  intro d
  refine orbit_card_eq_of_period _ 3 (by norm_num) d ?_ ?_
  · obtain ⟨x, t, k⟩ := d
    simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply]
    fin_cases k <;> simp [honeycomb, honeyVertex]
  · intro s hPos hLt hEq
    obtain ⟨x, t, k⟩ := d
    interval_cases s <;> fin_cases k <;>
      simp [honeycomb, honeyVertex, pow_succ] at hEq

/-- Counts of the honeycomb on the torus `G`: `F = |G|`, `E = 3|G|`, `V = 2|G|`, and hence
`V - E + F = 0`. (MK-21.10) -/
theorem honeycomb_counts (a b : G) :
    (honeycomb a b).numFaces = Fintype.card G ∧ (honeycomb a b).numEdges = 3 * Fintype.card G ∧
      (honeycomb a b).numVertices = 2 * Fintype.card G ∧ (honeycomb a b).eulerChar = 0 := by
  have hCard : Fintype.card (G × Fin 2 × Fin 3) = 6 * Fintype.card G := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have hFaces := orbit_card_of_uniform (honeycomb a b).faceRot 6 (fun d => by
    rw [← faceSides_mk]; exact honeycomb_faceSides a b _)
  have hEdges := (honeycomb a b).card_darts_eq_two_mul_numEdges
  have hVerts := (honeycomb a b).card_darts_eq_three_mul_numVertices (honeycomb_isTrivalent a b)
  rw [hCard] at hFaces hEdges hVerts
  have hF : (honeycomb a b).numFaces = Fintype.card G := by
    have hQ : Nat.card (Quotient (Perm.SameCycle.setoid (honeycomb a b).faceRot)) =
        Fintype.card G := by omega
    exact hQ
  have hE : (honeycomb a b).numEdges = 3 * Fintype.card G := by omega
  have hV : (honeycomb a b).numVertices = 2 * Fintype.card G := by omega
  refine ⟨hF, hE, hV, ?_⟩
  rw [eulerChar, hF, hE, hV]
  push_cast
  ring

/-- The honeycomb on any torus has mean exactly six sides per face. (MK-21.10) -/
theorem honeycomb_meanSides [Nonempty G] (a b : G) : (honeycomb a b).meanSides = 6 :=
  (honeycomb a b).meanSides_eq_six_of_torus (honeycomb_isTrivalent a b)
    (honeycomb_counts a b).2.2.2

end HoneycombProofs

/-- The honeycomb on the `m × n` torus: unit cells `ZMod m × ZMod n`, periods `(1, 0)`, `(0, 1)`. -/
def honeycombTorus (m n : ℕ) [NeZero m] [NeZero n] :
    CombinatorialMap ((ZMod m × ZMod n) × Fin 2 × Fin 3) :=
  honeycomb ((1, 0) : ZMod m × ZMod n) (0, 1)

/-- The `m × n` honeycomb torus: `F = mn`, `E = 3mn`, `V = 2mn`, `V - E + F = 0`, every face is a
hexagon and the mean is six, all derived from the permutations. (MK-21.10) -/
theorem honeycombTorus_spec (m n : ℕ) [NeZero m] [NeZero n] :
    (honeycombTorus m n).numFaces = m * n ∧ (honeycombTorus m n).numEdges = 3 * (m * n) ∧
      (honeycombTorus m n).numVertices = 2 * (m * n) ∧ (honeycombTorus m n).eulerChar = 0 ∧
      (∀ f, (honeycombTorus m n).faceSides f = 6) ∧ (honeycombTorus m n).meanSides = 6 := by
  have hCard : Fintype.card (ZMod m × ZMod n) = m * n := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  obtain ⟨hF, hE, hV, hChi⟩ := honeycomb_counts ((1, 0) : ZMod m × ZMod n) (0, 1)
  rw [hCard] at hF hE hV
  exact ⟨hF, hE, hV, hChi, honeycomb_faceSides _ _, honeycomb_meanSides _ _⟩

end Coelestis.Microstructure
