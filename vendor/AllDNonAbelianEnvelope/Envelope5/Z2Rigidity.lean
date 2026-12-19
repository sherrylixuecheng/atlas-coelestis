module
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.Set

/-!
# Z₂ unit-cube and four-cell boundary rigidity

The ℤ₂ unit-cube holonomies are Boolean XORs of edge variables. The equator
cost is at most twice the face cost and equality classifies the face bits.
Applying the corresponding face predicates to all eight cubes in a
four-cell boundary leaves ten extremal patterns and three saturated pairs.
-/

@[expose] public section

namespace Envelope5

/-- Integer contribution `0` (`+1`) or `2` (`-1`) of a `Z_2` Wilson loop `b : Bool`. -/
def z2Act (b : Bool) : ℕ := if b then 2 else 0

/-- The 12 `Z_2` link variables (`false = +1, true = -1`) of a unit 3-cube `[0,1]^3`. -/
structure CubeZ2 where
  i000 : Bool
  j000 : Bool
  k000 : Bool
  j100 : Bool
  k100 : Bool
  i010 : Bool
  k010 : Bool
  i001 : Bool
  j001 : Bool
  k110 : Bool
  j101 : Bool
  i011 : Bool

namespace CubeZ2

def p01 (C : CubeZ2) : Bool := xor (xor (xor C.i000 C.j100) C.i010) C.j000
def p02 (C : CubeZ2) : Bool := xor (xor (xor C.i000 C.k100) C.i001) C.k000
def p12 (C : CubeZ2) : Bool := xor (xor (xor C.j000 C.k010) C.j001) C.k000
def p12_opp (C : CubeZ2) : Bool := xor (xor (xor C.j100 C.k110) C.j101) C.k100
def p01_opp (C : CubeZ2) : Bool := xor (xor (xor C.i001 C.j101) C.i011) C.j001
def p02_opp (C : CubeZ2) : Bool := xor (xor (xor C.k010 C.i011) C.k110) C.i010

def e1 (C : CubeZ2) : Bool := xor (xor (xor (xor (xor C.i000 C.j100) C.k110) C.i011) C.j001) C.k000
def e2 (C : CubeZ2) : Bool := xor (xor (xor (xor (xor C.i000 C.k100) C.j101) C.i011) C.k010) C.j000
def e3 (C : CubeZ2) : Bool := xor (xor (xor (xor (xor C.k000 C.i001) C.j101) C.k110) C.i010) C.j000
def e4 (C : CubeZ2) : Bool := xor (xor (xor (xor (xor C.k100 C.i001) C.j001) C.k010) C.i010) C.j100

def Sf (C : CubeZ2) : ℕ :=
  z2Act C.p01 + z2Act C.p02 + z2Act C.p12 + z2Act C.p12_opp + z2Act C.p01_opp + z2Act C.p02_opp

def Sh (C : CubeZ2) : ℕ :=
  z2Act C.e1 + z2Act C.e2 + z2Act C.e3 + z2Act C.e4

/-- Exact `Z_2` Bianchi identity on a unit 3-cube: the xor of all 6 faces is `false`. -/
theorem bianchi (C : CubeZ2) :
    xor (xor (xor (xor (xor C.p01 C.p02) C.p12) C.p12_opp) C.p01_opp) C.p02_opp = false := by
  rcases C with ⟨i000, j000, k000, j100, k100, i010, k010, i001, j001, k110, j101, i011⟩
  simp only [p01, p02, p12, p12_opp, p01_opp, p02_opp]
  revert i000 j000 k000 j100 k100 i010 k010 i001 j001 k110 j101 i011
  decide

/-- Exact face-flux formulas for all four 6-link skew-hexagon equators of a `Z_2` 3-cube. -/
theorem equators_from_faces (C : CubeZ2) :
    C.e1 = xor (xor C.p01 C.p12) C.p02_opp ∧
    C.e2 = xor (xor C.p02 C.p12) C.p01_opp ∧
    C.e3 = xor (xor C.p01 C.p02) C.p12_opp ∧
    C.e4 = xor (xor C.p01 C.p02) C.p12 := by
  rcases C with ⟨i000, j000, k000, j100, k100, i010, k010, i001, j001, k110, j101, i011⟩
  simp only [p01, p02, p12, p12_opp, p01_opp, p02_opp, e1, e2, e3, e4]
  revert i000 j000 k000 j100 k100 i010 k010 i001 j001 k110 j101 i011
  decide

end CubeZ2

/-- Face-flux action `Sf` of a 6-tuple of `Z_2` faces satisfying Bianchi. -/
def z2FacesSf (a b c d e f : Bool) : ℕ :=
  z2Act a + z2Act b + z2Act c + z2Act d + z2Act e + z2Act f

/-- Equator action `Sh` computed from a 6-tuple of `Z_2` faces `(p01,p02,p12,p12_opp,p01_opp,p02_opp)`. -/
def z2FacesSh (a b c d e f : Bool) : ℕ :=
  z2Act (xor (xor a c) f) + z2Act (xor (xor b c) e) +
  z2Act (xor (xor a b) d) + z2Act (xor (xor a b) c)

/-- Face-level `Z_2` factor-2 bound and exact equality characterization (over all 32 Bianchi tuples). -/
theorem z2_faces_factor_two_and_eq (a b c d e f : Bool)
    (hb : xor (xor (xor (xor (xor a b) c) d) e) f = false) :
    z2FacesSh a b c d e f ≤ 2 * z2FacesSf a b c d e f ∧
    (z2FacesSh a b c d e f = 2 * z2FacesSf a b c d e f ↔
      (a = false ∧ b = false ∧ c = false ∧ d = false ∧ e = false ∧ f = false) ∨
      (a = true  ∧ e = true  ∧ b = false ∧ c = false ∧ d = false ∧ f = false) ∨
      (b = true  ∧ f = true  ∧ a = false ∧ c = false ∧ d = false ∧ e = false) ∨
      (c = true  ∧ d = true  ∧ a = false ∧ b = false ∧ e = false ∧ f = false)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [z2FacesSh, z2FacesSf, z2Act] at hb ⊢

/-- **Theorem 3(a): Universal `Z_2` Three-Cube Factor-2 Bound:**
    Every 12-link `Z_2` gauge configuration on a unit 3-cube satisfies `Sh(C) ≤ 2 * Sf(C)`. -/
theorem z2_cube_Sh_le_two_Sf (C : CubeZ2) : C.Sh ≤ 2 * C.Sf := by
  have hb := C.bianchi
  have he := C.equators_from_faces
  have hmain := (z2_faces_factor_two_and_eq C.p01 C.p02 C.p12 C.p12_opp C.p01_opp C.p02_opp hb).1
  unfold CubeZ2.Sh CubeZ2.Sf z2FacesSh z2FacesSf at *
  rw [he.1, he.2.1, he.2.2.1, he.2.2.2]
  exact hmain

/-- **Exact `Z_2` Three-Cube Equality Characterization:**
    `C.Sh = 2 * C.Sf` iff either all 6 faces are unfrustrated (`Sf = 0, Sh = 0`) or exactly one
    opposite pair of faces is frustrated (`Sf = 4, Sh = 8`). -/
theorem z2_cube_equality_iff (C : CubeZ2) :
    C.Sh = 2 * C.Sf ↔
      (C.p01 = false ∧ C.p02 = false ∧ C.p12 = false ∧ C.p12_opp = false ∧ C.p01_opp = false ∧ C.p02_opp = false) ∨
      (C.p01 = true  ∧ C.p01_opp = true  ∧ C.p02 = false ∧ C.p12 = false ∧ C.p12_opp = false ∧ C.p02_opp = false) ∨
      (C.p02 = true  ∧ C.p02_opp = true  ∧ C.p01 = false ∧ C.p12 = false ∧ C.p12_opp = false ∧ C.p01_opp = false) ∨
      (C.p12 = true  ∧ C.p12_opp = true  ∧ C.p01 = false ∧ C.p02 = false ∧ C.p01_opp = false ∧ C.p02_opp = false) := by
  have hb := C.bianchi
  have he := C.equators_from_faces
  have hmain := (z2_faces_factor_two_and_eq C.p01 C.p02 C.p12 C.p12_opp C.p01_opp C.p02_opp hb).2
  unfold CubeZ2.Sh CubeZ2.Sf z2FacesSh z2FacesSf at *
  rw [he.1, he.2.1, he.2.2.1, he.2.2.2]
  exact hmain

/-- Predicate that a 6-tuple of `Z_2` cube faces obeys Bianchi AND attains `Sh = 2 * Sf`:
    either all 6 are `false` or exactly one opposite pair `(0,1)`-type is `true`. -/
def isExtremalZ2Cube (a b c d e f : Bool) : Prop :=
  (a = false ∧ b = false ∧ c = false ∧ d = false ∧ e = false ∧ f = false) ∨
  (a = true  ∧ e = true  ∧ b = false ∧ c = false ∧ d = false ∧ f = false) ∨
  (b = true  ∧ f = true  ∧ a = false ∧ c = false ∧ d = false ∧ e = false) ∨
  (c = true  ∧ d = true  ∧ a = false ∧ b = false ∧ e = false ∧ f = false)

/-- A `Z_2` plaquette flux configuration on `∂[0,1]^4`: 6 plane orientations (`p01, p02, p03, p12, p13, p23`),
    each having 4 parallel plaquettes indexed by the two transverse coordinates `(u, v) ∈ Bool × Bool`. -/
structure FourCellZ2Flux where
  p01 : Bool → Bool → Bool  -- transverse coords (x2, x3)
  p02 : Bool → Bool → Bool  -- transverse coords (x1, x3)
  p03 : Bool → Bool → Bool  -- transverse coords (x1, x2)
  p12 : Bool → Bool → Bool  -- transverse coords (x0, x3)
  p13 : Bool → Bool → Bool  -- transverse coords (x0, x2)
  p23 : Bool → Bool → Bool  -- transverse coords (x0, x1)

namespace FourCellZ2Flux

/-- The 8 boundary 3-cubes of `∂[0,1]^4` all satisfy `isExtremalZ2Cube`.
    Cube `(012, x3)` has faces `(p01 false x3, p02 false x3, p12 false x3, p12 true x3, p01 true x3, p02 true x3)`, etc. -/
def allCubesExtremal (F : FourCellZ2Flux) : Prop :=
  (∀ x3, isExtremalZ2Cube (F.p01 false x3) (F.p02 false x3) (F.p12 false x3)
                          (F.p12 true  x3) (F.p01 true  x3) (F.p02 true  x3)) ∧
  (∀ x2, isExtremalZ2Cube (F.p01 x2 false) (F.p03 false x2) (F.p13 false x2)
                          (F.p13 true  x2) (F.p01 x2 true)  (F.p03 true  x2)) ∧
  (∀ x1, isExtremalZ2Cube (F.p02 x1 false) (F.p03 x1 false) (F.p23 false x1)
                          (F.p23 true  x1) (F.p02 x1 true)  (F.p03 x1 true)) ∧
  (∀ x0, isExtremalZ2Cube (F.p12 x0 false) (F.p13 x0 false) (F.p23 x0 false)
                          (F.p23 x0 true)  (F.p12 x0 true)  (F.p13 x0 true))

/-- A plane-constant `Z_2` flux configuration determined by 6 plane bits `(b01,b02,b03,b12,b13,b23)`. -/
def ofPlaneBits (b01 b02 b03 b12 b13 b23 : Bool) : FourCellZ2Flux where
  p01 _ _ := b01
  p02 _ _ := b02
  p03 _ _ := b03
  p12 _ _ := b12
  p13 _ _ := b13
  p23 _ _ := b23

/-- Helper: in an extremal cube, opposite faces are equal and at most one opposite pair is `true`. -/
lemma extremal_opp_eq {a b c d e f : Bool} (h : isExtremalZ2Cube a b c d e f) :
    a = e ∧ b = f ∧ c = d ∧
    (a = true → b = false ∧ c = false) ∧
    (b = true → a = false ∧ c = false) ∧
    (c = true → a = false ∧ b = false) := by
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> simp

/-- **Theorem 3(b): Complete Exact Classification of All `Z_2` 4-Cell Extremizers (10 Classes, iff):**
    A `Z_2` flux configuration `F` on `∂[0,1]^4` makes all 8 boundary 3-cubes extremal
    (`Sh(Q) = 2 * Sf(Q)`) iff `F` is uniform on each of the 6 coordinate planes and equals ONE OF
    EXACTLY 10 configurations: 1 flat, 6 single-plane, or 3 Turán `K_2 ⊔ K_2`. -/
theorem z2_4cell_equality_classification (F : FourCellZ2Flux) :
    F.allCubesExtremal ↔
    (F = ofPlaneBits false false false false false false ∨
     F = ofPlaneBits true  false false false false false ∨
     F = ofPlaneBits false true  false false false false ∨
     F = ofPlaneBits false false true  false false false ∨
     F = ofPlaneBits false false false true  false false ∨
     F = ofPlaneBits false false false false true  false ∨
     F = ofPlaneBits false false false false false true  ∨
     F = ofPlaneBits true  false false false false true  ∨
     F = ofPlaneBits false true  false false true  false ∨
     F = ofPlaneBits false false true  true  false false) := by
  constructor
  · intro h
    rcases h with ⟨h012, h013, h023, h123⟩
    have hp01_0 : F.p01 false false = F.p01 true false := (extremal_opp_eq (h012 false)).1
    have hp01_1 : F.p01 false true  = F.p01 true true  := (extremal_opp_eq (h012 true)).1
    have hp01_2 : F.p01 false false = F.p01 false true := (extremal_opp_eq (h013 false)).1
    have hp02_0 : F.p02 false false = F.p02 true false := (extremal_opp_eq (h012 false)).2.1
    have hp02_1 : F.p02 false true  = F.p02 true true  := (extremal_opp_eq (h012 true)).2.1
    have hp02_2 : F.p02 false false = F.p02 false true := (extremal_opp_eq (h023 false)).1
    have hp03_0 : F.p03 false false = F.p03 true false := (extremal_opp_eq (h013 false)).2.1
    have hp03_1 : F.p03 false true  = F.p03 true true  := (extremal_opp_eq (h013 true)).2.1
    have hp03_2 : F.p03 false false = F.p03 false true := (extremal_opp_eq (h023 false)).2.1
    have hp12_0 : F.p12 false false = F.p12 true false := (extremal_opp_eq (h012 false)).2.2.1
    have hp12_1 : F.p12 false true  = F.p12 true true  := (extremal_opp_eq (h012 true)).2.2.1
    have hp12_2 : F.p12 false false = F.p12 false true := (extremal_opp_eq (h123 false)).1
    have hp13_0 : F.p13 false false = F.p13 true false := (extremal_opp_eq (h013 false)).2.2.1
    have hp13_1 : F.p13 false true  = F.p13 true true  := (extremal_opp_eq (h013 true)).2.2.1
    have hp13_2 : F.p13 false false = F.p13 false true := (extremal_opp_eq (h123 false)).2.1
    have hp23_0 : F.p23 false false = F.p23 true false := (extremal_opp_eq (h023 false)).2.2.1
    have hp23_1 : F.p23 false true  = F.p23 true true  := (extremal_opp_eq (h023 true)).2.2.1
    have hp23_2 : F.p23 false false = F.p23 false true := (extremal_opp_eq (h123 false)).2.2.1
    set b01 := F.p01 false false
    set b02 := F.p02 false false
    set b03 := F.p03 false false
    set b12 := F.p12 false false
    set b13 := F.p13 false false
    set b23 := F.p23 false false
    have hF_eq : F = ofPlaneBits b01 b02 b03 b12 b13 b23 := by
      cases F
      simp only [ofPlaneBits, FourCellZ2Flux.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext u v; cases u <;> cases v <;> simp_all [b01, b02, b03, b12, b13, b23])
    rw [hF_eq]
    have hm012 := extremal_opp_eq (h012 false)
    have hm013 := extremal_opp_eq (h013 false)
    have hm023 := extremal_opp_eq (h023 false)
    have hm123 := extremal_opp_eq (h123 false)
    have hmut :
        (b01 = true → b02 = false ∧ b12 = false ∧ b03 = false ∧ b13 = false) ∧
        (b02 = true → b01 = false ∧ b12 = false ∧ b03 = false ∧ b23 = false) ∧
        (b03 = true → b01 = false ∧ b13 = false ∧ b02 = false ∧ b23 = false) ∧
        (b12 = true → b01 = false ∧ b02 = false ∧ b13 = false ∧ b23 = false) ∧
        (b13 = true → b01 = false ∧ b03 = false ∧ b12 = false ∧ b23 = false) ∧
        (b23 = true → b02 = false ∧ b03 = false ∧ b12 = false ∧ b13 = false) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; exact ⟨(hm012.2.2.2.1 h).1, (hm012.2.2.2.1 h).2, (hm013.2.2.2.1 h).1, (hm013.2.2.2.1 h).2⟩
      · intro h; exact ⟨(hm012.2.2.2.2.1 h).1, (hm012.2.2.2.2.1 h).2, (hm023.2.2.2.1 h).1, (hm023.2.2.2.1 h).2⟩
      · intro h; exact ⟨(hm013.2.2.2.2.1 h).1, (hm013.2.2.2.2.1 h).2, (hm023.2.2.2.2.1 h).1, (hm023.2.2.2.2.1 h).2⟩
      · intro h; exact ⟨(hm012.2.2.2.2.2 h).1, (hm012.2.2.2.2.2 h).2, (hm123.2.2.2.1 h).1, (hm123.2.2.2.1 h).2⟩
      · intro h; exact ⟨(hm013.2.2.2.2.2 h).1, (hm013.2.2.2.2.2 h).2, (hm123.2.2.2.2.1 h).1, (hm123.2.2.2.2.1 h).2⟩
      · intro h; exact ⟨(hm023.2.2.2.2.2 h).1, (hm023.2.2.2.2.2 h).2, (hm123.2.2.2.2.2 h).1, (hm123.2.2.2.2.2 h).2⟩
    generalize b01 = x01 at hmut ⊢
    generalize b02 = x02 at hmut ⊢
    generalize b03 = x03 at hmut ⊢
    generalize b12 = x12 at hmut ⊢
    generalize b13 = x13 at hmut ⊢
    generalize b23 = x23 at hmut ⊢
    cases x01 <;> cases x02 <;> cases x03 <;> cases x12 <;> cases x13 <;> cases x23 <;>
      simp at hmut ⊢
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [allCubesExtremal, ofPlaneBits, isExtremalZ2Cube]

/-- Predicate that a 6-tuple of `Z_2` cube faces attains simultaneous saturation `(Sf = 4, Sh = 8)`:
    exactly one opposite pair of faces is frustrated. -/
def isSaturatedZ2Cube (a b c d e f : Bool) : Prop :=
  (a = true ∧ e = true ∧ b = false ∧ c = false ∧ d = false ∧ f = false) ∨
  (b = true ∧ f = true ∧ a = false ∧ c = false ∧ d = false ∧ e = false) ∨
  (c = true ∧ d = true ∧ a = false ∧ b = false ∧ e = false ∧ f = false)

/-- All 8 boundary 3-cubes of `∂[0,1]^4` attain simultaneous saturation `(Sf = 4, Sh = 8)`. -/
def allCubesSaturated (F : FourCellZ2Flux) : Prop :=
  (∀ x3, isSaturatedZ2Cube (F.p01 false x3) (F.p02 false x3) (F.p12 false x3)
                           (F.p12 true  x3) (F.p01 true  x3) (F.p02 true  x3)) ∧
  (∀ x2, isSaturatedZ2Cube (F.p01 x2 false) (F.p03 false x2) (F.p13 false x2)
                           (F.p13 true  x2) (F.p01 x2 true)  (F.p03 true  x2)) ∧
  (∀ x1, isSaturatedZ2Cube (F.p02 x1 false) (F.p03 x1 false) (F.p23 false x1)
                           (F.p23 true  x1) (F.p02 x1 true)  (F.p03 x1 true)) ∧
  (∀ x0, isSaturatedZ2Cube (F.p12 x0 false) (F.p13 x0 false) (F.p23 x0 false)
                           (F.p23 x0 true)  (F.p12 x0 true)  (F.p13 x0 true))

/-- **Theorem 3(b): Uniqueness of the 3 Turán `K_2 ⊔ K_2` Classes for Simultaneous Saturation:**
    All 8 boundary 3-cubes of `∂[0,1]^4` satisfy `(Sf = 4, Sh = 8)` iff `F` is one of the 3
    Turán `K_2 ⊔ K_2` configurations (`{01,23}`, `{02,13}`, `{03,12}`). -/
theorem z2_4cell_turan_uniqueness (F : FourCellZ2Flux) :
    F.allCubesSaturated ↔
    (F = ofPlaneBits true  false false false false true  ∨
     F = ofPlaneBits false true  false false true  false ∨
     F = ofPlaneBits false false true  true  false false) := by
  constructor
  · intro hs
    have hext : F.allCubesExtremal := by
      rcases hs with ⟨h1, h2, h3, h4⟩
      exact ⟨fun x => Or.inr (h1 x), fun x => Or.inr (h2 x),
             fun x => Or.inr (h3 x), fun x => Or.inr (h4 x)⟩
    have h10 := (z2_4cell_equality_classification F).mp hext
    rcases h10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; have := hs.1 false; simp [ofPlaneBits, isSaturatedZ2Cube] at this
    · exfalso; have := hs.2.2.1 false; simp [ofPlaneBits, isSaturatedZ2Cube] at this
    · exfalso; have := hs.2.1 false; simp [ofPlaneBits, isSaturatedZ2Cube] at this
    · exfalso; have := hs.1 false; simp [ofPlaneBits, isSaturatedZ2Cube] at this
    · exfalso; have := hs.2.1 false; simp [ofPlaneBits, isSaturatedZ2Cube] at this
    · exfalso; have := hs.1 false; simp [ofPlaneBits, isSaturatedZ2Cube] at this
    · exfalso; have := hs.1 false; simp [ofPlaneBits, isSaturatedZ2Cube] at this
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) <;> simp [allCubesSaturated, ofPlaneBits, isSaturatedZ2Cube]

end FourCellZ2Flux

end Envelope5
