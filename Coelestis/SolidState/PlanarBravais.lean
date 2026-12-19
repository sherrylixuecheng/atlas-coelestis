import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.Set.Card
import Mathlib.Tactic
import LeanCondensedMatter.Crystal.PointGroup
import LeanCondensedMatter.Crystal.LatticePointGroup.PlanarReduction

/-!
# SS-10 · The five Bravais lattices in two dimensions

**Theory.** A rank-two lattice `L = ℤ b₁ + ℤ b₂` in a real inner-product space has as holohedry
(lattice point group) the orthogonal maps that send `L` onto itself. In the basis `(b₁, b₂)` such a
map is an integral matrix `(p q; r s)`, with `g b₁ = p b₁ + r b₂` and `g b₂ = q b₁ + s b₂`, that
preserves the Gram matrix `G = (a b; b c)`, `a = ⟪b₁, b₁⟫`, `b = ⟪b₁, b₂⟫`, `c = ⟪b₂, b₂⟫`, i.e.
`Mᵀ G M = G`. For a Lagrange–Gauss reduced basis, `0 < a ≤ c` and `0 ≤ 2b ≤ a` after the sign
choice `b₂ ↦ -b₂`, this group is one of five Bravais types:

| type | reduced Gram data | holohedry | order |
|---|---|---|---|
| oblique | `0 < 2b < a < c` | `{±1}` (C2) | 2 |
| rectangular (primitive) | `b = 0`, `a < c` | `{±1, ±diag(1,-1)}` (D2) | 4 |
| centred rectangular | `2b = a < c`, or `a = c` with `0 < 2b < a` | `{±1, ±(1 1; 0 -1)}`, resp. `{±1, ±(0 1; 1 0)}` (D2) | 4 |
| square | `b = 0`, `a = c` | the 8 signed permutation matrices (D4) | 8 |
| hexagonal | `2b = a = c` | 12 matrices (D6) | 12 |

**Setting.** Integral matrices are written as quadruples `(p, q, r, s) : ℤ × ℤ × ℤ × ℤ` for the
matrix `(p q; r s)` whose columns are the coordinates of `g b₁` and `g b₂`. `holohedry a b c` is the
set of quadruples satisfying the three scalar equations of `Mᵀ G M = G` (`PreservesGram`).

**Results.**
* `preservesGram_of_inner_preserving`, `latticePointGroup_preservesGram`: every element of the
  vendored `latticePointGroup (span ℤ {b₁, b₂})` has integral coordinates in `holohedry` of the
  Gram data; `isometry_eq_of_basis_images`: when `b₁, b₂` span `V` over `ℝ`, the coordinates
  determine the isometry. Hence the lattice point group embeds into `holohedry`.
* `holohedry_entry_bound`: for reduced data every entry of an element of `holohedry` is −1, 0 or 1.
* `holohedry_oblique`, …, `holohedry_hexagonal`: `holohedry a b c` equals the explicit set above
  in each reduced case, with cardinalities 2, 4, 4, 4, 8, 12 (`…_ncard`).
* `planar_bravais_classification`: every reduced datum falls in one of the six cases;
  `holohedry_neg` handles the opposite sign of `b`; `reduced_basis_holohedry_cases` combines this
  with the imported Gauss reduction (SS-08) for every discrete rank-two lattice.
* `rectangular_offDiagonal_even`, `centredRectangular_offDiagonal_odd`,
  `rhombic_offDiagonal_odd`: in the reduced basis, the primitive rectangular holohedry is
  congruent to the identity modulo 2 while both centred forms contain an element with an odd
  off-diagonal entry; this separates the two order-4 types at the level of the reduced basis.

**Proof sketch.** With `2|b| ≤ a ≤ c`, the form satisfies
`a m² + 2b m n + c n² ≥ a (m² + n² − |m n|) + (c − a) n²` and `m² + n² − |m n| ≥ (m² + n²)/2`.
The first column has norm `a`, so its entries are bounded by 1. The determinant identity
`det(Mᵀ G M) = det(M)² det G` with `det G = ac − b² > 0` gives `det M = ±1`; then the second column
(norm `c`) is either `(±1, 0)` with `a = c` or has `s ≠ 0`, and again all entries lie in
`{−1, 0, 1}`. Each case is then a finite check of 81 candidates against linear conditions on
`a, b, c`.

**Not covered.** That every element of `holohedry` is realized by an orthogonal map of the plane
(so equality, not only an embedding, of the lattice point group); the abstract group types C2, D2,
D4, D6 and their conjugacy classes in O(2); invariance of the Bravais type under change of basis
(GL(2, ℤ)-conjugation), in particular that the two reduced centred rectangular forms are the same
type and that the parity invariant is basis independent; three-dimensional lattices (SS-11).

Catalogue id: SS-10.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped InnerProductSpace

/-- The integral matrix `(p q; r s)` preserves the Gram matrix `(a b; b c)`: the scalar form of
`Mᵀ G M = G` (norm of the first column, inner product of the columns, norm of the second). -/
def PreservesGram (a b c : ℝ) (p q r s : ℤ) : Prop :=
  a * (p : ℝ) ^ 2 + 2 * b * ((p : ℝ) * r) + c * (r : ℝ) ^ 2 = a ∧
    a * ((p : ℝ) * q) + b * ((p : ℝ) * s + (r : ℝ) * q) + c * ((r : ℝ) * s) = b ∧
    a * (q : ℝ) ^ 2 + 2 * b * ((q : ℝ) * s) + c * (s : ℝ) ^ 2 = c

/-- The holohedry in Gram coordinates: integral matrices `(p q; r s)`, written `(p, q, r, s)`,
that preserve the Gram matrix `(a b; b c)`. -/
def holohedry (a b c : ℝ) : Set (ℤ × ℤ × ℤ × ℤ) :=
  {g | PreservesGram a b c g.1 g.2.1 g.2.2.1 g.2.2.2}

theorem mem_holohedry {a b c : ℝ} {p q r s : ℤ} :
    (p, q, r, s) ∈ holohedry a b c ↔ PreservesGram a b c p q r s :=
  Iff.rfl

/-- Oblique holohedry `{±1}`. -/
def obliqueHolohedry : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(1, 0, 0, 1), (-1, 0, 0, -1)}

/-- Primitive rectangular holohedry `{±1, ±diag(1, -1)}`. -/
def rectangularHolohedry : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(1, 0, 0, 1), (-1, 0, 0, -1), (1, 0, 0, -1), (-1, 0, 0, 1)}

/-- Centred rectangular holohedry in the reduced form `2b = a < c`: the mirror fixes `b₁` and
sends `b₂ ↦ b₁ - b₂`. -/
def centredRectangularHolohedry : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(1, 0, 0, 1), (-1, 0, 0, -1), (1, 1, 0, -1), (-1, -1, 0, 1)}

/-- Centred rectangular holohedry in the reduced form `a = c`, `0 < 2b < a` (rhombic cell):
the mirror exchanges `b₁` and `b₂`. -/
def rhombicHolohedry : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(1, 0, 0, 1), (-1, 0, 0, -1), (0, 1, 1, 0), (0, -1, -1, 0)}

/-- Square holohedry: the eight signed permutation matrices. -/
def squareHolohedry : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(1, 0, 0, 1), (-1, 0, 0, -1), (1, 0, 0, -1), (-1, 0, 0, 1),
    (0, 1, 1, 0), (0, -1, -1, 0), (0, -1, 1, 0), (0, 1, -1, 0)}

/-- Hexagonal holohedry for `2b = a = c` (basis vectors at 60°): twelve matrices. -/
def hexagonalHolohedry : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(1, 0, 0, 1), (-1, 0, 0, -1), (1, 1, 0, -1), (-1, -1, 0, 1),
    (0, 1, 1, 0), (0, -1, -1, 0), (0, -1, 1, 1), (0, 1, -1, -1),
    (-1, -1, 1, 0), (1, 1, -1, 0), (-1, 0, 1, 1), (1, 0, -1, -1)}

/-- The holohedry is one of the six explicit reduced-basis forms of the five Bravais types. -/
def IsPlanarBravaisHolohedry (H : Set (ℤ × ℤ × ℤ × ℤ)) : Prop :=
  H = ↑obliqueHolohedry ∨ H = ↑rectangularHolohedry ∨ H = ↑centredRectangularHolohedry ∨
    H = ↑rhombicHolohedry ∨ H = ↑squareHolohedry ∨ H = ↑hexagonalHolohedry

section Isometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A map preserving inner products whose values on `b₁, b₂` have integral coordinates
`(p, r)` and `(q, s)` gives an element of the holohedry of the Gram data of `(b₁, b₂)`. -/
theorem preservesGram_of_inner_preserving (f : V → V)
    (hInner : ∀ x y : V, ⟪f x, f y⟫_ℝ = ⟪x, y⟫_ℝ) (b₁ b₂ : V) (p q r s : ℤ) (hImage₁ : f b₁ = (p : ℝ) • b₁ + (r : ℝ) • b₂)
    (hImage₂ : f b₂ = (q : ℝ) • b₁ + (s : ℝ) • b₂) :
    PreservesGram ⟪b₁, b₁⟫_ℝ ⟪b₁, b₂⟫_ℝ ⟪b₂, b₂⟫_ℝ p q r s := by
  have e11 := hInner b₁ b₁
  have e12 := hInner b₁ b₂
  have e22 := hInner b₂ b₂
  rw [hImage₁] at e11 e12
  rw [hImage₂] at e12 e22
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm b₁ b₂] at e11 e12 e22
  refine ⟨?_, ?_, ?_⟩
  · linear_combination e11
  · linear_combination e12
  · linear_combination e22

open LeanCondensedMatter.Crystal in
/-- Every element of the lattice point group of `ℤ b₁ + ℤ b₂` acts on `(b₁, b₂)` by an integral
matrix in the holohedry of the Gram data. -/
theorem latticePointGroup_preservesGram (b₁ b₂ : V) (g : V ≃ₗᵢ[ℝ] V)
    (hg : g ∈ latticePointGroup (Submodule.span ℤ ({b₁, b₂} : Set V))) :
    ∃ p q r s : ℤ, g b₁ = (p : ℝ) • b₁ + (r : ℝ) • b₂ ∧ g b₂ = (q : ℝ) • b₁ + (s : ℝ) • b₂ ∧
      (p, q, r, s) ∈ holohedry ⟪b₁, b₁⟫_ℝ ⟪b₁, b₂⟫_ℝ ⟪b₂, b₂⟫_ℝ := by
  have hb₁ : b₁ ∈ Submodule.span ℤ ({b₁, b₂} : Set V) :=
    Submodule.subset_span (Set.mem_insert b₁ {b₂})
  have hb₂ : b₂ ∈ Submodule.span ℤ ({b₁, b₂} : Set V) :=
    Submodule.subset_span (Set.mem_insert_of_mem b₁ (Set.mem_singleton b₂))
  obtain ⟨p, r, hpr⟩ := Submodule.mem_span_pair.mp ((mem_latticePointGroup.mp hg b₁).mpr hb₁)
  obtain ⟨q, s, hqs⟩ := Submodule.mem_span_pair.mp ((mem_latticePointGroup.mp hg b₂).mpr hb₂)
  have hImage₁ : g b₁ = (p : ℝ) • b₁ + (r : ℝ) • b₂ := by
    rw [← hpr, Int.cast_smul_eq_zsmul ℝ p b₁, Int.cast_smul_eq_zsmul ℝ r b₂]
  have hImage₂ : g b₂ = (q : ℝ) • b₁ + (s : ℝ) • b₂ := by
    rw [← hqs, Int.cast_smul_eq_zsmul ℝ q b₁, Int.cast_smul_eq_zsmul ℝ s b₂]
  exact ⟨p, q, r, s, hImage₁, hImage₂,
    preservesGram_of_inner_preserving g (fun x y => g.inner_map_map x y) b₁ b₂ p q r s
      hImage₁ hImage₂⟩

/-- If `b₁, b₂` span `V` over `ℝ`, an isometry is determined by the images of `b₁, b₂`; so the
lattice point group embeds into the holohedry. -/
theorem isometry_eq_of_basis_images (b₁ b₂ : V)
    (hSpan : Submodule.span ℝ ({b₁, b₂} : Set V) = ⊤) (g g' : V ≃ₗᵢ[ℝ] V)
    (hImage₁ : g b₁ = g' b₁) (hImage₂ : g b₂ = g' b₂) : g = g' := by
  have hLin : g.toLinearEquiv.toLinearMap = g'.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext_on hSpan
    rintro x (rfl | rfl)
    · exact hImage₁
    · exact hImage₂
  apply LinearIsometryEquiv.ext
  intro x
  exact LinearMap.congr_fun hLin x

end Isometry

/-- The Gauss-reduction lower bound for the quadratic form `a x² + 2b x y + c y²`. -/
theorem gram_lower_bound (a b c x y : ℝ) (hRed : 2 * |b| ≤ a) (hOrder : a ≤ c) :
    a * (x ^ 2 + y ^ 2 - |x * y|) + (c - a) * y ^ 2 ≤ a * x ^ 2 + 2 * b * (x * y) + c * y ^ 2 := by
  have hAbs : |2 * b * (x * y)| = 2 * |b| * |x * y| := by
    rw [abs_mul (2 * b) (x * y), abs_mul (2 : ℝ) b, abs_two]
  have hNeg := neg_abs_le (2 * b * (x * y))
  have hMul := mul_le_mul_of_nonneg_right hRed (abs_nonneg (x * y))
  linarith

private theorem int_eq_of_sq_le_two {m : ℤ} (hSq : m ^ 2 ≤ 2) : m = -1 ∨ m = 0 ∨ m = 1 := by
  have hUp : m ≤ 1 := by
    by_contra hc
    have h2 : 2 ≤ m := by omega
    have h4 : 2 * 2 ≤ m * m := mul_le_mul h2 h2 (by norm_num) (by omega)
    nlinarith
  have hLow : -1 ≤ m := by
    by_contra hc
    have h2 : 2 ≤ -m := by omega
    have h4 : 2 * 2 ≤ -m * -m := mul_le_mul h2 h2 (by norm_num) (by omega)
    nlinarith
  omega

private theorem sq_sum_le_two_of_reduced {a x y : ℝ} (ha : 0 < a)
    (hBound : a * (x ^ 2 + y ^ 2 - |x * y|) ≤ a * 1) : x ^ 2 + y ^ 2 ≤ 2 := by
  have hX : x ^ 2 + y ^ 2 - |x * y| ≤ 1 := le_of_mul_le_mul_left hBound ha
  linarith [two_mul_le_add_sq |x| |y|, sq_abs x, sq_abs y, abs_mul x y]

/-- For reduced Gram data every entry of an element of the holohedry is −1, 0 or 1. -/
theorem holohedry_entry_bound {a b c : ℝ} {p q r s : ℤ} (ha : 0 < a) (hRed : 2 * |b| ≤ a)
    (hOrder : a ≤ c) (hMem : PreservesGram a b c p q r s) :
    (p = -1 ∨ p = 0 ∨ p = 1) ∧ (q = -1 ∨ q = 0 ∨ q = 1) ∧ (r = -1 ∨ r = 0 ∨ r = 1) ∧
      (s = -1 ∨ s = 0 ∨ s = 1) := by
  obtain ⟨h1, h2, h3⟩ := hMem
  -- first column: norm `a`
  have hLow₁ := gram_lower_bound a b c (p : ℝ) (r : ℝ) hRed hOrder
  have hCR : (0 : ℝ) ≤ (c - a) * (r : ℝ) ^ 2 := mul_nonneg (sub_nonneg.mpr hOrder) (sq_nonneg _)
  have hPR : (p : ℝ) ^ 2 + (r : ℝ) ^ 2 ≤ 2 :=
    sq_sum_le_two_of_reduced ha (by linarith)
  have hPRZ : p ^ 2 + r ^ 2 ≤ 2 := by exact_mod_cast hPR
  -- determinant: det(Mᵀ G M) = det(M)² det G
  have hDetG : 0 < a * c - b ^ 2 := by
    have hb2 : 4 * b ^ 2 ≤ a ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hRed) (abs_nonneg b),
        mul_nonneg (sub_nonneg.mpr hRed) (sub_nonneg.mpr hRed), sq_abs b]
    nlinarith [mul_le_mul_of_nonneg_left hOrder ha.le, mul_pos ha ha]
  have hDetR : ((p * s - q * r : ℤ) : ℝ) ^ 2 * (a * c - b ^ 2) = 1 * (a * c - b ^ 2) := by
    push_cast
    linear_combination (a * (q : ℝ) ^ 2 + 2 * b * ((q : ℝ) * s) + c * (s : ℝ) ^ 2) * h1 +
      a * h3 - (a * ((p : ℝ) * q) + b * ((p : ℝ) * s + (r : ℝ) * q) + c * ((r : ℝ) * s) + b) * h2
  have hDetZ : (p * s - q * r) ^ 2 = 1 := by
    have hSq : ((p * s - q * r : ℤ) : ℝ) ^ 2 = 1 := mul_right_cancel₀ hDetG.ne' hDetR
    exact_mod_cast hSq
  -- second column: norm `c`
  have hQS : q ^ 2 ≤ 2 ∧ s ^ 2 ≤ 2 := by
    rcases eq_or_ne s 0 with hs | hs
    · subst hs
      have hQR : (q * r) ^ 2 = 1 := by linear_combination hDetZ
      have hr : r ≠ 0 := by
        rintro rfl
        norm_num at hQR
      have hr1 : 1 ≤ r ^ 2 := by
        have := sq_pos_of_ne_zero hr
        omega
      have hq1 : q ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hr1)]
      exact ⟨by linarith, by norm_num⟩
    · have hs1Z : (1 : ℤ) ≤ s ^ 2 := by
        have := sq_pos_of_ne_zero hs
        omega
      have hs1 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hs1Z
      have hLow₂ := gram_lower_bound a b c (q : ℝ) (s : ℝ) hRed hOrder
      have hCS : (c - a) * 1 ≤ (c - a) * (s : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hs1 (sub_nonneg.mpr hOrder)
      have hQSR : (q : ℝ) ^ 2 + (s : ℝ) ^ 2 ≤ 2 :=
        sq_sum_le_two_of_reduced ha (by linarith)
      have hQSZ : q ^ 2 + s ^ 2 ≤ 2 := by exact_mod_cast hQSR
      exact ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg q]⟩
  exact ⟨int_eq_of_sq_le_two (by nlinarith [sq_nonneg r]), int_eq_of_sq_le_two hQS.1,
    int_eq_of_sq_le_two (by nlinarith [sq_nonneg p]), int_eq_of_sq_le_two hQS.2⟩

/-- Changing the sign of `b₂` conjugates the holohedry by `diag(1, -1)`. -/
theorem holohedry_neg {a b c : ℝ} {p q r s : ℤ} :
    (p, q, r, s) ∈ holohedry a (-b) c ↔ (p, -q, -r, s) ∈ holohedry a b c := by
  simp only [mem_holohedry, PreservesGram]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Oblique lattice: `0 < 2b < a < c` gives holohedry `{±1}`. -/
theorem holohedry_oblique {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hRed : 2 * b < a)
    (hOrder : a < c) : holohedry a b c = ↑obliqueHolohedry := by
  have hAbs : 2 * |b| ≤ a := by rw [abs_of_pos hb]; linarith
  ext ⟨p, q, r, s⟩
  rw [mem_holohedry, Finset.mem_coe]
  constructor
  · intro hMem
    obtain ⟨hp, hq, hr, hs⟩ := holohedry_entry_bound ha hAbs hOrder.le hMem
    obtain ⟨h1, h2, h3⟩ := hMem
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
      first
      | decide
      | (exfalso; push_cast at h1 h2 h3 <;> linarith)
  · intro hMem
    simp only [obliqueHolohedry, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      (unfold PreservesGram; refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> linarith)

/-- Primitive rectangular lattice: `b = 0`, `a < c` gives holohedry `{±1, ±diag(1, -1)}`. -/
theorem holohedry_rectangular {a b c : ℝ} (ha : 0 < a) (hb : b = 0) (hOrder : a < c) :
    holohedry a b c = ↑rectangularHolohedry := by
  have hAbs : 2 * |b| ≤ a := by rw [hb, abs_zero]; linarith
  ext ⟨p, q, r, s⟩
  rw [mem_holohedry, Finset.mem_coe]
  constructor
  · intro hMem
    obtain ⟨hp, hq, hr, hs⟩ := holohedry_entry_bound ha hAbs hOrder.le hMem
    obtain ⟨h1, h2, h3⟩ := hMem
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
      first
      | decide
      | (exfalso; push_cast at h1 h2 h3 <;> linarith)
  · intro hMem
    simp only [rectangularHolohedry, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ <;>
      (unfold PreservesGram; refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> linarith)

/-- Centred rectangular lattice, reduced form `2b = a < c`: holohedry `{±1, ±(1 1; 0 -1)}`. -/
theorem holohedry_centredRectangular {a b c : ℝ} (ha : 0 < a) (hRed : 2 * b = a)
    (hOrder : a < c) : holohedry a b c = ↑centredRectangularHolohedry := by
  have hAbs : 2 * |b| ≤ a := by rw [abs_of_pos (by linarith : (0 : ℝ) < b)]; linarith
  ext ⟨p, q, r, s⟩
  rw [mem_holohedry, Finset.mem_coe]
  constructor
  · intro hMem
    obtain ⟨hp, hq, hr, hs⟩ := holohedry_entry_bound ha hAbs hOrder.le hMem
    obtain ⟨h1, h2, h3⟩ := hMem
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
      first
      | decide
      | (exfalso; push_cast at h1 h2 h3 <;> linarith)
  · intro hMem
    simp only [centredRectangularHolohedry, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ <;>
      (unfold PreservesGram; refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> linarith)

/-- Centred rectangular lattice, reduced form `a = c`, `0 < 2b < a` (rhombic cell):
holohedry `{±1, ±(0 1; 1 0)}`. -/
theorem holohedry_rhombic {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hRed : 2 * b < a)
    (hOrder : a = c) : holohedry a b c = ↑rhombicHolohedry := by
  have hAbs : 2 * |b| ≤ a := by rw [abs_of_pos hb]; linarith
  ext ⟨p, q, r, s⟩
  rw [mem_holohedry, Finset.mem_coe]
  constructor
  · intro hMem
    obtain ⟨hp, hq, hr, hs⟩ := holohedry_entry_bound ha hAbs hOrder.le hMem
    obtain ⟨h1, h2, h3⟩ := hMem
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
      first
      | decide
      | (exfalso; push_cast at h1 h2 h3 <;> linarith)
  · intro hMem
    simp only [rhombicHolohedry, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ <;>
      (unfold PreservesGram; refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> linarith)

/-- Square lattice: `b = 0`, `a = c` gives the eight signed permutation matrices. -/
theorem holohedry_square {a b c : ℝ} (ha : 0 < a) (hb : b = 0) (hOrder : a = c) :
    holohedry a b c = ↑squareHolohedry := by
  have hAbs : 2 * |b| ≤ a := by rw [hb, abs_zero]; linarith
  ext ⟨p, q, r, s⟩
  rw [mem_holohedry, Finset.mem_coe]
  constructor
  · intro hMem
    obtain ⟨hp, hq, hr, hs⟩ := holohedry_entry_bound ha hAbs hOrder.le hMem
    obtain ⟨h1, h2, h3⟩ := hMem
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
      first
      | decide
      | (exfalso; push_cast at h1 h2 h3 <;> linarith)
  · intro hMem
    simp only [squareHolohedry, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      (unfold PreservesGram; refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> linarith)

/-- Hexagonal lattice: `2b = a = c` gives a holohedry of twelve matrices. -/
theorem holohedry_hexagonal {a b c : ℝ} (ha : 0 < a) (hRed : 2 * b = a) (hOrder : a = c) :
    holohedry a b c = ↑hexagonalHolohedry := by
  have hAbs : 2 * |b| ≤ a := by rw [abs_of_pos (by linarith : (0 : ℝ) < b)]; linarith
  ext ⟨p, q, r, s⟩
  rw [mem_holohedry, Finset.mem_coe]
  constructor
  · intro hMem
    obtain ⟨hp, hq, hr, hs⟩ := holohedry_entry_bound ha hAbs hOrder.le hMem
    obtain ⟨h1, h2, h3⟩ := hMem
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
      first
      | decide
      | (exfalso; push_cast at h1 h2 h3 <;> linarith)
  · intro hMem
    simp only [hexagonalHolohedry, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      (unfold PreservesGram; refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> linarith)

theorem obliqueHolohedry_card : obliqueHolohedry.card = 2 := by decide

theorem rectangularHolohedry_card : rectangularHolohedry.card = 4 := by decide

theorem centredRectangularHolohedry_card : centredRectangularHolohedry.card = 4 := by decide

theorem rhombicHolohedry_card : rhombicHolohedry.card = 4 := by decide

theorem squareHolohedry_card : squareHolohedry.card = 8 := by decide

theorem hexagonalHolohedry_card : hexagonalHolohedry.card = 12 := by decide

/-- The oblique holohedry has order 2. -/
theorem holohedry_oblique_ncard {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hRed : 2 * b < a)
    (hOrder : a < c) : (holohedry a b c).ncard = 2 := by
  rw [holohedry_oblique ha hb hRed hOrder, Set.ncard_coe_finset, obliqueHolohedry_card]

/-- The primitive rectangular holohedry has order 4. -/
theorem holohedry_rectangular_ncard {a b c : ℝ} (ha : 0 < a) (hb : b = 0) (hOrder : a < c) :
    (holohedry a b c).ncard = 4 := by
  rw [holohedry_rectangular ha hb hOrder, Set.ncard_coe_finset, rectangularHolohedry_card]

/-- The centred rectangular holohedry (reduced form `2b = a < c`) has order 4. -/
theorem holohedry_centredRectangular_ncard {a b c : ℝ} (ha : 0 < a) (hRed : 2 * b = a)
    (hOrder : a < c) : (holohedry a b c).ncard = 4 := by
  rw [holohedry_centredRectangular ha hRed hOrder, Set.ncard_coe_finset,
    centredRectangularHolohedry_card]

/-- The centred rectangular holohedry (reduced form `a = c`, `0 < 2b < a`) has order 4. -/
theorem holohedry_rhombic_ncard {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hRed : 2 * b < a)
    (hOrder : a = c) : (holohedry a b c).ncard = 4 := by
  rw [holohedry_rhombic ha hb hRed hOrder, Set.ncard_coe_finset, rhombicHolohedry_card]

/-- The square holohedry has order 8. -/
theorem holohedry_square_ncard {a b c : ℝ} (ha : 0 < a) (hb : b = 0) (hOrder : a = c) :
    (holohedry a b c).ncard = 8 := by
  rw [holohedry_square ha hb hOrder, Set.ncard_coe_finset, squareHolohedry_card]

/-- The hexagonal holohedry has order 12. -/
theorem holohedry_hexagonal_ncard {a b c : ℝ} (ha : 0 < a) (hRed : 2 * b = a) (hOrder : a = c) :
    (holohedry a b c).ncard = 12 := by
  rw [holohedry_hexagonal ha hRed hOrder, Set.ncard_coe_finset, hexagonalHolohedry_card]

/-- In the reduced basis every element of the primitive rectangular holohedry has even
off-diagonal entries (it is congruent to the identity modulo 2). -/
theorem rectangular_offDiagonal_even :
    ∀ g ∈ rectangularHolohedry, g.2.1 % 2 = 0 ∧ g.2.2.1 % 2 = 0 := by
  decide

/-- The centred rectangular holohedry (form `2b = a < c`) contains a mirror with an odd
off-diagonal entry. -/
theorem centredRectangular_offDiagonal_odd :
    ∃ g ∈ centredRectangularHolohedry, g.2.1 % 2 = 1 := by
  decide

/-- The centred rectangular holohedry (form `a = c`) contains a mirror with an odd
off-diagonal entry. -/
theorem rhombic_offDiagonal_odd : ∃ g ∈ rhombicHolohedry, g.2.1 % 2 = 1 := by
  decide

/-- Every reduced Gram datum `0 < a ≤ c`, `0 ≤ 2b ≤ a` falls in exactly one of the six cases,
so its holohedry is one of the five Bravais types (centred rectangular in two reduced forms). -/
theorem planar_bravais_classification {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hRed : 2 * b ≤ a)
    (hOrder : a ≤ c) : IsPlanarBravaisHolohedry (holohedry a b c) := by
  unfold IsPlanarBravaisHolohedry
  rcases hb.lt_or_eq with hb | hb <;> rcases hRed.lt_or_eq with hRed | hRed <;>
    rcases hOrder.lt_or_eq with hOrder | hOrder
  · exact Or.inl (holohedry_oblique ha hb hRed hOrder)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (holohedry_rhombic ha hb hRed hOrder))))
  · exact Or.inr (Or.inr (Or.inl (holohedry_centredRectangular ha hRed hOrder)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (holohedry_hexagonal ha hRed hOrder)))))
  · exact Or.inr (Or.inl (holohedry_rectangular ha hb.symm hOrder))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (holohedry_square ha hb.symm hOrder)))))
  · exfalso
    linarith
  · exfalso
    linarith

/-- Every discrete rank-two lattice has a Gauss-reduced basis (SS-08) whose Gram data, after the
sign choice `b = |⟪b₁, b₂⟫|`, has one of the five Bravais holohedries. -/
theorem reduced_basis_holohedry_cases {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L]
    (e : Module.Basis (Fin 2) ℤ L) :
    ∃ d : Module.Basis (Fin 2) ℤ L,
      0 < ⟪((d 0 : L) : V), ((d 0 : L) : V)⟫_ℝ ∧
      ⟪((d 0 : L) : V), ((d 0 : L) : V)⟫_ℝ ≤ ⟪((d 1 : L) : V), ((d 1 : L) : V)⟫_ℝ ∧
      2 * |⟪((d 0 : L) : V), ((d 1 : L) : V)⟫_ℝ| ≤ ⟪((d 0 : L) : V), ((d 0 : L) : V)⟫_ℝ ∧
      IsPlanarBravaisHolohedry (holohedry ⟪((d 0 : L) : V), ((d 0 : L) : V)⟫_ℝ
        (|⟪((d 0 : L) : V), ((d 1 : L) : V)⟫_ℝ|) ⟪((d 1 : L) : V), ((d 1 : L) : V)⟫_ℝ) := by
  obtain ⟨d, hOrder, hRed⟩ :=
    LeanCondensedMatter.Crystal.latticePointGroup.exists_gauss_reduced_basis L e
  have hOrder' : ⟪((d 0 : L) : V), ((d 0 : L) : V)⟫_ℝ ≤
      ⟪((d 1 : L) : V), ((d 1 : L) : V)⟫_ℝ := hOrder
  have hRed' : 2 * |⟪((d 0 : L) : V), ((d 1 : L) : V)⟫_ℝ| ≤
      ⟪((d 0 : L) : V), ((d 0 : L) : V)⟫_ℝ := hRed
  have hPos : 0 < ⟪((d 0 : L) : V), ((d 0 : L) : V)⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    have hNonzero : ((d 0 : L) : V) ≠ 0 := Subtype.coe_ne_coe.mpr (d.ne_zero 0)
    exact sq_pos_of_pos (norm_pos_iff.mpr hNonzero)
  exact ⟨d, hPos, hOrder', hRed',
    planar_bravais_classification hPos (abs_nonneg _) hRed' hOrder'⟩

end Coelestis.SolidState
