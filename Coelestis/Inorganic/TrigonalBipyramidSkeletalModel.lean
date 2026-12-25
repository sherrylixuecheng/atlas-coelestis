import Coelestis.Inorganic.OctahedralSkeletalModel
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Polyhedral skeletal electron pair (Wade–Mingos) rules: trigonal bipyramid (IC-09)

**The empirical rule.** Wade (1971) and Mingos (1972): a closo cage with `n` vertices has
`n + 1` skeletal electron pairs; for the trigonal bipyramid (`n = 5`), `B₅H₅²⁻` and
`1,5-C₂B₃H₅` have `6` pairs. The structural rule itself is empirical and is not formalized.

**What is formalized (theoretical model).** The geometric Slater–Koster Hückel model of
`OctahedralSkeletalModel`, written here for an arbitrary cage (`skEntry`, `cageMatrix`) and
applied to the trigonal bipyramid with apices `±e_z` and equatorial vertices
`(1, 0, 0)`, `(-1/2, ±√3/2, 0)` on the unit sphere. Each vertex carries one inward radial
hybrid and two orthonormal tangential `p` orbitals. The nine edges of the bipyramid (six
apex–equator, three equator–equator) couple their end vertices: radial–radial `βr`,
radial–tangential `γ` times the cosine between the two directions, tangential–tangential
`ppσ = σ` and `ppπ = π` along the unit edge vector. The two apices do not interact; all
on-site energies equal the common Coulomb integral (zero). A level is bonding when its energy
is negative. Coordinates and orbital directions lie in `ℚ(√3)` (`QSqrt3`, embedded into `ℝ`
by `√3 ↦ Real.sqrt 3`).

Derived (`trigonalBipyramid_six_bonding`): for every `βr < 0`, `π < 0`, `γ ≠ 0` and
`0 ≤ σ ≤ -9π` (an open-interior, nonempty region containing the usual `ppσ > 0 > ppπ` with
`σ / |π|` of order two to four) the 15 × 15 Hamiltonian has exactly `6 = n + 1` bonding levels.
The proof exhibits an explicit `D₃ₕ`-adapted basis over `ℚ(√3)` with an explicit left inverse;
the identities `H P = P D` are checked exactly in `ℚ(√3)` for each of the four parameters by
kernel evaluation (`decide +kernel`) and transported to `ℝ`. The blocks are: `a₁'` (2 × 2,
determinant `-6βr²`, one bonding level), `a₂'` (level `(σ - 3π)/2 > 0`), two `e'` 3 × 3
radial–tangential blocks (determinant `3βrπ² + 3(9π + σ)γ²/4 < 0` and principal-minor sum
`-21γ²/4 - 3π² - βr(3π - σ)/4 < 0`, one bonding level each), `a₂''` (2 × 2, determinant `-6γ²`,
one bonding level) and two `e''` 2 × 2 blocks (determinant `-3(π - σ)²/4`, one bonding level
each).

General tools proved here: the Slater–Koster cage matrix and its symmetry, transport of the
matrix elements along a field homomorphism, and the count of bonding levels of a 3 × 3 block
with real spectrum, negative determinant and negative principal-minor sum.

Not covered: the parameter region is sufficient and not shown to be necessary (numerically the
count `6` fails for some `σ < 0`); other bipyramid heights; unequal on-site energies,
non-nearest-neighbour couplings, overlap; and the structural prediction of cage shape.

Catalogue id: IC-09. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open Matrix Polynomial QuadraticAlgebra

/-! ### The general Slater–Koster cage model -/

/-- Dot product of 3-vectors over a commutative ring. -/
def dotF {F : Type*} [CommRing F] (u v : Fin 3 → F) : F := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Slater–Koster-type Hückel matrix element between orbital `a` (direction `m`) at the vertex
`p` and orbital `b` (direction `n`) at the vertex `q`. Index `0` is the radial hybrid and `1, 2`
are tangential `p` orbitals. Radial–radial: `βr`. Radial–tangential: `γ` times the cosine
`m · n` of the two unit directions. Tangential–tangential: `σ` times the product of the
projections on the unit edge vector plus `π` times the perpendicular remainder (`ppσ`, `ppπ`).
Energies are measured from the common on-site energy. -/
def skEntry {F : Type*} [Field F] (βr σ π γ : F) (p q m n : Fin 3 → F) (a b : Fin 3) : F :=
  if a = 0 ∧ b = 0 then βr
  else if a = 0 ∨ b = 0 then γ * dotF m n
  else
    σ * (dotF m (q - p) * dotF n (q - p) / dotF (q - p) (q - p)) +
      π * (dotF m n - dotF m (q - p) * dotF n (q - p) / dotF (q - p) (q - p))

/-- Skeletal Hückel matrix of a cage with `k` vertices at `pos`, orbital directions `orb`
(orbital `0` radial, `1, 2` tangential) and edges `adj`: only vertices joined by an edge
interact. -/
def cageMatrix {F : Type*} [Field F] {k : ℕ} (adj : Fin k → Fin k → Bool)
    (pos : Fin k → Fin 3 → F) (orb : Fin k → Fin 3 → Fin 3 → F) (βr σ π γ : F) :
    Matrix (Fin k × Fin 3) (Fin k × Fin 3) F :=
  Matrix.of fun x y => if adj x.1 y.1 then
    skEntry βr σ π γ (pos x.1) (pos y.1) (orb x.1 x.2) (orb y.1 y.2) x.2 y.2 else 0

theorem dotF_comm {F : Type*} [CommRing F] (u v : Fin 3 → F) : dotF u v = dotF v u := by
  unfold dotF; ring

/-- The Slater–Koster element is symmetric under exchange of the two orbitals. -/
theorem skEntry_swap {F : Type*} [Field F] (βr σ π γ : F) (p q m n : Fin 3 → F) (a b : Fin 3) :
    skEntry βr σ π γ p q m n a b = skEntry βr σ π γ q p n m b a := by
  have hNeg : ∀ u : Fin 3 → F, dotF u (p - q) = -dotF u (q - p) := by
    intro u; simp only [dotF, Pi.sub_apply]; ring
  have hLen : dotF (p - q) (p - q) = dotF (q - p) (q - p) := by
    simp only [dotF, Pi.sub_apply]; ring
  unfold skEntry
  rw [hNeg m, hNeg n, hLen, dotF_comm n m]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  ring

/-- A cage matrix with symmetric edges is real symmetric. -/
theorem cageMatrix_isHermitian {k : ℕ} (adj : Fin k → Fin k → Bool)
    (hAdj : ∀ i j, adj i j = adj j i) (pos : Fin k → Fin 3 → ℝ)
    (orb : Fin k → Fin 3 → Fin 3 → ℝ) (βr σ π γ : ℝ) :
    (cageMatrix adj pos orb βr σ π γ).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, star_trivial, cageMatrix, of_apply, hAdj y.1 x.1]
  split_ifs
  · exact (skEntry_swap _ _ _ _ _ _ _ _ _ _).symm
  · rfl

private lemma skEntry_map {F G : Type*} [Field F] [Field G] (f : F →+* G) (βr σ π γ : F)
    (p q m n : Fin 3 → F) (a b : Fin 3) :
    f (skEntry βr σ π γ p q m n a b) =
      skEntry (f βr) (f σ) (f π) (f γ) (f ∘ p) (f ∘ q) (f ∘ m) (f ∘ n) a b := by
  unfold skEntry dotF
  split_ifs <;> simp [map_add, map_mul, map_sub, map_div₀]

private lemma skEntry_linear {F : Type*} [Field F] (βr σ π γ : F) (p q m n : Fin 3 → F)
    (a b : Fin 3) :
    skEntry βr σ π γ p q m n a b = βr * skEntry 1 0 0 0 p q m n a b +
      σ * skEntry 0 1 0 0 p q m n a b + π * skEntry 0 0 1 0 p q m n a b +
      γ * skEntry 0 0 0 1 p q m n a b := by
  unfold skEntry
  split_ifs <;> ring

/-- A real cage matrix whose geometry is the image of geometry over a field `F` is a linear
combination of the images of the four parameter-free coefficient matrices. -/
theorem cageMatrix_map_decomp {F : Type*} [Field F] (f : F →+* ℝ) {k : ℕ}
    (adj : Fin k → Fin k → Bool) (pos : Fin k → Fin 3 → F) (orb : Fin k → Fin 3 → Fin 3 → F)
    (βr σ π γ : ℝ) :
    cageMatrix adj (fun i c => f (pos i c)) (fun i a c => f (orb i a c)) βr σ π γ =
      βr • (cageMatrix adj pos orb 1 0 0 0).map f + σ • (cageMatrix adj pos orb 0 1 0 0).map f +
        π • (cageMatrix adj pos orb 0 0 1 0).map f +
        γ • (cageMatrix adj pos orb 0 0 0 1).map f := by
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, cageMatrix, Matrix.of_apply,
    smul_eq_mul]
  split_ifs
  · rw [skEntry_linear βr]
    simp only [skEntry_map, map_one, map_zero]
    rfl
  · simp

/-- Transport of a block decomposition from a field `F` to `ℝ`, for matrices that are linear
combinations of four parameter-free coefficient matrices. -/
theorem intertwine_map {F : Type*} [Field F] (f : F →+* ℝ) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (T₁ T₂ T₃ T₄ : Matrix ι ι F) (P : Matrix ι κ F) (D₁ D₂ D₃ D₄ : Matrix κ κ F)
    (h₁ : T₁ * P = P * D₁) (h₂ : T₂ * P = P * D₂) (h₃ : T₃ * P = P * D₃) (h₄ : T₄ * P = P * D₄)
    (w₁ w₂ w₃ w₄ : ℝ) :
    (w₁ • T₁.map f + w₂ • T₂.map f + w₃ • T₃.map f + w₄ • T₄.map f) * P.map f =
      P.map f * (w₁ • D₁.map f + w₂ • D₂.map f + w₃ • D₃.map f + w₄ • D₄.map f) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.map_mul, h₁, h₂, h₃, h₄]

/-! ### Counting bonding levels of a 3 × 3 block -/

/-- Sum of the three principal 2 × 2 minors of a 3 × 3 matrix. -/
def principalMinorSum3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0 + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
    (A 1 1 * A 2 2 - A 1 2 * A 2 1)

private lemma charpoly_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.charpoly = X ^ 3 - C A.trace * X ^ 2 + C (principalMinorSum3 A) * X - C A.det := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [charmatrix_apply, Matrix.diagonal_apply, Matrix.trace, Fin.sum_univ_succ,
    principalMinorSum3, Matrix.diag_apply]
  simp
  ring

private lemma count_one_of_prod_neg {a b c : ℝ} (hProd : a * b * c < 0)
    (hPair : a * b + a * c + b * c < 0) :
    ({a, b, c} : Multiset ℝ).countP (· < 0) = 1 := by
  have hList : ({a, b, c} : Multiset ℝ) = a ::ₘ b ::ₘ c ::ₘ 0 := rfl
  rw [hList]
  rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_zero]
  rcases lt_or_ge a 0 with ha | ha <;> rcases lt_or_ge b 0 with hb | hb <;>
    rcases lt_or_ge c 0 with hc | hc <;>
    simp only [ha, hb, hc, not_lt_of_ge, ↓reduceIte] <;>
    first
    | nlinarith [mul_pos_of_neg_of_neg ha hb, mul_pos_of_neg_of_neg ha hc,
        mul_pos_of_neg_of_neg hb hc]
    | nlinarith [mul_pos_of_neg_of_neg ha hb]
    | nlinarith [mul_pos_of_neg_of_neg ha hc]
    | nlinarith [mul_pos_of_neg_of_neg hb hc]
    | nlinarith [mul_nonneg ha hb]

/-- A 3 × 3 block with real spectrum, negative determinant and negative sum of principal
2 × 2 minors has exactly one bonding level. -/
theorem bondingCount_three_of_det_neg_minorSum_neg (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : A.charpoly.Splits) (hDet : A.det < 0) (hMinor : principalMinorSum3 A < 0) :
    bondingCount A = 1 := by
  have hDeg : A.charpoly.natDegree = 3 := by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hCard : Multiset.card A.charpoly.roots = 3 := by
    rw [splits_iff_card_roots.mp hS, hDeg]
  obtain ⟨a, b, c, hRoots⟩ := Multiset.card_eq_three.mp hCard
  have hProd := prod_multiset_X_sub_C_of_monic_of_roots_card_eq A.charpoly_monic
    (by rw [hCard, hDeg])
  rw [hRoots] at hProd
  have hPoly : A.charpoly = X ^ 3 - C (a + b + c) * X ^ 2 + C (a * b + a * c + b * c) * X -
      C (a * b * c) := by
    rw [← hProd]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton, map_add, map_mul]
    ring
  have hEq := (charpoly_fin_three A).symm.trans hPoly
  have hC1 := congrArg (fun p : ℝ[X] => p.coeff 1) hEq
  have hC0 := congrArg (fun p : ℝ[X] => p.coeff 0) hEq
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hC1 hC0
  norm_num at hC1 hC0
  unfold bondingCount
  rw [hRoots]
  exact count_one_of_prod_neg (by linarith) (by linarith)

/-! ### The trigonal bipyramid -/

/-- The quadratic field `ℚ(√3)`, with `ω² = 3`. -/
abbrev QSqrt3 := QuadraticAlgebra ℚ 3 0

instance instFactNotIsSquareThree : Fact (¬ IsSquare (3 : ℚ)) := ⟨by norm_num⟩

/-- The real embedding of `ℚ(√3)`, sending `ω` to `Real.sqrt 3`. -/
noncomputable def sqrt3Hom : QSqrt3 →+* ℝ :=
  (QuadraticAlgebra.lift ⟨Real.sqrt 3, by
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; simp⟩).toRingHom

theorem sqrt3Hom_apply (z : QSqrt3) : sqrt3Hom z = z.re + z.im * Real.sqrt 3 := by
  simp [sqrt3Hom, Rat.smul_def]

/-- Edges of the trigonal bipyramid: every pair of distinct vertices except the two apices
`0, 1`. -/
def tbpAdj (i j : Fin 5) : Bool := i ≠ j && !(i.val < 2 && j.val < 2)

/-- Vertex positions over `ℚ(√3)`: apices `±e_z`, equatorial `(1, 0, 0)`, `(-1/2, ±√3/2, 0)`. -/
def tbpPosQ : Fin 5 → Fin 3 → QSqrt3 :=
  ![![0, 0, 1], ![0, 0, -1], ![1, 0, 0], ![-1/2, ω/2, 0], ![-1/2, -ω/2, 0]]

/-- Orbital directions over `ℚ(√3)`: the inward radial direction, then two orthonormal tangential
directions (`e_x, e_y` at the apices; `e_z` and the horizontal tangent at the equator). -/
def tbpOrbQ : Fin 5 → Fin 3 → Fin 3 → QSqrt3 :=
  ![![![0, 0, -1], ![1, 0, 0], ![0, 1, 0]],
    ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]],
    ![![-1, 0, 0], ![0, 0, 1], ![0, 1, 0]],
    ![![1/2, -ω/2, 0], ![0, 0, 1], ![-ω/2, -1/2, 0]],
    ![![1/2, ω/2, 0], ![0, 0, 1], ![ω/2, -1/2, 0]]]

/-- Real vertex positions of the trigonal bipyramid. -/
noncomputable def tbpPos (i : Fin 5) (c : Fin 3) : ℝ := sqrt3Hom (tbpPosQ i c)

/-- Real orbital directions of the trigonal bipyramid. -/
noncomputable def tbpOrb (i : Fin 5) (a c : Fin 3) : ℝ := sqrt3Hom (tbpOrbQ i a c)

/-- Geometric skeletal Hückel Hamiltonian of a trigonal-bipyramidal `B₅` cage: 15 orbitals
indexed by (vertex, orbital). -/
noncomputable def trigonalBipyramidHamiltonian (βr σ π γ : ℝ) :
    Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 3) ℝ :=
  cageMatrix tbpAdj tbpPos tbpOrb βr σ π γ

theorem tbpAdj_symm (i j : Fin 5) : tbpAdj i j = tbpAdj j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The trigonal-bipyramid skeletal Hamiltonian is real symmetric. -/
theorem trigonalBipyramid_isHermitian (βr σ π γ : ℝ) :
    (trigonalBipyramidHamiltonian βr σ π γ).IsHermitian :=
  cageMatrix_isHermitian _ tbpAdj_symm _ _ _ _ _ _

private abbrev TbpBlocks := Fin 2 ⊕ (Fin 1 ⊕ (Fin 3 ⊕ (Fin 3 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)))))

private instance tbpDecEq : DecidableEq TbpBlocks := fun a b => instDecidableEqSum a b

/-- Columns of the `D₃ₕ`-adapted basis: `a₁'` (2), `a₂'` (1), `e'` (3 + 3), `a₂''` (2),
`e''` (2 + 2). -/
private def tbpCols : Fin 15 → Fin 5 → Fin 3 → QSqrt3 :=
  ![![![1, 0, 0], ![1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![1, 0, 0], ![1, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1]],
    ![![0, 1, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![2, 0, 0], ![-1, 0, 0], ![-1, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, ω], ![0, 0, -ω]],
    ![![0, 0, 1], ![0, 0, 1], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![ω, 0, 0], ![-ω, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, -2], ![0, 0, 1], ![0, 0, 1]],
    ![![1, 0, 0], ![-1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 1, 0]],
    ![![0, 1, 0], ![0, -1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 2, 0], ![0, -1, 0], ![0, -1, 0]],
    ![![0, 0, 1], ![0, 0, -1], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, ω, 0], ![0, -ω, 0]]]

/-- Squared norms of the basis columns. -/
private def tbpNorms : Fin 15 → QSqrt3 := ![2, 3, 3, 2, 6, 6, 2, 6, 6, 2, 3, 2, 6, 2, 6]

private def tbpBlockIdx : TbpBlocks → Fin 15
  | Sum.inl k => ⟨k, by omega⟩
  | Sum.inr (Sum.inl k) => ⟨2 + k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inl k)) => ⟨3 + k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => ⟨6 + k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) => ⟨9 + k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) => ⟨11 + k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))) => ⟨13 + k, by omega⟩

private def tbpPQ : Matrix (Fin 5 × Fin 3) TbpBlocks QSqrt3 :=
  Matrix.of fun x k => tbpCols (tbpBlockIdx k) x.1 x.2

private def tbpQQ : Matrix TbpBlocks (Fin 5 × Fin 3) QSqrt3 :=
  Matrix.of fun k x => tbpCols (tbpBlockIdx k) x.1 x.2 / tbpNorms (tbpBlockIdx k)

private def tbpA1Block {F : Type*} [Field F] (βr : F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, 3 * βr; 2 * βr, 2 * βr]

private def tbpA2pBlock {F : Type*} [Field F] (σ π : F) : Matrix (Fin 1) (Fin 1) F :=
  diagonal ![(σ - 3 * π) / 2]

private def tbpEBlock {F : Type*} [Field F] (βr σ π γ : F) : Matrix (Fin 3) (Fin 3) F :=
  !![0, -3 * γ, -3 * π; -γ, -βr, 3 * γ / 2; -π, 3 * γ / 2, (3 * π - σ) / 4]

private def tbpA2Block {F : Type*} [Field F] (π γ : F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, -3 * γ; -2 * γ, 2 * π]

private def tbpEppBlock {F : Type*} [Field F] (σ π : F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, 3 * (π - σ) / 2; (π - σ) / 2, -π]

private def tbpD {F : Type*} [Field F] (βr σ π γ : F) : Matrix TbpBlocks TbpBlocks F :=
  fromBlocks (tbpA1Block βr) 0 0 (fromBlocks (tbpA2pBlock σ π) 0 0
    (fromBlocks (tbpEBlock βr σ π γ) 0 0 (fromBlocks (tbpEBlock βr σ π γ) 0 0
      (fromBlocks (tbpA2Block π γ) 0 0 (fromBlocks (tbpEppBlock σ π) 0 0 (tbpEppBlock σ π))))))

private theorem tbp_left_inverse_q : tbpQQ * tbpPQ = 1 := by
  decide +kernel

private theorem tbp_intertwine_q₁ :
    cageMatrix tbpAdj tbpPosQ tbpOrbQ 1 0 0 0 * tbpPQ = tbpPQ * tbpD (1 : QSqrt3) 0 0 0 := by
  decide +kernel

private theorem tbp_intertwine_q₂ :
    cageMatrix tbpAdj tbpPosQ tbpOrbQ 0 1 0 0 * tbpPQ = tbpPQ * tbpD (0 : QSqrt3) 1 0 0 := by
  decide +kernel

private theorem tbp_intertwine_q₃ :
    cageMatrix tbpAdj tbpPosQ tbpOrbQ 0 0 1 0 * tbpPQ = tbpPQ * tbpD (0 : QSqrt3) 0 1 0 := by
  decide +kernel

private theorem tbp_intertwine_q₄ :
    cageMatrix tbpAdj tbpPosQ tbpOrbQ 0 0 0 1 * tbpPQ = tbpPQ * tbpD (0 : QSqrt3) 0 0 1 := by
  decide +kernel

private lemma tbpA1_decomp (βr σ π γ : ℝ) :
    βr • (tbpA1Block (1 : QSqrt3)).map sqrt3Hom + σ • (tbpA1Block (0 : QSqrt3)).map sqrt3Hom +
      π • (tbpA1Block (0 : QSqrt3)).map sqrt3Hom + γ • (tbpA1Block (0 : QSqrt3)).map sqrt3Hom =
      tbpA1Block βr := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tbpA1Block, map_ofNat] <;> ring

private lemma tbpA2p_decomp (βr σ π γ : ℝ) :
    βr • (tbpA2pBlock (0 : QSqrt3) 0).map sqrt3Hom +
      σ • (tbpA2pBlock (1 : QSqrt3) 0).map sqrt3Hom +
      π • (tbpA2pBlock (0 : QSqrt3) 1).map sqrt3Hom +
      γ • (tbpA2pBlock (0 : QSqrt3) 0).map sqrt3Hom = tbpA2pBlock σ π := by
  ext i j; fin_cases i; fin_cases j
  simp [tbpA2pBlock, map_ofNat, map_inv₀, map_div₀, map_neg]; ring

private lemma tbpE_decomp (βr σ π γ : ℝ) :
    βr • (tbpEBlock (1 : QSqrt3) 0 0 0).map sqrt3Hom +
      σ • (tbpEBlock (0 : QSqrt3) 1 0 0).map sqrt3Hom +
      π • (tbpEBlock (0 : QSqrt3) 0 1 0).map sqrt3Hom +
      γ • (tbpEBlock (0 : QSqrt3) 0 0 1).map sqrt3Hom = tbpEBlock βr σ π γ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tbpEBlock, map_ofNat, map_div₀, map_neg] <;> ring

private lemma tbpA2_decomp (βr σ π γ : ℝ) :
    βr • (tbpA2Block (0 : QSqrt3) 0).map sqrt3Hom + σ • (tbpA2Block (0 : QSqrt3) 0).map sqrt3Hom +
      π • (tbpA2Block (1 : QSqrt3) 0).map sqrt3Hom +
      γ • (tbpA2Block (0 : QSqrt3) 1).map sqrt3Hom = tbpA2Block π γ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tbpA2Block, map_ofNat, map_neg] <;> ring

private lemma tbpEpp_decomp (βr σ π γ : ℝ) :
    βr • (tbpEppBlock (0 : QSqrt3) 0).map sqrt3Hom +
      σ • (tbpEppBlock (1 : QSqrt3) 0).map sqrt3Hom +
      π • (tbpEppBlock (0 : QSqrt3) 1).map sqrt3Hom +
      γ • (tbpEppBlock (0 : QSqrt3) 0).map sqrt3Hom = tbpEppBlock σ π := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tbpEppBlock, map_ofNat, map_inv₀, map_div₀, map_neg] <;> ring

private lemma zero_decomp {m n : Type*} (βr σ π γ : ℝ) :
    βr • (0 : Matrix m n QSqrt3).map sqrt3Hom + σ • (0 : Matrix m n QSqrt3).map sqrt3Hom +
      π • (0 : Matrix m n QSqrt3).map sqrt3Hom + γ • (0 : Matrix m n QSqrt3).map sqrt3Hom = 0 := by
  ext i j; simp

private lemma fromBlocks_decomp {l m n o : Type*} (βr σ π γ : ℝ)
    (A₁ A₂ A₃ A₄ : Matrix n l QSqrt3) (B₁ B₂ B₃ B₄ : Matrix n m QSqrt3)
    (C₁ C₂ C₃ C₄ : Matrix o l QSqrt3) (D₁ D₂ D₃ D₄ : Matrix o m QSqrt3) :
    βr • (fromBlocks A₁ B₁ C₁ D₁).map sqrt3Hom + σ • (fromBlocks A₂ B₂ C₂ D₂).map sqrt3Hom +
      π • (fromBlocks A₃ B₃ C₃ D₃).map sqrt3Hom + γ • (fromBlocks A₄ B₄ C₄ D₄).map sqrt3Hom =
    fromBlocks (βr • A₁.map sqrt3Hom + σ • A₂.map sqrt3Hom + π • A₃.map sqrt3Hom +
        γ • A₄.map sqrt3Hom)
      (βr • B₁.map sqrt3Hom + σ • B₂.map sqrt3Hom + π • B₃.map sqrt3Hom + γ • B₄.map sqrt3Hom)
      (βr • C₁.map sqrt3Hom + σ • C₂.map sqrt3Hom + π • C₃.map sqrt3Hom + γ • C₄.map sqrt3Hom)
      (βr • D₁.map sqrt3Hom + σ • D₂.map sqrt3Hom + π • D₃.map sqrt3Hom +
        γ • D₄.map sqrt3Hom) := by
  simp only [fromBlocks_map, fromBlocks_smul, fromBlocks_add]

private lemma tbpD_decomp (βr σ π γ : ℝ) :
    βr • (tbpD (1 : QSqrt3) 0 0 0).map sqrt3Hom + σ • (tbpD (0 : QSqrt3) 1 0 0).map sqrt3Hom +
      π • (tbpD (0 : QSqrt3) 0 1 0).map sqrt3Hom + γ • (tbpD (0 : QSqrt3) 0 0 1).map sqrt3Hom =
      tbpD βr σ π γ := by
  simp only [tbpD, fromBlocks_decomp, zero_decomp, tbpA1_decomp, tbpA2p_decomp, tbpE_decomp,
    tbpA2_decomp, tbpEpp_decomp]

private theorem tbp_intertwine (βr σ π γ : ℝ) :
    trigonalBipyramidHamiltonian βr σ π γ * tbpPQ.map sqrt3Hom =
      tbpPQ.map sqrt3Hom * tbpD βr σ π γ := by
  have hH : trigonalBipyramidHamiltonian βr σ π γ = cageMatrix tbpAdj
      (fun i c => sqrt3Hom (tbpPosQ i c)) (fun i a c => sqrt3Hom (tbpOrbQ i a c)) βr σ π γ := rfl
  rw [hH, cageMatrix_map_decomp, ← tbpD_decomp,
    intertwine_map sqrt3Hom _ _ _ _ _ _ _ _ _ tbp_intertwine_q₁ tbp_intertwine_q₂
      tbp_intertwine_q₃ tbp_intertwine_q₄]

private theorem tbp_left_inverse : tbpQQ.map sqrt3Hom * tbpPQ.map sqrt3Hom = 1 := by
  rw [← Matrix.map_mul, tbp_left_inverse_q, Matrix.map_one _ (map_zero _) (map_one _)]

private noncomputable def tbpEquiv : TbpBlocks ≃ Fin 5 × Fin 3 :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sum, Fintype.card_prod])

/-- **Trigonal-bipyramidal closo count.** In the geometric skeletal Hückel model of the
trigonal bipyramid, with `βr < 0`, `π < 0`, `γ ≠ 0` and `0 ≤ σ ≤ -9π`, exactly `6 = n + 1` of
the 15 skeletal levels are bonding. -/
theorem trigonalBipyramid_six_bonding {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigma : 0 ≤ σ) (hSigmaPi : σ ≤ -9 * π) :
    bondingCount (trigonalBipyramidHamiltonian βr σ π γ) = 6 := by
  have hChar := charpoly_eq_of_intertwine _ _ _ _ tbpEquiv tbp_left_inverse
    (tbp_intertwine βr σ π γ)
  have hS : (tbpD βr σ π γ).charpoly.Splits := by
    rw [← hChar]; exact (trigonalBipyramid_isHermitian βr σ π γ).splits_charpoly
  have hDvd : (tbpD βr σ π γ).charpoly = (tbpA1Block βr).charpoly *
      ((tbpA2pBlock σ π).charpoly * ((tbpEBlock βr σ π γ).charpoly *
        ((tbpEBlock βr σ π γ).charpoly * ((tbpA2Block π γ).charpoly *
          ((tbpEppBlock σ π).charpoly * (tbpEppBlock σ π).charpoly))))) := by
    simp only [tbpD, charpoly_fromBlocks_zero₁₂]
  have hNe := (tbpD βr σ π γ).charpoly_monic.ne_zero
  have hS1 : (tbpA1Block βr).charpoly.Splits :=
    hS.of_dvd hNe (by rw [hDvd]; exact dvd_mul_right _ _)
  have hS3 : (tbpEBlock βr σ π γ).charpoly.Splits :=
    hS.of_dvd hNe (by rw [hDvd]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left
      (dvd_mul_right _ _) _) _)
  have hS5 : (tbpA2Block π γ).charpoly.Splits :=
    hS.of_dvd hNe (by rw [hDvd]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left
      (Dvd.dvd.mul_left (dvd_mul_right _ _) _) _) _) _)
  have hS6 : (tbpEppBlock σ π).charpoly.Splits :=
    hS.of_dvd hNe (by rw [hDvd]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left
      (Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_right _ _) _) _) _) _) _)
  have hA1 : bondingCount (tbpA1Block βr) = 1 := by
    refine bondingCount_two_of_det_neg _ hS1 ?_
    simp [tbpA1Block, Matrix.det_fin_two_of]
    nlinarith [sq_pos_of_ne_zero hRadial.ne]
  have hA2p : bondingCount (tbpA2pBlock σ π) = 0 := by
    rw [tbpA2pBlock, bondingCount_diagonal]
    have : ¬ (σ - 3 * π) / 2 < 0 := by
      have : 0 < (σ - 3 * π) / 2 := by linarith
      linarith
    simp [this]
  have hE : bondingCount (tbpEBlock βr σ π γ) = 1 := by
    refine bondingCount_three_of_det_neg_minorSum_neg _ hS3 ?_ ?_
    · have hVal : (tbpEBlock βr σ π γ).det =
          3 * βr * π ^ 2 + 3 * (9 * π + σ) * γ ^ 2 / 4 := by
        simp [tbpEBlock, Matrix.det_fin_three]; ring
      rw [hVal]
      have hP2 : 0 < π ^ 2 := by nlinarith
      have hG : 0 ≤ γ ^ 2 := sq_nonneg γ
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 9 * π + σ ≤ 0) hG]
    · have hVal : principalMinorSum3 (tbpEBlock βr σ π γ) =
          -21 * γ ^ 2 / 4 - 3 * π ^ 2 - βr * (3 * π - σ) / 4 := by
        simp [principalMinorSum3, tbpEBlock]; ring
      rw [hVal]
      have hP2 : 0 < π ^ 2 := by nlinarith
      nlinarith [sq_nonneg γ, mul_pos_of_neg_of_neg hRadial (by linarith : 3 * π - σ < 0)]
  have hA2 : bondingCount (tbpA2Block π γ) = 1 := by
    refine bondingCount_two_of_det_neg _ hS5 ?_
    simp [tbpA2Block, Matrix.det_fin_two_of]
    nlinarith [sq_pos_of_ne_zero hMix]
  have hEpp : bondingCount (tbpEppBlock σ π) = 1 := by
    refine bondingCount_two_of_det_neg _ hS6 ?_
    simp [tbpEppBlock, Matrix.det_fin_two_of]
    nlinarith [sq_pos_of_ne_zero (by linarith : π - σ ≠ 0)]
  have hEq : bondingCount (trigonalBipyramidHamiltonian βr σ π γ) =
      bondingCount (tbpD βr σ π γ) := by
    unfold bondingCount; rw [hChar]
  rw [hEq, tbpD, bondingCount_fromBlocks, bondingCount_fromBlocks, bondingCount_fromBlocks,
    bondingCount_fromBlocks, bondingCount_fromBlocks, bondingCount_fromBlocks, hA1, hA2p, hE,
    hA2, hEpp]

/-- **`B₅H₅²⁻`.** If the skeletal electrons of `B₅H₅^q` exactly fill the bonding levels of the
geometric trigonal-bipyramid model, then `q = -2`. -/
theorem trigonalBipyramid_borane_dianion {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigma : 0 ≤ σ) (hSigmaPi : σ ≤ -9 * π) (charge : ℤ)
    (hClosedShell : skeletalElectrons 5 0 0 charge =
      2 * (bondingCount (trigonalBipyramidHamiltonian βr σ π γ) : ℤ)) :
    charge = -2 := by
  rw [trigonalBipyramid_six_bonding hRadial hPi hMix hSigma hSigmaPi] at hClosedShell
  simp only [skeletalElectrons] at hClosedShell
  push_cast at hClosedShell
  linarith

/-- **`1,5-C₂B₃H₅`.** A dicarbaborane `C₂B₃H₅^q` whose skeletal electrons exactly fill the
bonding levels of the trigonal-bipyramid model is neutral. -/
theorem trigonalBipyramid_carborane_neutral {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigma : 0 ≤ σ) (hSigmaPi : σ ≤ -9 * π) (charge : ℤ)
    (hClosedShell : skeletalElectrons 3 2 0 charge =
      2 * (bondingCount (trigonalBipyramidHamiltonian βr σ π γ) : ℤ)) :
    charge = 0 := by
  rw [trigonalBipyramid_six_bonding hRadial hPi hMix hSigma hSigmaPi] at hClosedShell
  simp only [skeletalElectrons] at hClosedShell
  push_cast at hClosedShell
  linarith

end Coelestis.Inorganic
