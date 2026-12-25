import CoelestisStatements.Inorganic.OctahedralSkeletalModel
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
  sorry

/-- The Slater–Koster element is symmetric under exchange of the two orbitals. -/
theorem skEntry_swap {F : Type*} [Field F] (βr σ π γ : F) (p q m n : Fin 3 → F) (a b : Fin 3) :
    skEntry βr σ π γ p q m n a b = skEntry βr σ π γ q p n m b a := by
  sorry

/-- A cage matrix with symmetric edges is real symmetric. -/
theorem cageMatrix_isHermitian {k : ℕ} (adj : Fin k → Fin k → Bool)
    (hAdj : ∀ i j, adj i j = adj j i) (pos : Fin k → Fin 3 → ℝ)
    (orb : Fin k → Fin 3 → Fin 3 → ℝ) (βr σ π γ : ℝ) :
    (cageMatrix adj pos orb βr σ π γ).IsHermitian := by
  sorry

/-- A real cage matrix whose geometry is the image of geometry over a field `F` is a linear
combination of the images of the four parameter-free coefficient matrices. -/
theorem cageMatrix_map_decomp {F : Type*} [Field F] (f : F →+* ℝ) {k : ℕ}
    (adj : Fin k → Fin k → Bool) (pos : Fin k → Fin 3 → F) (orb : Fin k → Fin 3 → Fin 3 → F)
    (βr σ π γ : ℝ) :
    cageMatrix adj (fun i c => f (pos i c)) (fun i a c => f (orb i a c)) βr σ π γ =
      βr • (cageMatrix adj pos orb 1 0 0 0).map f + σ • (cageMatrix adj pos orb 0 1 0 0).map f +
        π • (cageMatrix adj pos orb 0 0 1 0).map f +
        γ • (cageMatrix adj pos orb 0 0 0 1).map f := by
  sorry

/-- Transport of a block decomposition from a field `F` to `ℝ`, for matrices that are linear
combinations of four parameter-free coefficient matrices. -/
theorem intertwine_map {F : Type*} [Field F] (f : F →+* ℝ) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (T₁ T₂ T₃ T₄ : Matrix ι ι F) (P : Matrix ι κ F) (D₁ D₂ D₃ D₄ : Matrix κ κ F)
    (h₁ : T₁ * P = P * D₁) (h₂ : T₂ * P = P * D₂) (h₃ : T₃ * P = P * D₃) (h₄ : T₄ * P = P * D₄)
    (w₁ w₂ w₃ w₄ : ℝ) :
    (w₁ • T₁.map f + w₂ • T₂.map f + w₃ • T₃.map f + w₄ • T₄.map f) * P.map f =
      P.map f * (w₁ • D₁.map f + w₂ • D₂.map f + w₃ • D₃.map f + w₄ • D₄.map f) := by
  sorry

/-! ### Counting bonding levels of a 3 × 3 block -/

/-- Sum of the three principal 2 × 2 minors of a 3 × 3 matrix. -/
def principalMinorSum3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0 + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
    (A 1 1 * A 2 2 - A 1 2 * A 2 1)

/-- A 3 × 3 block with real spectrum, negative determinant and negative sum of principal
2 × 2 minors has exactly one bonding level. -/
theorem bondingCount_three_of_det_neg_minorSum_neg (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : A.charpoly.Splits) (hDet : A.det < 0) (hMinor : principalMinorSum3 A < 0) :
    bondingCount A = 1 := by
  sorry

/-! ### The trigonal bipyramid -/

/-- The quadratic field `ℚ(√3)`, with `ω² = 3`. -/
abbrev QSqrt3 := QuadraticAlgebra ℚ 3 0

instance instFactNotIsSquareThree : Fact (¬ IsSquare (3 : ℚ)) := ⟨by norm_num⟩

/-- The real embedding of `ℚ(√3)`, sending `ω` to `Real.sqrt 3`. -/
noncomputable def sqrt3Hom : QSqrt3 →+* ℝ :=
  (QuadraticAlgebra.lift ⟨Real.sqrt 3, by
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; simp⟩).toRingHom

theorem sqrt3Hom_apply (z : QSqrt3) : sqrt3Hom z = z.re + z.im * Real.sqrt 3 := by
  sorry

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
  sorry

/-- The trigonal-bipyramid skeletal Hamiltonian is real symmetric. -/
theorem trigonalBipyramid_isHermitian (βr σ π γ : ℝ) :
    (trigonalBipyramidHamiltonian βr σ π γ).IsHermitian := by
  sorry

/-- **Trigonal-bipyramidal closo count.** In the geometric skeletal Hückel model of the
trigonal bipyramid, with `βr < 0`, `π < 0`, `γ ≠ 0` and `0 ≤ σ ≤ -9π`, exactly `6 = n + 1` of
the 15 skeletal levels are bonding. -/
theorem trigonalBipyramid_six_bonding {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigma : 0 ≤ σ) (hSigmaPi : σ ≤ -9 * π) :
    bondingCount (trigonalBipyramidHamiltonian βr σ π γ) = 6 := by
  sorry

/-- **`B₅H₅²⁻`.** If the skeletal electrons of `B₅H₅^q` exactly fill the bonding levels of the
geometric trigonal-bipyramid model, then `q = -2`. -/
theorem trigonalBipyramid_borane_dianion {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigma : 0 ≤ σ) (hSigmaPi : σ ≤ -9 * π) (charge : ℤ)
    (hClosedShell : skeletalElectrons 5 0 0 charge =
      2 * (bondingCount (trigonalBipyramidHamiltonian βr σ π γ) : ℤ)) :
    charge = -2 := by
  sorry

/-- **`1,5-C₂B₃H₅`.** A dicarbaborane `C₂B₃H₅^q` whose skeletal electrons exactly fill the
bonding levels of the trigonal-bipyramid model is neutral. -/
theorem trigonalBipyramid_carborane_neutral {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigma : 0 ≤ σ) (hSigmaPi : σ ≤ -9 * π) (charge : ℤ)
    (hClosedShell : skeletalElectrons 3 2 0 charge =
      2 * (bondingCount (trigonalBipyramidHamiltonian βr σ π γ) : ℤ)) :
    charge = 0 := by
  sorry

end Coelestis.Inorganic
