import CoelestisStatements.Inorganic.TrigonalBipyramidSkeletalModel

/-!
# Polyhedral skeletal electron pair (Wade–Mingos) rules: pentagonal bipyramid (IC-09)

**The empirical rule.** Wade (1971) and Mingos (1972): a closo cage with `n` vertices has
`n + 1` skeletal electron pairs; for the pentagonal bipyramid (`n = 7`), `B₇H₇²⁻` and
`2,4-C₂B₅H₇` have `8` pairs. The structural rule itself is empirical and is not formalized.

**What is formalized (theoretical model).** The geometric Slater–Koster Hückel model of
`TrigonalBipyramidSkeletalModel` (`cageMatrix`) applied to the pentagonal bipyramid with apices
`±e_z` and the five equatorial vertices `(cos 72k°, sin 72k°, 0)` on the unit circle. Each
vertex carries one inward radial hybrid and two orthonormal tangential `p` orbitals (`e_x, e_y`
at the apices; `e_z` and the horizontal tangent at the equator). The fifteen edges (ten
apex–equator, five equator–equator) couple their end vertices: radial–radial `βr`,
radial–tangential `γ` times the cosine between the two directions, tangential–tangential
`ppσ = σ` and `ppπ = π` along the unit edge vector; the two apices and non-adjacent equatorial
vertices do not interact, and all on-site energies equal the common Coulomb integral (zero).
The same four parameters are used for both edge types. With `t = 2 sin 72°`,
`t² = (5 + √5)/2`, every coordinate is an element of `ℚ(√5)` times `1` or `t`: the `y`
coordinates carry the weight `t` (`pbpWeight`) and the second tangential orbital the scale `t`
(`pbpOrbScale`).

Derived (`pentagonalBipyramid_eight_bonding`): for every `βr < 0`, `π < 0`, `σ ≥ 0` and
`βr π < 6 γ²` (a nonempty region with open interior; for example `βr = π = -1`, `σ = γ = 1`) the
21 × 21 Hamiltonian has exactly `8 = n + 1` bonding levels. By `cageMatrix_scaled` (a symbolic
identity, valid for any such weights) `H = S⁻¹ H̃ S` with `S` diagonal and the four coefficient
matrices of `H̃` over `ℚ(√5)`, evaluated by the kernel;
an explicit `D₅ₕ`-adapted basis of `H̃` over `ℚ(√5)` with an explicit left inverse gives
`H̃ P = P D` (checked exactly over `ℚ(√5)` by kernel evaluation, `decide +kernel`, one identity
per parameter), and the result is transported to `ℝ`. The blocks are `a₁'` (2 × 2, determinant `-10βr²`,
one bonding level), `a₂'` (level `(σ(3 + √5) - π(5 - √5))/4 > 0`), two `e₁'` 3 × 3 blocks
(negative determinant and negative principal-minor sum, one bonding level each), two `e₂'`
2 × 2 blocks (negative determinant), `a₂''` (determinant `-10γ²`), two `e₁''` 2 × 2 blocks
(determinant `-5(π - σ)²/4`) and two `e₂''` levels `-π(1 + √5)/2 > 0`.

Not covered: the parameter region is sufficient, not necessary (numerically the count `8` can
fail when `|γ|` is small compared with `βr` and `π`); different parameters for the two edge
lengths; unequal on-site energies, non-nearest-neighbour couplings, overlap; and the structural
prediction of cage shape.

Catalogue id: IC-09. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open Matrix Polynomial QuadraticAlgebra

/-! ### The field `ℚ(√5)` and the real number `t`, `t² = (5 + √5)/2` -/

/-- The quadratic field `ℚ(√5)`, with `ω² = 5`. -/
abbrev QSqrt5 := QuadraticAlgebra ℚ 5 0

instance instFactNotIsSquareFive : Fact (¬ IsSquare (5 : ℚ)) := ⟨by norm_num⟩

/-- The real embedding of `ℚ(√5)`, sending `ω` to `Real.sqrt 5`. -/
noncomputable def sqrt5Hom : QSqrt5 →+* ℝ :=
  (QuadraticAlgebra.lift ⟨Real.sqrt 5, by
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; simp⟩).toRingHom

theorem sqrt5Hom_apply (z : QSqrt5) : sqrt5Hom z = z.re + z.im * Real.sqrt 5 := by
  sorry

/-- `(5 + √5)/2 = 4 sin² 72° = 1 + φ²`, the squared distance from the origin of the
icosahedron vertex `(0, 1, φ)`. -/
def goldenNormSq : QSqrt5 := ⟨5 / 2, 1 / 2⟩

/-- The real number `t = √((5 + √5)/2) = 2 sin 72°`. -/
noncomputable def goldenT : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 2)

theorem goldenT_mul_self : goldenT * goldenT = sqrt5Hom goldenNormSq := by
  sorry

theorem goldenT_pos : 0 < goldenT := by
  sorry

theorem goldenT_ne_zero : goldenT ≠ 0 := by
  sorry

/-- `2/(5 + √5) = (5 - √5)/10`, the inverse of `goldenNormSq`. -/
def goldenNormSqInv : QSqrt5 := ⟨1 / 2, -1 / 10⟩

theorem goldenNormSq_mul_inv : goldenNormSq * goldenNormSqInv = 1 := by
  sorry

theorem sqrt5Hom_goldenNormSqInv_mul : sqrt5Hom goldenNormSqInv * (goldenT * goldenT) = 1 := by
  sorry

/-- `√5` as an element of `ℚ(√5)`. -/
def r5Q : QSqrt5 := ⟨0, 1⟩

theorem sqrt5Hom_r5Q : sqrt5Hom r5Q = Real.sqrt 5 := by
  sorry

/-! ### Scaled Slater–Koster entries over a subfield -/

/-- Weighted dot product `Σ_c G c u c v c`. -/
def dotW {F : Type*} [CommRing F] (G u v : Fin 3 → F) : F :=
  G 0 * u 0 * v 0 + G 1 * u 1 * v 1 + G 2 * u 2 * v 2

/-- The Slater–Koster element `skEntry` computed with the weighted dot product `dotW G`. -/
def skEntryW {F : Type*} [Field F] (G : Fin 3 → F) (βr σ π γ : F) (p q m n : Fin 3 → F)
    (a b : Fin 3) : F :=
  if a = 0 ∧ b = 0 then βr
  else if a = 0 ∨ b = 0 then γ * dotW G m n
  else
    σ * (dotW G m (q - p) * dotW G n (q - p) / dotW G (q - p) (q - p)) +
      π * (dotW G m n - dotW G m (q - p) * dotW G n (q - p) / dotW G (q - p) (q - p))

/-- Dot product of two real vectors with coordinates `s W_c f(u_c)`, where `W_c² = f(G_c)`. -/
theorem dotF_scaled {F : Type*} [Field F] (f : F →+* ℝ) (W : Fin 3 → ℝ) (G : Fin 3 → F)
    (hW : ∀ c, W c * W c = f (G c)) (sa sb : ℝ) (u v : Fin 3 → F) :
    dotF (fun c => sa * (W c * f (u c))) (fun c => sb * (W c * f (v c))) =
      sa * sb * f (dotW G u v) := by
  sorry

/-- The real Slater–Koster element of scaled vectors, split by parameter. -/
theorem skEntry_scaled {F : Type*} [Field F] (f : F →+* ℝ) (W : Fin 3 → ℝ) (G : Fin 3 → F)
    (hW : ∀ c, W c * W c = f (G c)) (βr σ π γ : ℝ) (p q m n : Fin 3 → F) (sa sb : ℝ)
    (a b : Fin 3) :
    skEntry βr σ π γ (fun c => W c * f (p c)) (fun c => W c * f (q c))
        (fun c => sa * (W c * f (m c))) (fun c => sb * (W c * f (n c))) a b =
      βr * f (skEntryW G 1 0 0 0 p q m n a b) +
        sa * sb * (σ * f (skEntryW G 0 1 0 0 p q m n a b) +
          π * f (skEntryW G 0 0 1 0 p q m n a b) + γ * f (skEntryW G 0 0 0 1 p q m n a b)) := by
  sorry

/-- Coefficient matrix over `F` of the scaled cage model: the radial–radial entries carry `βr`,
the others `cl x * cr y` times the weighted Slater–Koster element. -/
def cageCoeffW {F : Type*} [Field F] {k : ℕ} (adj : Fin k → Fin k → Bool) (G : Fin 3 → F)
    (p : Fin k → Fin 3 → F) (o : Fin k → Fin 3 → Fin 3 → F) (cl cr : Fin k × Fin 3 → F)
    (βr σ π γ : F) : Matrix (Fin k × Fin 3) (Fin k × Fin 3) F :=
  Matrix.of fun x y => if adj x.1 y.1 then
    (if x.2 = 0 ∧ y.2 = 0 then βr else
      cl x * cr y * skEntryW G 0 σ π γ (p x.1) (p y.1) (o x.1 x.2) (o y.1 y.2) x.2 y.2)
    else 0

/-- **Scaled cage model.** If the real positions are `W_c f(p)` and the real orbital directions
are `s_x W_c f(o)` with `W_c² = f(G_c)`, `s = S⁻¹ f(cl) = f(cr) S` and `S` constant on the radial
orbitals, the real cage matrix is `S⁻¹ (Σ parameter • coefficient matrix over F) S`. -/
theorem cageMatrix_scaled {F : Type*} [Field F] (f : F →+* ℝ) {k : ℕ}
    (adj : Fin k → Fin k → Bool) (W : Fin 3 → ℝ) (G : Fin 3 → F)
    (hW : ∀ c, W c * W c = f (G c)) (p : Fin k → Fin 3 → F) (o : Fin k → Fin 3 → Fin 3 → F)
    (s S : Fin k × Fin 3 → ℝ) (cl cr : Fin k × Fin 3 → F) (hS : ∀ x, S x ≠ 0)
    (hl : ∀ x, s x = (S x)⁻¹ * f (cl x)) (hr : ∀ y, s y = f (cr y) * S y)
    (hRad : ∀ i j, S (i, 0) = S (j, 0)) (pos : Fin k → Fin 3 → ℝ)
    (orb : Fin k → Fin 3 → Fin 3 → ℝ) (hPos : ∀ i c, pos i c = W c * f (p i c))
    (hOrb : ∀ i a c, orb i a c = s (i, a) * (W c * f (o i a c))) (βr σ π γ : ℝ) :
    cageMatrix adj pos orb βr σ π γ =
      diagonal (fun x => (S x)⁻¹) *
        (βr • (cageCoeffW adj G p o cl cr 1 0 0 0).map f +
          σ • (cageCoeffW adj G p o cl cr 0 1 0 0).map f +
          π • (cageCoeffW adj G p o cl cr 0 0 1 0).map f +
          γ • (cageCoeffW adj G p o cl cr 0 0 0 1).map f) * diagonal S := by
  sorry

/-! ### General transport lemmas -/

theorem zero_map_decomp {F : Type*} [Field F] (f : F →+* ℝ) {m n : Type*} (βr σ π γ : ℝ) :
    βr • (0 : Matrix m n F).map f + σ • (0 : Matrix m n F).map f +
      π • (0 : Matrix m n F).map f + γ • (0 : Matrix m n F).map f = 0 := by
  sorry

theorem fromBlocks_map_decomp {F : Type*} [Field F] (f : F →+* ℝ) {l m n o : Type*}
    (βr σ π γ : ℝ) (A₁ A₂ A₃ A₄ : Matrix n l F) (B₁ B₂ B₃ B₄ : Matrix n m F)
    (C₁ C₂ C₃ C₄ : Matrix o l F) (D₁ D₂ D₃ D₄ : Matrix o m F) :
    βr • (fromBlocks A₁ B₁ C₁ D₁).map f + σ • (fromBlocks A₂ B₂ C₂ D₂).map f +
      π • (fromBlocks A₃ B₃ C₃ D₃).map f + γ • (fromBlocks A₄ B₄ C₄ D₄).map f =
    fromBlocks (βr • A₁.map f + σ • A₂.map f + π • A₃.map f + γ • A₄.map f)
      (βr • B₁.map f + σ • B₂.map f + π • B₃.map f + γ • B₄.map f)
      (βr • C₁.map f + σ • C₂.map f + π • C₃.map f + γ • C₄.map f)
      (βr • D₁.map f + σ • D₂.map f + π • D₃.map f + γ • D₄.map f) := by
  sorry

/-- The two factors of the characteristic polynomial of a block-diagonal matrix split when the
whole characteristic polynomial splits. -/
theorem splits_of_fromBlocks {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (hS : (fromBlocks A 0 0 B).charpoly.Splits) : A.charpoly.Splits ∧ B.charpoly.Splits := by
  sorry

/-! ### The pentagonal bipyramid -/

/-- `cos 72° = (√5 - 1)/4`; also `sin 144° = t cos 72°`. -/
def pc1 : QSqrt5 := ⟨-1 / 4, 1 / 4⟩

/-- `cos 144° = -(√5 + 1)/4`. -/
def pc2 : QSqrt5 := ⟨-1 / 4, -1 / 4⟩

/-- Edges of the pentagonal bipyramid (vertices `0, 1` apices, `2, …, 6` the equatorial ring):
each apex is joined to every ring vertex, and ring vertices are joined to their two ring
neighbours. -/
def pbpAdj (i j : Fin 7) : Bool :=
  i ≠ j && !(i.val < 2 && j.val < 2) &&
    (i.val < 2 || j.val < 2 || (i.val + 5 - j.val) % 5 == 1 || (j.val + 5 - i.val) % 5 == 1)

/-- Coordinate weights: `t` for the `y` coordinate, `1` otherwise. -/
noncomputable def pbpWeight (c : Fin 3) : ℝ := if c = 1 then goldenT else 1

/-- Orbital scales: `t` for the second tangential orbital, `1` otherwise. -/
noncomputable def pbpOrbScale (x : Fin 7 × Fin 3) : ℝ := if x.2 = 2 then goldenT else 1

/-- Vertex positions over `ℚ(√5)` before the weights: apices `±e_z`, ring
`(cos 72k°, sin 72k° / t, 0)` (`sin 72° = t/2`, `sin 144° = t cos 72°`). -/
def pbpPosT : Fin 7 → Fin 3 → QSqrt5 :=
  ![![0, 0, 1], ![0, 0, -1], ![1, 0, 0], ![pc1, 1 / 2, 0], ![pc2, pc1, 0], ![pc2, -pc1, 0],
    ![pc1, -1 / 2, 0]]

/-- Orbital directions over `ℚ(√5)` before the weights and scales: the inward radial direction,
`e_x` or `e_z`, and the horizontal tangent `(-sin θ, cos θ, 0)` divided by `t`
(`goldenNormSqInv = 1/t²`). -/
def pbpOrbT : Fin 7 → Fin 3 → Fin 3 → QSqrt5 :=
  ![![![0, 0, -1], ![1, 0, 0], ![0, goldenNormSqInv, 0]],
    ![![0, 0, 1], ![1, 0, 0], ![0, goldenNormSqInv, 0]],
    ![![-1, 0, 0], ![0, 0, 1], ![0, goldenNormSqInv, 0]],
    ![![-pc1, -1 / 2, 0], ![0, 0, 1], ![-1 / 2, pc1 * goldenNormSqInv, 0]],
    ![![-pc2, -pc1, 0], ![0, 0, 1], ![-pc1, pc2 * goldenNormSqInv, 0]],
    ![![-pc2, pc1, 0], ![0, 0, 1], ![pc1, pc2 * goldenNormSqInv, 0]],
    ![![-pc1, 1 / 2, 0], ![0, 0, 1], ![1 / 2, pc1 * goldenNormSqInv, 0]]]

/-- Real vertex positions of the pentagonal bipyramid: apices `±e_z`, ring
`(cos 72k°, sin 72k°, 0)`. -/
noncomputable def pbpPos (i : Fin 7) (c : Fin 3) : ℝ := pbpWeight c * sqrt5Hom (pbpPosT i c)

/-- Real orbital directions of the pentagonal bipyramid: the inward radial unit vector, then two
orthonormal tangential directions. -/
noncomputable def pbpOrb (i : Fin 7) (a c : Fin 3) : ℝ :=
  pbpOrbScale (i, a) * (pbpWeight c * sqrt5Hom (pbpOrbT i a c))

/-- Geometric skeletal Hückel Hamiltonian of a pentagonal-bipyramidal `B₇` cage: 21 orbitals
indexed by (vertex, orbital). -/
noncomputable def pentagonalBipyramidHamiltonian (βr σ π γ : ℝ) :
    Matrix (Fin 7 × Fin 3) (Fin 7 × Fin 3) ℝ :=
  cageMatrix pbpAdj pbpPos pbpOrb βr σ π γ

theorem pbpAdj_symm (i j : Fin 7) : pbpAdj i j = pbpAdj j i := by
  sorry

/-- The pentagonal-bipyramid skeletal Hamiltonian is real symmetric. -/
theorem pentagonalBipyramid_isHermitian (βr σ π γ : ℝ) :
    (pentagonalBipyramidHamiltonian βr σ π γ).IsHermitian := by
  sorry

/-- Symmetry block `A1` of the pentagonal bipyramid. -/
def pbpA1Block {F : Type*} [Field F] (βr : F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, 5 * βr; 2 * βr, 2 * βr]

/-- Symmetry block `A2p` of the pentagonal bipyramid. -/
def pbpA2pBlock {F : Type*} [Field F] (r5 σ π : F) : Matrix (Fin 1) (Fin 1) F :=
  diagonal ![(σ * (r5 + 3) - π * (5 - r5)) / 4]

/-- Symmetry block `E1p` of the pentagonal bipyramid. -/
def pbpE1pBlock {F : Type*} [Field F] (r5 βr σ π γ : F) : Matrix (Fin 3) (Fin 3) F :=
  !![βr * (r5 - 1) / 2, γ * (r5 + 5) / 4, -2 * γ;
    γ * (r5 + 5) / 4, (π * (5 - 3 * r5) + σ * (1 + r5)) / 8, -2 * π;
    -5 * γ / 2, -5 * π / 2, 0]

/-- Symmetry block `E2p` of the pentagonal bipyramid. -/
def pbpE2pBlock {F : Type*} [Field F] (r5 βr σ π γ : F) : Matrix (Fin 2) (Fin 2) F :=
  !![-βr * (1 + r5) / 2, r5 * γ / 2; r5 * γ / 2, (r5 * π - σ * (2 + r5)) / 4]

/-- Symmetry block `A2pp` of the pentagonal bipyramid. -/
def pbpA2ppBlock {F : Type*} [Field F] (π γ : F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, -5 * γ; -2 * γ, 2 * π]

/-- Symmetry block `E1pp` of the pentagonal bipyramid. -/
def pbpE1ppBlock {F : Type*} [Field F] (r5 σ π : F) : Matrix (Fin 2) (Fin 2) F :=
  !![π * (r5 - 1) / 2, π - σ; 5 * (π - σ) / 4, 0]

/-- Symmetry block `E2pp` of the pentagonal bipyramid. -/
def pbpE2ppBlock {F : Type*} [Field F] (r5 π : F) : Matrix (Fin 1) (Fin 1) F :=
  diagonal ![-π * (1 + r5) / 2]

/-- **Pentagonal-bipyramidal closo count.** In the geometric skeletal Hückel model of the
pentagonal bipyramid, with `βr < 0`, `π < 0`, `σ ≥ 0` and `βr π < 6 γ²`, exactly `8 = n + 1` of
the 21 skeletal levels are bonding. -/
theorem pentagonalBipyramid_eight_bonding {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hSigma : 0 ≤ σ) (hMix : βr * π < 6 * γ ^ 2) :
    bondingCount (pentagonalBipyramidHamiltonian βr σ π γ) = 8 := by
  sorry

/-- **`B₇H₇²⁻`.** If the skeletal electrons of `B₇H₇^q` exactly fill the bonding levels of the
geometric pentagonal-bipyramid model, then `q = -2`. -/
theorem pentagonalBipyramid_borane_dianion {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hSigma : 0 ≤ σ) (hMix : βr * π < 6 * γ ^ 2) (charge : ℤ)
    (hClosedShell : skeletalElectrons 7 0 0 charge =
      2 * (bondingCount (pentagonalBipyramidHamiltonian βr σ π γ) : ℤ)) :
    charge = -2 := by
  sorry

/-- **`C₂B₅H₇`.** A dicarbaborane `C₂B₅H₇^q` whose skeletal electrons exactly fill the bonding
levels of the pentagonal-bipyramid model is neutral. -/
theorem pentagonalBipyramid_carborane_neutral {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hSigma : 0 ≤ σ) (hMix : βr * π < 6 * γ ^ 2) (charge : ℤ)
    (hClosedShell : skeletalElectrons 5 2 0 charge =
      2 * (bondingCount (pentagonalBipyramidHamiltonian βr σ π γ) : ℤ)) :
    charge = 0 := by
  sorry

end Coelestis.Inorganic
