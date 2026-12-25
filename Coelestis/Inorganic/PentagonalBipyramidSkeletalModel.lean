import Coelestis.Inorganic.TrigonalBipyramidSkeletalModel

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
  simp [sqrt5Hom, Rat.smul_def]

/-- `(5 + √5)/2 = 4 sin² 72° = 1 + φ²`, the squared distance from the origin of the
icosahedron vertex `(0, 1, φ)`. -/
def goldenNormSq : QSqrt5 := ⟨5 / 2, 1 / 2⟩

/-- The real number `t = √((5 + √5)/2) = 2 sin 72°`. -/
noncomputable def goldenT : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 2)

theorem goldenT_mul_self : goldenT * goldenT = sqrt5Hom goldenNormSq := by
  rw [goldenT, Real.mul_self_sqrt (by positivity), sqrt5Hom_apply]
  norm_num [goldenNormSq]
  ring

theorem goldenT_pos : 0 < goldenT := Real.sqrt_pos.mpr (by positivity)

theorem goldenT_ne_zero : goldenT ≠ 0 := goldenT_pos.ne'

/-- `2/(5 + √5) = (5 - √5)/10`, the inverse of `goldenNormSq`. -/
def goldenNormSqInv : QSqrt5 := ⟨1 / 2, -1 / 10⟩

theorem goldenNormSq_mul_inv : goldenNormSq * goldenNormSqInv = 1 := by
  decide +kernel

theorem sqrt5Hom_goldenNormSqInv_mul : sqrt5Hom goldenNormSqInv * (goldenT * goldenT) = 1 := by
  rw [goldenT_mul_self, ← map_mul, mul_comm, goldenNormSq_mul_inv, map_one]

/-- `√5` as an element of `ℚ(√5)`. -/
def r5Q : QSqrt5 := ⟨0, 1⟩

theorem sqrt5Hom_r5Q : sqrt5Hom r5Q = Real.sqrt 5 := by
  simp [sqrt5Hom_apply, r5Q]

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
  simp only [dotF, dotW, map_add, map_mul]
  linear_combination (sa * sb * f (u 0) * f (v 0)) * hW 0 +
    (sa * sb * f (u 1) * f (v 1)) * hW 1 + (sa * sb * f (u 2) * f (v 2)) * hW 2

/-- The real Slater–Koster element of scaled vectors, split by parameter. -/
theorem skEntry_scaled {F : Type*} [Field F] (f : F →+* ℝ) (W : Fin 3 → ℝ) (G : Fin 3 → F)
    (hW : ∀ c, W c * W c = f (G c)) (βr σ π γ : ℝ) (p q m n : Fin 3 → F) (sa sb : ℝ)
    (a b : Fin 3) :
    skEntry βr σ π γ (fun c => W c * f (p c)) (fun c => W c * f (q c))
        (fun c => sa * (W c * f (m c))) (fun c => sb * (W c * f (n c))) a b =
      βr * f (skEntryW G 1 0 0 0 p q m n a b) +
        sa * sb * (σ * f (skEntryW G 0 1 0 0 p q m n a b) +
          π * f (skEntryW G 0 0 1 0 p q m n a b) + γ * f (skEntryW G 0 0 0 1 p q m n a b)) := by
  have hd : (fun c => W c * f (q c)) - (fun c => W c * f (p c)) =
      fun c => (1 : ℝ) * (W c * f ((q - p) c)) := by
    funext c; simp only [Pi.sub_apply, map_sub]; ring
  have hmn := dotF_scaled f W G hW sa sb m n
  have hmd := dotF_scaled f W G hW sa 1 m (q - p)
  have hnd := dotF_scaled f W G hW sb 1 n (q - p)
  have hdd := dotF_scaled f W G hW 1 1 (q - p) (q - p)
  unfold skEntry skEntryW
  rw [hd, hmn, hmd, hnd, hdd]
  split_ifs <;> simp only [map_add, map_mul, map_sub, map_div₀, map_one, map_zero] <;> ring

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
  have hPos' : pos = fun i c => W c * f (p i c) := by funext i c; exact hPos i c
  have hOrb' : orb = fun i a c => s (i, a) * (W c * f (o i a c)) := by
    funext i a c; exact hOrb i a c
  subst hPos' hOrb'
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [cageMatrix, cageCoeffW, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  by_cases hAdj : adj i j
  · simp only [hAdj, ↓reduceIte]
    rw [skEntry_scaled f W G hW]
    by_cases hRR : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hRR
      rw [hRad j i]
      have := hS (i, 0)
      simp [skEntryW]
      field_simp
    · have h1 : skEntryW G 1 0 0 0 (p i) (p j) (o i a) (o j b) a b = 0 := by
        simp [skEntryW, hRR]
      have h0 : skEntryW G 0 0 0 0 (p i) (p j) (o i a) (o j b) a b = 0 := by
        simp [skEntryW, hRR]
      simp only [hRR, ↓reduceIte, h1, h0, map_mul, map_zero, mul_zero]
      rw [hl (i, a), hr (j, b)]
      ring
  · simp [hAdj]



/-! ### General transport lemmas -/

theorem zero_map_decomp {F : Type*} [Field F] (f : F →+* ℝ) {m n : Type*} (βr σ π γ : ℝ) :
    βr • (0 : Matrix m n F).map f + σ • (0 : Matrix m n F).map f +
      π • (0 : Matrix m n F).map f + γ • (0 : Matrix m n F).map f = 0 := by
  ext i j; simp

theorem fromBlocks_map_decomp {F : Type*} [Field F] (f : F →+* ℝ) {l m n o : Type*}
    (βr σ π γ : ℝ) (A₁ A₂ A₃ A₄ : Matrix n l F) (B₁ B₂ B₃ B₄ : Matrix n m F)
    (C₁ C₂ C₃ C₄ : Matrix o l F) (D₁ D₂ D₃ D₄ : Matrix o m F) :
    βr • (fromBlocks A₁ B₁ C₁ D₁).map f + σ • (fromBlocks A₂ B₂ C₂ D₂).map f +
      π • (fromBlocks A₃ B₃ C₃ D₃).map f + γ • (fromBlocks A₄ B₄ C₄ D₄).map f =
    fromBlocks (βr • A₁.map f + σ • A₂.map f + π • A₃.map f + γ • A₄.map f)
      (βr • B₁.map f + σ • B₂.map f + π • B₃.map f + γ • B₄.map f)
      (βr • C₁.map f + σ • C₂.map f + π • C₃.map f + γ • C₄.map f)
      (βr • D₁.map f + σ • D₂.map f + π • D₃.map f + γ • D₄.map f) := by
  simp only [fromBlocks_map, fromBlocks_smul, fromBlocks_add]

/-- The two factors of the characteristic polynomial of a block-diagonal matrix split when the
whole characteristic polynomial splits. -/
theorem splits_of_fromBlocks {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (hS : (fromBlocks A 0 0 B).charpoly.Splits) : A.charpoly.Splits ∧ B.charpoly.Splits := by
  rw [charpoly_fromBlocks_zero₁₂] at hS
  have hNe : A.charpoly * B.charpoly ≠ 0 :=
    mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero
  exact ⟨hS.of_dvd hNe (dvd_mul_right _ _), hS.of_dvd hNe (dvd_mul_left _ _)⟩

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
  fin_cases i <;> fin_cases j <;> rfl

/-- The pentagonal-bipyramid skeletal Hamiltonian is real symmetric. -/
theorem pentagonalBipyramid_isHermitian (βr σ π γ : ℝ) :
    (pentagonalBipyramidHamiltonian βr σ π γ).IsHermitian :=
  cageMatrix_isHermitian _ pbpAdj_symm _ _ _ _ _ _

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

private abbrev PbpBlocks :=
  Fin 2 ⊕ (Fin 1 ⊕ (Fin 3 ⊕ (Fin 3 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕
    (Fin 1 ⊕ Fin 1)))))))))

/-- Explicit instances for every suffix of the nested sum: instance search does not reach
ten nested sums on its own. -/
private instance pbpDecEq9 : DecidableEq (Fin 1 ⊕ Fin 1) := inferInstance
private instance pbpDecEq8 : DecidableEq (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) :=
  @instDecidableEqSum _ _ inferInstance pbpDecEq9
private instance pbpDecEq7 : DecidableEq (Fin 2 ⊕ (Fin 2 ⊕ (Fin 1 ⊕ Fin 1))) :=
  @instDecidableEqSum _ _ inferInstance pbpDecEq8
private instance pbpDecEq6 : DecidableEq (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)))) :=
  @instDecidableEqSum _ _ inferInstance pbpDecEq7
private instance pbpDecEq5 : DecidableEq (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 1 ⊕ Fin 1))))) :=
  @instDecidableEqSum _ _ inferInstance pbpDecEq6
private instance pbpDecEq4 : DecidableEq (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)))))) :=
  @instDecidableEqSum _ _ inferInstance pbpDecEq5
private instance pbpDecEq3 : DecidableEq (Fin 3 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 1 ⊕ Fin 1))))))) :=
  @instDecidableEqSum _ _ inferInstance pbpDecEq4
private instance pbpDecEq2 : DecidableEq (Fin 3 ⊕ (Fin 3 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)))))))) :=
  @instDecidableEqSum _ _ inferInstance pbpDecEq3
private instance pbpDecEq1 : DecidableEq (Fin 1 ⊕ (Fin 3 ⊕ (Fin 3 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 1 ⊕ Fin 1))))))))) :=
  @instDecidableEqSum _ _ inferInstance pbpDecEq2
private instance pbpDecEq0 : DecidableEq PbpBlocks :=
  @instDecidableEqSum _ _ inferInstance pbpDecEq1

private def pbpBlockIdx : PbpBlocks → Fin 21
  | Sum.inl k => ⟨0 + k, by omega⟩
  | Sum.inr (Sum.inl k) => ⟨2 + k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inl k)) => ⟨3 + k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => ⟨6 + k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) => ⟨9 + k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) => ⟨11 + k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))) => ⟨13 + k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))))) => ⟨15 + k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))))) => ⟨17 + k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))))))) => ⟨19 + k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))))))) => ⟨20 + k, by omega⟩

/-- Flat index `3 i + a` of the orbital `a` at the vertex `i`. -/
private def pbpFlat (x : Fin 7 × Fin 3) : Fin 21 :=
  ⟨3 * x.1.val + x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩

/-- Block-diagonal form of the pentagonal-bipyramid Hamiltonian (`r5` stands for `√5`). -/
private def pbpD {F : Type*} [Field F] (r5 βr σ π γ : F) : Matrix PbpBlocks PbpBlocks F :=
  fromBlocks (pbpA1Block βr) 0 0
      (fromBlocks (pbpA2pBlock r5 σ π) 0 0
      (fromBlocks (pbpE1pBlock r5 βr σ π γ) 0 0
      (fromBlocks (pbpE1pBlock r5 βr σ π γ) 0 0
      (fromBlocks (pbpE2pBlock r5 βr σ π γ) 0 0
      (fromBlocks (pbpE2pBlock r5 βr σ π γ) 0 0
      (fromBlocks (pbpA2ppBlock π γ) 0 0
      (fromBlocks (pbpE1ppBlock r5 σ π) 0 0
      (fromBlocks (pbpE1ppBlock r5 σ π) 0 0
      (fromBlocks (pbpE2ppBlock r5 π) 0 0
      (pbpE2ppBlock r5 π))))))))))

/-- Metric weights over `ℚ(√5)`: `t²` for the `y` coordinate. -/
private def pbpG (c : Fin 3) : QSqrt5 := if c = 1 then goldenNormSq else 1

/-- Left correction `t²` on the second tangential orbital. -/
private def pbpCl (x : Fin 7 × Fin 3) : QSqrt5 := if x.2 = 2 then goldenNormSq else 1

/-- Right correction (trivial). -/
private def pbpCr (_ : Fin 7 × Fin 3) : QSqrt5 := 1

/-- Symmetry-adapted basis of `S H S⁻¹` over `ℚ(√5)`, tabulated (rows: orbitals). -/
private def pbpPTab : Fin 21 → Fin 21 → QSqrt5 :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, ⟨-1/4, 1/4⟩, 0, 0, ⟨1/2, 0⟩, 0, 0, ⟨-1/4, -1/4⟩, 0, ⟨-1/4, 1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨-1/4, 1/4⟩, 0, ⟨1/2, 0⟩, 0, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩],
    ![0, 0, 1, 0, ⟨5/4, 1/4⟩, 0, 0, ⟨1/4, -1/4⟩, 0, 0, ⟨0, 1/2⟩, 0, ⟨1/4, 1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, ⟨-1/4, -1/4⟩, 0, 0, ⟨-1/4, 1/4⟩, 0, 0, ⟨-1/4, 1/4⟩, 0, ⟨-1/2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨-1/4, -1/4⟩, 0, ⟨-1/4, 1/4⟩, 0, ⟨-1/4, 1/4⟩, ⟨-1/2, 0⟩],
    ![0, 0, 1, 0, ⟨0, 1/2⟩, 0, 0, ⟨1/4, 1/4⟩, 0, 0, ⟨-5/4, -1/4⟩, 0, ⟨1/4, -1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, ⟨-1/4, -1/4⟩, 0, 0, ⟨1/4, -1/4⟩, 0, 0, ⟨-1/4, 1/4⟩, 0, ⟨1/2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨-1/4, -1/4⟩, 0, ⟨1/4, -1/4⟩, 0, ⟨-1/4, 1/4⟩, ⟨1/2, 0⟩],
    ![0, 0, 1, 0, ⟨0, -1/2⟩, 0, 0, ⟨1/4, 1/4⟩, 0, 0, ⟨5/4, 1/4⟩, 0, ⟨1/4, -1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, ⟨-1/4, 1/4⟩, 0, 0, ⟨-1/2, 0⟩, 0, 0, ⟨-1/4, -1/4⟩, 0, ⟨1/4, -1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨-1/4, 1/4⟩, 0, ⟨-1/2, 0⟩, 0, ⟨-1/4, -1/4⟩, ⟨1/4, -1/4⟩],
    ![0, 0, 1, 0, ⟨-5/4, -1/4⟩, 0, 0, ⟨1/4, -1/4⟩, 0, 0, ⟨0, -1/2⟩, 0, ⟨1/4, 1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Its left inverse, tabulated (columns: orbitals). -/
private def pbpQTab : Fin 21 → Fin 21 → QSqrt5 :=
  ![![⟨1/2, 0⟩, 0, 0, ⟨1/2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, ⟨1/5, 0⟩, 0, 0, ⟨1/5, 0⟩, 0, 0, ⟨1/5, 0⟩, 0, 0, ⟨1/5, 0⟩, 0, 0, ⟨1/5, 0⟩, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, ⟨1/5, 0⟩, 0, 0, ⟨1/5, 0⟩, 0, 0, ⟨1/5, 0⟩, 0, 0, ⟨1/5, 0⟩, 0, 0, ⟨1/5, 0⟩],
    ![0, 0, 0, 0, 0, 0, ⟨2/5, 0⟩, 0, 0, ⟨-1/10, 1/10⟩, 0, 0, ⟨-1/10, -1/10⟩, 0, 0, ⟨-1/10, -1/10⟩, 0, 0, ⟨-1/10, 1/10⟩, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1/5, 0⟩, 0, 0, ⟨-1/10, 1/10⟩, 0, 0, ⟨1/10, -1/10⟩, 0, 0, ⟨-1/5, 0⟩],
    ![0, ⟨1/2, 0⟩, 0, 0, ⟨1/2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1/2, 1/10⟩, 0, 0, ⟨0, 1/5⟩, 0, 0, ⟨0, -1/5⟩, 0, 0, ⟨-1/2, -1/10⟩, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, ⟨-2/5, 0⟩, 0, 0, ⟨1/10, -1/10⟩, 0, 0, ⟨1/10, 1/10⟩, 0, 0, ⟨1/10, 1/10⟩, 0, 0, ⟨1/10, -1/10⟩],
    ![0, 0, ⟨1/2, 0⟩, 0, 0, ⟨1/2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, ⟨2/5, 0⟩, 0, 0, ⟨-1/10, -1/10⟩, 0, 0, ⟨-1/10, 1/10⟩, 0, 0, ⟨-1/10, 1/10⟩, 0, 0, ⟨-1/10, -1/10⟩, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-1/10, 1/10⟩, 0, 0, ⟨-1/5, 0⟩, 0, 0, ⟨1/5, 0⟩, 0, 0, ⟨1/10, -1/10⟩],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1/5⟩, 0, 0, ⟨-1/2, -1/10⟩, 0, 0, ⟨1/2, 1/10⟩, 0, 0, ⟨0, -1/5⟩, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, ⟨-2/5, 0⟩, 0, 0, ⟨1/10, 1/10⟩, 0, 0, ⟨1/10, -1/10⟩, 0, 0, ⟨1/10, -1/10⟩, 0, 0, ⟨1/10, 1/10⟩],
    ![⟨1/2, 0⟩, 0, 0, ⟨-1/2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, ⟨1/5, 0⟩, 0, 0, ⟨1/5, 0⟩, 0, 0, ⟨1/5, 0⟩, 0, 0, ⟨1/5, 0⟩, 0, 0, ⟨1/5, 0⟩, 0],
    ![0, 0, 0, 0, 0, 0, 0, ⟨2/5, 0⟩, 0, 0, ⟨-1/10, 1/10⟩, 0, 0, ⟨-1/10, -1/10⟩, 0, 0, ⟨-1/10, -1/10⟩, 0, 0, ⟨-1/10, 1/10⟩, 0],
    ![0, ⟨1/2, 0⟩, 0, 0, ⟨-1/2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1/2, 1/10⟩, 0, 0, ⟨0, 1/5⟩, 0, 0, ⟨0, -1/5⟩, 0, 0, ⟨-1/2, -1/10⟩, 0],
    ![0, 0, ⟨1/2, 0⟩, 0, 0, ⟨-1/2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, ⟨2/5, 0⟩, 0, 0, ⟨-1/10, -1/10⟩, 0, 0, ⟨-1/10, 1/10⟩, 0, 0, ⟨-1/10, 1/10⟩, 0, 0, ⟨-1/10, -1/10⟩, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1/5⟩, 0, 0, ⟨-1/2, -1/10⟩, 0, 0, ⟨1/2, 1/10⟩, 0, 0, ⟨0, -1/5⟩, 0]]

private def pbpPT : Matrix (Fin 7 × Fin 3) PbpBlocks QSqrt5 :=
  Matrix.of fun x k => pbpPTab (pbpFlat x) (pbpBlockIdx k)

private def pbpQT : Matrix PbpBlocks (Fin 7 × Fin 3) QSqrt5 :=
  Matrix.of fun k x => pbpQTab (pbpBlockIdx k) (pbpFlat x)

/-- Rescaled coefficient matrix `S Hᵢ S⁻¹` of parameter 1, tabulated over `ℚ(√5)`. -/
private def pbpHT1 : Fin 21 → Fin 21 → QSqrt5 :=
  ![![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Coefficient matrix of parameter 1 in the symmetry-adapted basis, tabulated. -/
private def pbpDT1 : Fin 21 → Fin 21 → QSqrt5 :=
  ![![0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, ⟨-1/2, 1/2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, ⟨-1/2, 1/2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-1/2, -1/2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-1/2, -1/2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Rescaled coefficient matrix `S Hᵢ S⁻¹` of parameter 2, tabulated over `ℚ(√5)`. -/
private def pbpHT2 : Fin 21 → Fin 21 → QSqrt5 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, ⟨-1/2, 0⟩, 0, 0, ⟨1/8, -1/8⟩, 0, 0, ⟨1/8, 1/8⟩, 0, 0, ⟨1/8, 1/8⟩, 0, 0, ⟨1/8, -1/8⟩, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-5/8, -1/8⟩, 0, 0, ⟨0, -1/4⟩, 0, 0, ⟨0, 1/4⟩, 0, 0, ⟨5/8, 1/8⟩, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, ⟨1/2, 0⟩, 0, 0, ⟨-1/8, 1/8⟩, 0, 0, ⟨-1/8, -1/8⟩, 0, 0, ⟨-1/8, -1/8⟩, 0, 0, ⟨-1/8, 1/8⟩, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨5/8, 1/8⟩, 0, 0, ⟨0, 1/4⟩, 0, 0, ⟨0, -1/4⟩, 0, 0, ⟨-5/8, -1/8⟩, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, ⟨-1/2, 0⟩, 0, 0, ⟨1/2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨3/8, 1/8⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨3/8, 1/8⟩],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, ⟨1/8, -1/8⟩, ⟨-1/4, 0⟩, 0, ⟨-1/8, 1/8⟩, ⟨1/4, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, ⟨3/8, 1/8⟩, 0, 0, 0, 0, 0, ⟨3/8, 1/8⟩, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, ⟨1/8, 1/8⟩, ⟨1/8, -1/8⟩, 0, ⟨-1/8, -1/8⟩, ⟨-1/8, 1/8⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨3/8, 1/8⟩, 0, 0, 0, 0, 0, ⟨3/8, 1/8⟩, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, ⟨1/8, 1/8⟩, ⟨-1/8, 1/8⟩, 0, ⟨-1/8, -1/8⟩, ⟨1/8, -1/8⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨3/8, 1/8⟩, 0, 0, 0, 0, 0, ⟨3/8, 1/8⟩],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, ⟨1/8, -1/8⟩, ⟨1/4, 0⟩, 0, ⟨-1/8, 1/8⟩, ⟨-1/4, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, ⟨3/8, 1/8⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨3/8, 1/8⟩, 0, 0, 0]]

/-- Coefficient matrix of parameter 2 in the symmetry-adapted basis, tabulated. -/
private def pbpDT2 : Fin 21 → Fin 21 → QSqrt5 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, ⟨3/4, 1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, ⟨1/8, 1/8⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, ⟨1/8, 1/8⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-1/2, -1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-1/2, -1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-5/4, 0⟩, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-5/4, 0⟩, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Rescaled coefficient matrix `S Hᵢ S⁻¹` of parameter 3, tabulated over `ℚ(√5)`. -/
private def pbpHT3 : Fin 21 → Fin 21 → QSqrt5 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, ⟨1/2, 0⟩, 0, 0, ⟨-1/8, 1/8⟩, ⟨-1/2, 0⟩, 0, ⟨-1/8, -1/8⟩, ⟨1/4, -1/4⟩, 0, ⟨-1/8, -1/8⟩, ⟨-1/4, 1/4⟩, 0, ⟨-1/8, 1/8⟩, ⟨1/2, 0⟩],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, ⟨5/8, 1/8⟩, ⟨-1/4, 1/4⟩, 0, ⟨0, 1/4⟩, ⟨-1/4, -1/4⟩, 0, ⟨0, -1/4⟩, ⟨-1/4, -1/4⟩, 0, ⟨-5/8, -1/8⟩, ⟨-1/4, 1/4⟩],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, ⟨-1/2, 0⟩, 0, 0, ⟨1/8, -1/8⟩, ⟨-1/2, 0⟩, 0, ⟨1/8, 1/8⟩, ⟨1/4, -1/4⟩, 0, ⟨1/8, 1/8⟩, ⟨-1/4, 1/4⟩, 0, ⟨1/8, -1/8⟩, ⟨1/2, 0⟩],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, ⟨-5/8, -1/8⟩, ⟨-1/4, 1/4⟩, 0, ⟨0, -1/4⟩, ⟨-1/4, -1/4⟩, 0, ⟨0, 1/4⟩, ⟨-1/4, -1/4⟩, 0, ⟨5/8, 1/8⟩, ⟨-1/4, 1/4⟩],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, ⟨1/2, 0⟩, 0, 0, ⟨-1/2, 0⟩, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, ⟨-5/8, 1/8⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-5/8, 1/8⟩],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, ⟨-1/8, 1/8⟩, ⟨1/4, 0⟩, 0, ⟨1/8, -1/8⟩, ⟨-1/4, 0⟩, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, ⟨-5/4, -1/4⟩, ⟨-1/4, 1/4⟩, 0, ⟨-5/4, -1/4⟩, ⟨-1/4, 1/4⟩, 0, 0, ⟨-5/8, 1/8⟩, 0, 0, 0, 0, 0, ⟨-5/8, 1/8⟩, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, ⟨-1/8, -1/8⟩, ⟨-1/8, 1/8⟩, 0, ⟨1/8, 1/8⟩, ⟨1/8, -1/8⟩, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, ⟨0, -1/2⟩, ⟨-1/4, -1/4⟩, 0, ⟨0, -1/2⟩, ⟨-1/4, -1/4⟩, 0, 0, 0, 0, 0, ⟨-5/8, 1/8⟩, 0, 0, 0, 0, 0, ⟨-5/8, 1/8⟩, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, ⟨-1/8, -1/8⟩, ⟨1/8, -1/8⟩, 0, ⟨1/8, 1/8⟩, ⟨-1/8, 1/8⟩, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0],
    ![0, ⟨0, 1/2⟩, ⟨-1/4, -1/4⟩, 0, ⟨0, 1/2⟩, ⟨-1/4, -1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-5/8, 1/8⟩, 0, 0, 0, 0, 0, ⟨-5/8, 1/8⟩],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, ⟨-1/8, 1/8⟩, ⟨-1/4, 0⟩, 0, ⟨1/8, -1/8⟩, ⟨1/4, 0⟩, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, ⟨5/4, 1/4⟩, ⟨-1/4, 1/4⟩, 0, ⟨5/4, 1/4⟩, ⟨-1/4, 1/4⟩, 0, 0, ⟨-5/8, 1/8⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-5/8, 1/8⟩, 0, 0, 0]]

/-- Coefficient matrix of parameter 3 in the symmetry-adapted basis, tabulated. -/
private def pbpDT3 : Fin 21 → Fin 21 → QSqrt5 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, ⟨-5/4, 1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, ⟨5/8, -3/8⟩, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, ⟨-5/2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, ⟨5/8, -3/8⟩, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, ⟨-5/2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-1/2, 1/2⟩, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨5/4, 0⟩, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-1/2, 1/2⟩, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨5/4, 0⟩, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-1/2, -1/2⟩, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-1/2, -1/2⟩]]

/-- Rescaled coefficient matrix `S Hᵢ S⁻¹` of parameter 4, tabulated over `ℚ(√5)`. -/
private def pbpHT4 : Fin 21 → Fin 21 → QSqrt5 :=
  ![![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, -1, 0, 0, ⟨1/4, -1/4⟩, 0, 0, ⟨1/4, 1/4⟩, 0, 0, ⟨1/4, 1/4⟩, 0, 0, ⟨1/4, -1/4⟩, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-5/4, -1/4⟩, 0, 0, ⟨0, -1/2⟩, 0, 0, ⟨0, 1/2⟩, 0, 0, ⟨5/4, 1/4⟩, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, -1, 0, 0, ⟨1/4, -1/4⟩, 0, 0, ⟨1/4, 1/4⟩, 0, 0, ⟨1/4, 1/4⟩, 0, 0, ⟨1/4, -1/4⟩, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-5/4, -1/4⟩, 0, 0, ⟨0, -1/2⟩, 0, 0, ⟨0, 1/2⟩, 0, 0, ⟨5/4, 1/4⟩, 0, 0],
    ![0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, ⟨1/2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-1/2, 0⟩],
    ![-1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-5/4, -1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨5/4, 1/4⟩, 0, 0],
    ![0, ⟨1/4, -1/4⟩, ⟨-1/2, 0⟩, 0, ⟨1/4, -1/4⟩, ⟨-1/2, 0⟩, 0, 0, ⟨-1/2, 0⟩, 0, 0, 0, 0, 0, ⟨1/2, 0⟩, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, ⟨5/4, 1/4⟩, 0, 0, 0, 0, 0, ⟨-5/4, -1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, 0, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, 0, 0, 0, 0, 0, ⟨-1/2, 0⟩, 0, 0, 0, 0, 0, ⟨1/2, 0⟩, 0, 0, 0],
    ![-1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨5/4, 1/4⟩, 0, 0, 0, 0, 0, ⟨-5/4, -1/4⟩, 0, 0, 0, 0, 0],
    ![0, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, 0, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-1/2, 0⟩, 0, 0, 0, 0, 0, ⟨1/2, 0⟩],
    ![-1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨5/4, 1/4⟩, 0, 0, 0, 0, 0, ⟨-5/4, -1/4⟩, 0, 0],
    ![0, ⟨1/4, -1/4⟩, ⟨1/2, 0⟩, 0, ⟨1/4, -1/4⟩, ⟨1/2, 0⟩, 0, 0, ⟨1/2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-1/2, 0⟩, 0, 0, 0],
    ![-1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, ⟨-5/4, -1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨5/4, 1/4⟩, 0, 0, 0, 0, 0]]

/-- Coefficient matrix of parameter 4 in the symmetry-adapted basis, tabulated. -/
private def pbpDT4 : Fin 21 → Fin 21 → QSqrt5 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, ⟨5/4, 1/4⟩, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, ⟨5/4, 1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, ⟨-5/2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, ⟨5/4, 1/4⟩, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, ⟨5/4, 1/4⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, ⟨-5/2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1/2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1/2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1/2⟩, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1/2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private theorem pbp_left_inverse_q : pbpQT * pbpPT = 1 := by
  decide +kernel

private theorem pbpH_eq1 : (Matrix.of fun x y => pbpHT1 (pbpFlat x) (pbpFlat y)) =
    cageCoeffW pbpAdj pbpG pbpPosT pbpOrbT pbpCl pbpCr 1 0 0 0 := by
  decide +kernel

private theorem pbpD_eq1 : pbpD r5Q (1 : QSqrt5) 0 0 0 =
    Matrix.of fun k l => pbpDT1 (pbpBlockIdx k) (pbpBlockIdx l) := by
  decide +kernel

private theorem pbp_intertwine_q1 :
    (Matrix.of fun x y => pbpHT1 (pbpFlat x) (pbpFlat y)) * pbpPT =
      pbpPT * pbpD r5Q (1 : QSqrt5) 0 0 0 := by
  rw [pbpD_eq1]
  decide +kernel

private theorem pbpH_eq2 : (Matrix.of fun x y => pbpHT2 (pbpFlat x) (pbpFlat y)) =
    cageCoeffW pbpAdj pbpG pbpPosT pbpOrbT pbpCl pbpCr 0 1 0 0 := by
  decide +kernel

private theorem pbpD_eq2 : pbpD r5Q (0 : QSqrt5) 1 0 0 =
    Matrix.of fun k l => pbpDT2 (pbpBlockIdx k) (pbpBlockIdx l) := by
  decide +kernel

private theorem pbp_intertwine_q2 :
    (Matrix.of fun x y => pbpHT2 (pbpFlat x) (pbpFlat y)) * pbpPT =
      pbpPT * pbpD r5Q (0 : QSqrt5) 1 0 0 := by
  rw [pbpD_eq2]
  decide +kernel

private theorem pbpH_eq3 : (Matrix.of fun x y => pbpHT3 (pbpFlat x) (pbpFlat y)) =
    cageCoeffW pbpAdj pbpG pbpPosT pbpOrbT pbpCl pbpCr 0 0 1 0 := by
  decide +kernel

private theorem pbpD_eq3 : pbpD r5Q (0 : QSqrt5) 0 1 0 =
    Matrix.of fun k l => pbpDT3 (pbpBlockIdx k) (pbpBlockIdx l) := by
  decide +kernel

private theorem pbp_intertwine_q3 :
    (Matrix.of fun x y => pbpHT3 (pbpFlat x) (pbpFlat y)) * pbpPT =
      pbpPT * pbpD r5Q (0 : QSqrt5) 0 1 0 := by
  rw [pbpD_eq3]
  decide +kernel

private theorem pbpH_eq4 : (Matrix.of fun x y => pbpHT4 (pbpFlat x) (pbpFlat y)) =
    cageCoeffW pbpAdj pbpG pbpPosT pbpOrbT pbpCl pbpCr 0 0 0 1 := by
  decide +kernel

private theorem pbpD_eq4 : pbpD r5Q (0 : QSqrt5) 0 0 1 =
    Matrix.of fun k l => pbpDT4 (pbpBlockIdx k) (pbpBlockIdx l) := by
  decide +kernel

private theorem pbp_intertwine_q4 :
    (Matrix.of fun x y => pbpHT4 (pbpFlat x) (pbpFlat y)) * pbpPT =
      pbpPT * pbpD r5Q (0 : QSqrt5) 0 0 1 := by
  rw [pbpD_eq4]
  decide +kernel

private lemma pbpA1Block_decomp (βr σ π γ : ℝ) :
    βr • (pbpA1Block (1 : QSqrt5)).map sqrt5Hom +
      σ • (pbpA1Block (0 : QSqrt5)).map sqrt5Hom +
      π • (pbpA1Block (0 : QSqrt5)).map sqrt5Hom +
      γ • (pbpA1Block (0 : QSqrt5)).map sqrt5Hom =
      pbpA1Block βr := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pbpA1Block, map_ofNat, map_div₀, map_neg, map_sub, map_add, map_mul, sqrt5Hom_r5Q] <;> ring

private lemma pbpA2pBlock_decomp (βr σ π γ : ℝ) :
    βr • (pbpA2pBlock (r5Q : QSqrt5) 0 0).map sqrt5Hom +
      σ • (pbpA2pBlock (r5Q : QSqrt5) 1 0).map sqrt5Hom +
      π • (pbpA2pBlock (r5Q : QSqrt5) 0 1).map sqrt5Hom +
      γ • (pbpA2pBlock (r5Q : QSqrt5) 0 0).map sqrt5Hom =
      pbpA2pBlock (Real.sqrt 5) σ π := by
  ext i j; fin_cases i; fin_cases j
  simp [pbpA2pBlock, map_ofNat, map_div₀, map_neg, map_sub, map_add, map_mul, sqrt5Hom_r5Q]
  ring

private lemma pbpE1pBlock_decomp (βr σ π γ : ℝ) :
    βr • (pbpE1pBlock (r5Q : QSqrt5) 1 0 0 0).map sqrt5Hom +
      σ • (pbpE1pBlock (r5Q : QSqrt5) 0 1 0 0).map sqrt5Hom +
      π • (pbpE1pBlock (r5Q : QSqrt5) 0 0 1 0).map sqrt5Hom +
      γ • (pbpE1pBlock (r5Q : QSqrt5) 0 0 0 1).map sqrt5Hom =
      pbpE1pBlock (Real.sqrt 5) βr σ π γ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pbpE1pBlock, map_ofNat, map_div₀, map_neg, map_sub, map_add, map_mul, sqrt5Hom_r5Q] <;> ring

private lemma pbpE2pBlock_decomp (βr σ π γ : ℝ) :
    βr • (pbpE2pBlock (r5Q : QSqrt5) 1 0 0 0).map sqrt5Hom +
      σ • (pbpE2pBlock (r5Q : QSqrt5) 0 1 0 0).map sqrt5Hom +
      π • (pbpE2pBlock (r5Q : QSqrt5) 0 0 1 0).map sqrt5Hom +
      γ • (pbpE2pBlock (r5Q : QSqrt5) 0 0 0 1).map sqrt5Hom =
      pbpE2pBlock (Real.sqrt 5) βr σ π γ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pbpE2pBlock, map_ofNat, map_div₀, map_neg, map_sub, map_add, map_mul, sqrt5Hom_r5Q] <;> ring

private lemma pbpA2ppBlock_decomp (βr σ π γ : ℝ) :
    βr • (pbpA2ppBlock (0 : QSqrt5) 0).map sqrt5Hom +
      σ • (pbpA2ppBlock (0 : QSqrt5) 0).map sqrt5Hom +
      π • (pbpA2ppBlock (1 : QSqrt5) 0).map sqrt5Hom +
      γ • (pbpA2ppBlock (0 : QSqrt5) 1).map sqrt5Hom =
      pbpA2ppBlock π γ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pbpA2ppBlock, map_ofNat, map_div₀, map_neg, map_sub, map_add, map_mul, sqrt5Hom_r5Q] <;> ring

private lemma pbpE1ppBlock_decomp (βr σ π γ : ℝ) :
    βr • (pbpE1ppBlock (r5Q : QSqrt5) 0 0).map sqrt5Hom +
      σ • (pbpE1ppBlock (r5Q : QSqrt5) 1 0).map sqrt5Hom +
      π • (pbpE1ppBlock (r5Q : QSqrt5) 0 1).map sqrt5Hom +
      γ • (pbpE1ppBlock (r5Q : QSqrt5) 0 0).map sqrt5Hom =
      pbpE1ppBlock (Real.sqrt 5) σ π := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pbpE1ppBlock, map_ofNat, map_div₀, map_neg, map_sub, map_add, map_mul, sqrt5Hom_r5Q] <;> ring

private lemma pbpE2ppBlock_decomp (βr σ π γ : ℝ) :
    βr • (pbpE2ppBlock (r5Q : QSqrt5) 0).map sqrt5Hom +
      σ • (pbpE2ppBlock (r5Q : QSqrt5) 0).map sqrt5Hom +
      π • (pbpE2ppBlock (r5Q : QSqrt5) 1).map sqrt5Hom +
      γ • (pbpE2ppBlock (r5Q : QSqrt5) 0).map sqrt5Hom =
      pbpE2ppBlock (Real.sqrt 5) π := by
  ext i j; fin_cases i; fin_cases j
  simp [pbpE2ppBlock, map_ofNat, map_div₀, map_neg, map_sub, map_add, map_mul, sqrt5Hom_r5Q]
  ring

private lemma pbpD_decomp (βr σ π γ : ℝ) :
    βr • (pbpD r5Q (1 : QSqrt5) 0 0 0).map sqrt5Hom + σ • (pbpD r5Q (0 : QSqrt5) 1 0 0).map sqrt5Hom +
      π • (pbpD r5Q (0 : QSqrt5) 0 1 0).map sqrt5Hom +
      γ • (pbpD r5Q (0 : QSqrt5) 0 0 1).map sqrt5Hom = pbpD (Real.sqrt 5) βr σ π γ := by
  simp only [pbpD, fromBlocks_map_decomp, zero_map_decomp, pbpA1Block_decomp,
    pbpA2pBlock_decomp, pbpE1pBlock_decomp, pbpE2pBlock_decomp, pbpA2ppBlock_decomp,
    pbpE1ppBlock_decomp, pbpE2ppBlock_decomp]

private noncomputable def pbpScale (x : Fin 7 × Fin 3) : ℝ := pbpOrbScale x

private noncomputable def pbpScaleInv (x : Fin 7 × Fin 3) : ℝ := (pbpScale x)⁻¹

private lemma pbp_hW (c : Fin 3) : pbpWeight c * pbpWeight c = sqrt5Hom (pbpG c) := by
  unfold pbpWeight pbpG
  split_ifs
  · exact goldenT_mul_self
  · simp

private lemma pbp_hS (x : Fin 7 × Fin 3) : pbpScale x ≠ 0 := by
  unfold pbpScale pbpOrbScale
  split_ifs
  · exact goldenT_ne_zero
  · exact one_ne_zero

private lemma pbp_hl (x : Fin 7 × Fin 3) :
    pbpOrbScale x = (pbpScale x)⁻¹ * sqrt5Hom (pbpCl x) := by
  unfold pbpScale pbpOrbScale pbpCl
  split_ifs
  · rw [← goldenT_mul_self, ← mul_assoc, inv_mul_cancel₀ goldenT_ne_zero, one_mul]
  · simp

private lemma pbp_hr (y : Fin 7 × Fin 3) : pbpOrbScale y = sqrt5Hom (pbpCr y) * pbpScale y := by
  rw [pbpCr, map_one, one_mul, pbpScale]

private noncomputable def pbpHTilde (βr σ π γ : ℝ) : Matrix (Fin 7 × Fin 3) (Fin 7 × Fin 3) ℝ :=
  βr • (Matrix.of fun x y => pbpHT1 (pbpFlat x) (pbpFlat y)).map sqrt5Hom +
    σ • (Matrix.of fun x y => pbpHT2 (pbpFlat x) (pbpFlat y)).map sqrt5Hom +
    π • (Matrix.of fun x y => pbpHT3 (pbpFlat x) (pbpFlat y)).map sqrt5Hom +
    γ • (Matrix.of fun x y => pbpHT4 (pbpFlat x) (pbpFlat y)).map sqrt5Hom

private theorem pbp_conj (βr σ π γ : ℝ) :
    pentagonalBipyramidHamiltonian βr σ π γ =
      diagonal pbpScaleInv * pbpHTilde βr σ π γ * diagonal pbpScale := by
  rw [pentagonalBipyramidHamiltonian, cageMatrix_scaled sqrt5Hom pbpAdj pbpWeight pbpG pbp_hW
    pbpPosT pbpOrbT pbpOrbScale pbpScale pbpCl pbpCr pbp_hS pbp_hl pbp_hr (fun _ _ => rfl) pbpPos
    pbpOrb (fun _ _ => rfl) (fun _ _ _ => rfl), ← pbpH_eq1, ← pbpH_eq2, ← pbpH_eq3, ← pbpH_eq4]
  rfl

private theorem pbp_intertwine_tilde (βr σ π γ : ℝ) :
    pbpHTilde βr σ π γ * pbpPT.map sqrt5Hom = pbpPT.map sqrt5Hom * pbpD (Real.sqrt 5) βr σ π γ := by
  rw [pbpHTilde, ← pbpD_decomp,
    intertwine_map sqrt5Hom _ _ _ _ _ _ _ _ _ pbp_intertwine_q1 pbp_intertwine_q2
      pbp_intertwine_q3 pbp_intertwine_q4]

private lemma pbp_diag_scale_cancel :
    diagonal pbpScale * diagonal pbpScaleInv = (1 : Matrix (Fin 7 × Fin 3) (Fin 7 × Fin 3) ℝ) := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  exact mul_inv_cancel₀ (pbp_hS x)

private theorem pbp_intertwine (βr σ π γ : ℝ) :
    pentagonalBipyramidHamiltonian βr σ π γ * (diagonal pbpScaleInv * pbpPT.map sqrt5Hom) =
      (diagonal pbpScaleInv * pbpPT.map sqrt5Hom) * pbpD (Real.sqrt 5) βr σ π γ := by
  rw [pbp_conj]
  calc diagonal pbpScaleInv * pbpHTilde βr σ π γ * diagonal pbpScale *
        (diagonal pbpScaleInv * pbpPT.map sqrt5Hom)
      = diagonal pbpScaleInv * (pbpHTilde βr σ π γ * pbpPT.map sqrt5Hom) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (diagonal pbpScale), pbp_diag_scale_cancel, Matrix.one_mul]
    _ = _ := by rw [pbp_intertwine_tilde, Matrix.mul_assoc]

private theorem pbp_left_inverse :
    (pbpQT.map sqrt5Hom * diagonal pbpScale) * (diagonal pbpScaleInv * pbpPT.map sqrt5Hom) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal pbpScale), pbp_diag_scale_cancel,
    Matrix.one_mul, ← Matrix.map_mul, pbp_left_inverse_q, Matrix.map_one _ (map_zero _) (map_one _)]

private noncomputable def pbpEquiv : PbpBlocks ≃ Fin 7 × Fin 3 :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sum, Fintype.card_prod])

/-- Bonding counts of the eleven blocks, for any real `r` with `r² = 5` and `11/5 < r < 9/4`. -/
private lemma pbpD_bonding {r βr σ π γ : ℝ} (hr : r ^ 2 = 5) (hrLo : 11 / 5 < r)
    (hrHi : r < 9 / 4) (hRadial : βr < 0) (hPi : π < 0) (hSigma : 0 ≤ σ)
    (hMix : βr * π < 6 * γ ^ 2) (hS : (pbpD r βr σ π γ).charpoly.Splits) :
    bondingCount (pbpD r βr σ π γ) = 8 := by
  have hBP : 0 < βr * π := mul_pos_of_neg_of_neg hRadial hPi
  have hG : 0 < γ ^ 2 := by nlinarith
  simp only [pbpD] at hS ⊢
  obtain ⟨hS1, hS⟩ := splits_of_fromBlocks _ _ hS
  obtain ⟨hS2, hS⟩ := splits_of_fromBlocks _ _ hS
  obtain ⟨hS3, hS⟩ := splits_of_fromBlocks _ _ hS
  obtain ⟨hS4, hS⟩ := splits_of_fromBlocks _ _ hS
  obtain ⟨hS5, hS⟩ := splits_of_fromBlocks _ _ hS
  obtain ⟨hS6, hS⟩ := splits_of_fromBlocks _ _ hS
  obtain ⟨hS7, hS⟩ := splits_of_fromBlocks _ _ hS
  obtain ⟨hS8, hS⟩ := splits_of_fromBlocks _ _ hS
  obtain ⟨hS9, hS⟩ := splits_of_fromBlocks _ _ hS
  obtain ⟨-, -⟩ := splits_of_fromBlocks _ _ hS
  have hA1 : bondingCount (pbpA1Block βr) = 1 := by
    refine bondingCount_two_of_det_neg _ hS1 ?_
    simp [pbpA1Block, Matrix.det_fin_two_of]
    nlinarith [mul_pos_of_neg_of_neg hRadial hRadial]
  have hA2p : bondingCount (pbpA2pBlock r σ π) = 0 := by
    rw [pbpA2pBlock, bondingCount_diagonal]
    have hPos : ¬ (σ * (r + 3) - π * (5 - r)) / 4 < 0 := by
      nlinarith [mul_nonneg hSigma (by linarith : (0 : ℝ) ≤ r + 3),
        mul_pos (neg_pos.mpr hPi) (by linarith : (0 : ℝ) < 5 - r)]
    simp [hPos]
  have hE1p : bondingCount (pbpE1pBlock r βr σ π γ) = 1 := by
    refine bondingCount_three_of_det_neg_minorSum_neg _ hS3 ?_ ?_
    · have hVal : (pbpE1pBlock r βr σ π γ).det =
          5 * (4 * βr * π ^ 2 * (1 - r) + γ ^ 2 * (7 * π * r + 15 * π - r * σ - σ)) / 8 := by
        simp [pbpE1pBlock, Matrix.det_fin_three]
        ring
      have hB : 0 < 4 * βr * π * (1 - r) + γ ^ 2 * (15 + 7 * r) := by
        nlinarith [mul_nonneg hBP.le (by linarith : (0 : ℝ) ≤ 9 / 4 - r),
          mul_nonneg hG.le (by linarith : (0 : ℝ) ≤ r - 11 / 5)]
      have hNeg := mul_neg_of_neg_of_pos hPi hB
      have hT3 : 0 ≤ γ ^ 2 * (1 + r) * σ :=
        mul_nonneg (mul_nonneg hG.le (by linarith)) hSigma
      rw [hVal]
      nlinarith
    · have hVal : principalMinorSum3 (pbpE1pBlock r βr σ π γ) =
          βr * (2 * π * r - 5 * π + σ) / 4 - 5 * γ ^ 2 * (r + 11) / 8 - 5 * π ^ 2 := by
        simp [principalMinorSum3, pbpE1pBlock]
        linear_combination (-3 * βr * π / 16 + βr * σ / 16 - γ ^ 2 / 16) * hr
      rw [hVal]
      nlinarith [mul_pos hBP (by linarith : (0 : ℝ) < 5 - 2 * r),
        mul_nonneg (neg_nonneg.mpr hRadial.le) hSigma,
        mul_nonneg hG.le (by linarith : (0 : ℝ) ≤ r + 11), mul_pos_of_neg_of_neg hPi hPi]
  have hE2p : bondingCount (pbpE2pBlock r βr σ π γ) = 1 := by
    refine bondingCount_two_of_det_neg _ hS5 ?_
    have hVal : (pbpE2pBlock r βr σ π γ).det =
        (βr * (-π * r - 5 * π + 3 * r * σ + 7 * σ) - 10 * γ ^ 2) / 8 := by
      simp [pbpE2pBlock, Matrix.det_fin_two_of]
      linear_combination (-βr * π / 8 + βr * σ / 8 - γ ^ 2 / 4) * hr
    have hBr : 0 < -π * r - 5 * π + 3 * r * σ + 7 * σ := by
      nlinarith [mul_pos (neg_pos.mpr hPi) (by linarith : (0 : ℝ) < r + 5),
        mul_nonneg hSigma (by linarith : (0 : ℝ) ≤ 3 * r + 7)]
    rw [hVal]
    nlinarith [mul_neg_of_neg_of_pos hRadial hBr]
  have hA2pp : bondingCount (pbpA2ppBlock π γ) = 1 := by
    refine bondingCount_two_of_det_neg _ hS7 ?_
    simp [pbpA2ppBlock, Matrix.det_fin_two_of]
    nlinarith
  have hE1pp : bondingCount (pbpE1ppBlock r σ π) = 1 := by
    refine bondingCount_two_of_det_neg _ hS8 ?_
    simp [pbpE1ppBlock, Matrix.det_fin_two_of]
    nlinarith [mul_pos_of_neg_of_neg (by linarith : π - σ < 0) (by linarith : π - σ < 0)]
  have hE2pp : bondingCount (pbpE2ppBlock r π) = 0 := by
    rw [pbpE2ppBlock, bondingCount_diagonal]
    simp
    nlinarith [mul_pos (neg_pos.mpr hPi) (by linarith : (0 : ℝ) < 1 + r)]
  simp [bondingCount_fromBlocks, hA1, hA2p, hE1p, hE2p, hA2pp, hE1pp, hE2pp]

/-- **Pentagonal-bipyramidal closo count.** In the geometric skeletal Hückel model of the
pentagonal bipyramid, with `βr < 0`, `π < 0`, `σ ≥ 0` and `βr π < 6 γ²`, exactly `8 = n + 1` of
the 21 skeletal levels are bonding. -/
theorem pentagonalBipyramid_eight_bonding {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hSigma : 0 ≤ σ) (hMix : βr * π < 6 * γ ^ 2) :
    bondingCount (pentagonalBipyramidHamiltonian βr σ π γ) = 8 := by
  have hChar := charpoly_eq_of_intertwine _ _ _ _ pbpEquiv pbp_left_inverse
    (pbp_intertwine βr σ π γ)
  have hS : (pbpD (Real.sqrt 5) βr σ π γ).charpoly.Splits := by
    rw [← hChar]; exact (pentagonalBipyramid_isHermitian βr σ π γ).splits_charpoly
  have hr : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr0 := Real.sqrt_nonneg 5
  have hEq : bondingCount (pentagonalBipyramidHamiltonian βr σ π γ) =
      bondingCount (pbpD (Real.sqrt 5) βr σ π γ) := by
    unfold bondingCount; rw [hChar]
  rw [hEq]
  exact pbpD_bonding hr (by nlinarith) (by nlinarith) hRadial hPi hSigma hMix hS

/-- **`B₇H₇²⁻`.** If the skeletal electrons of `B₇H₇^q` exactly fill the bonding levels of the
geometric pentagonal-bipyramid model, then `q = -2`. -/
theorem pentagonalBipyramid_borane_dianion {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hSigma : 0 ≤ σ) (hMix : βr * π < 6 * γ ^ 2) (charge : ℤ)
    (hClosedShell : skeletalElectrons 7 0 0 charge =
      2 * (bondingCount (pentagonalBipyramidHamiltonian βr σ π γ) : ℤ)) :
    charge = -2 := by
  rw [pentagonalBipyramid_eight_bonding hRadial hPi hSigma hMix] at hClosedShell
  simp only [skeletalElectrons] at hClosedShell
  push_cast at hClosedShell
  linarith

/-- **`C₂B₅H₇`.** A dicarbaborane `C₂B₅H₇^q` whose skeletal electrons exactly fill the bonding
levels of the pentagonal-bipyramid model is neutral. -/
theorem pentagonalBipyramid_carborane_neutral {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hSigma : 0 ≤ σ) (hMix : βr * π < 6 * γ ^ 2) (charge : ℤ)
    (hClosedShell : skeletalElectrons 5 2 0 charge =
      2 * (bondingCount (pentagonalBipyramidHamiltonian βr σ π γ) : ℤ)) :
    charge = 0 := by
  rw [pentagonalBipyramid_eight_bonding hRadial hPi hSigma hMix] at hClosedShell
  simp only [skeletalElectrons] at hClosedShell
  push_cast at hClosedShell
  linarith

end Coelestis.Inorganic
