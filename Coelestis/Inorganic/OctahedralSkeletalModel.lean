import Coelestis.Inorganic.SkeletalElectronPairs

/-!
# Polyhedral skeletal electron pair (Wade–Mingos) rules: geometric octahedral model (IC-09)

**The empirical rule.** Wade (1971) and Mingos (1972): a closo cage with `n` vertices has
`n + 1` skeletal electron pairs; for the octahedron, `B₆H₆²⁻` has `7` pairs. The structural rule
itself is empirical and is not formalized.

**What is formalized (theoretical model).** A geometric Hückel model of the octahedral cage
with no assumed decoupling. Vertices sit at `±e_x, ±e_y, ±e_z`; each carries one inward radial
hybrid and two tangential `p` orbitals. Edge-sharing vertices interact through Slater–Koster
integrals: radial–radial `βr`, radial–tangential `γ` (so radial–tangential mixing is included),
tangential `ppσ = σ` and `ppπ = π`; antipodal vertices do not interact; all on-site energies are
the common Coulomb integral (zero). A level is bonding when its energy is negative.

Derived (`octahedron_seven_bonding`): for every `βr < 0`, `π < 0`, `γ ≠ 0`, `σ ≠ π` (an open,
nonempty region) the 18 × 18 Hamiltonian has exactly `7 = n + 1` bonding levels. The proof
exhibits an explicit symmetry-adapted basis (the `O_h` blocks: radial `a1g + eg + t1u`,
tangential `t1u + t2g + t1g + t2u`) with an explicit left inverse, checks `H P = P D` entry by
entry, and counts negative roots block by block: `a1g` at `4βr`, `eg` at `-2βr`, tangential
levels at `-2π`, `π - σ`, `σ - π` (three each), and three `t1u` radial–tangential 2 × 2 blocks
with determinant `-8γ²`, each contributing one bonding level. Without mixing (`γ = 0`) the radial
`t1u` level is nonbonding; the closo count needs `γ ≠ 0`.

General tools proved here: similarity invariance of the bonding count, counts for diagonal
blocks and for 2 × 2, 3 × 3 and 4 × 4 blocks with real spectrum from the signs of determinant
and trace.

Not covered: other deltahedra (trigonal or pentagonal bipyramid, icosahedron), unequal on-site
energies of radial and tangential orbitals, non-nearest-neighbour couplings, overlap
(non-orthogonal basis), and the structural prediction of cage shape.

Catalogue id: IC-09. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open Matrix Polynomial

/-- Similar matrices (through an explicit left inverse) have the same characteristic polynomial. -/
theorem charpoly_eq_of_intertwine {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (H : Matrix ι ι ℝ) (D : Matrix κ κ ℝ) (P : Matrix ι κ ℝ)
    (Q : Matrix κ ι ℝ) (e : κ ≃ ι) (hLeft : Q * P = 1) (hInt : H * P = P * D) :
    H.charpoly = D.charpoly := by
  have hRight : P * Q = 1 := (mul_eq_one_comm_of_equiv e).mp hLeft
  have hD : Q * (H * P) = D := by rw [hInt, ← Matrix.mul_assoc, hLeft, Matrix.one_mul]
  have hH : H * P * Q = H := by rw [Matrix.mul_assoc, hRight, Matrix.mul_one]
  have hcomm := charpoly_mul_comm' Q (H * P)
  rw [hD, hH, Fintype.card_congr e] at hcomm
  exact (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hcomm).symm

/-- Bonding count of a diagonal Hamiltonian: the number of negative diagonal entries. -/
theorem bondingCount_diagonal {k : ℕ} (d : Fin k → ℝ) :
    bondingCount (diagonal d) = (Finset.univ.filter fun i => d i < 0).card := by
  unfold bondingCount
  rw [charpoly_diagonal, Polynomial.roots_prod _ _ (by
    simp [Finset.prod_ne_zero_iff, X_sub_C_ne_zero])]
  simp [Finset.card]

private lemma prod_pos_iff_even {s : Multiset ℝ} (hNZ : ∀ x ∈ s, x ≠ 0) :
    0 < s.prod ↔ Even (s.countP (· < 0)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := hNZ a (Multiset.mem_cons_self a s)
    have ih' := ih (fun x hx => hNZ x (Multiset.mem_cons_of_mem hx))
    have hP : s.prod ≠ 0 :=
      Multiset.prod_ne_zero (fun h0 => hNZ 0 (Multiset.mem_cons_of_mem h0) rfl)
    rw [Multiset.prod_cons, Multiset.countP_cons]
    rcases lt_or_gt_of_ne ha with h | h
    · rw [show (if a < 0 then 1 else 0) = 1 by simp [h], Nat.even_add_one, ← ih']
      constructor
      · intro hpos hsp
        nlinarith [mul_neg_of_neg_of_pos h hsp]
      · intro hn
        have hneg : s.prod < 0 := lt_of_le_of_ne (not_lt.mp hn) hP
        nlinarith [mul_pos_of_neg_of_neg h hneg]
    · rw [show (if a < 0 then 1 else 0) = 0 by simp [not_lt.mpr h.le], add_zero, ← ih']
      constructor
      · intro hpos
        by_contra hn
        have hneg : s.prod < 0 := lt_of_le_of_ne (not_lt.mp hn) hP
        nlinarith [mul_neg_of_pos_of_neg h hneg]
      · intro hp
        exact mul_pos h hp

private lemma sum_pos_of_pos {s : Multiset ℝ} (hPos : ∀ x ∈ s, 0 < x) (hNe : s ≠ 0) :
    0 < s.sum := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hNe
  exact lt_of_lt_of_le (hPos a ha)
    (Multiset.single_le_sum (fun x hx => (hPos x hx).le) a ha)

private lemma roots_facts {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hS : A.charpoly.Splits) :
    Multiset.card A.charpoly.roots = k ∧ A.det = A.charpoly.roots.prod ∧
      A.trace = A.charpoly.roots.sum := by
  refine ⟨?_, det_eq_prod_roots_charpoly_of_splits hS, trace_eq_sum_roots_charpoly_of_splits hS⟩
  rw [splits_iff_card_roots.mp hS, charpoly_natDegree_eq_dim, Fintype.card_fin]

private lemma roots_ne_zero_of_det {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hS : A.charpoly.Splits) (hDet : A.det ≠ 0) : ∀ x ∈ A.charpoly.roots, x ≠ 0 := by
  intro x hx h0
  subst h0
  rw [(roots_facts A hS).2.1, Multiset.prod_eq_zero hx] at hDet
  exact hDet rfl

/-- A 2 × 2 block with real spectrum and negative determinant has one bonding level. -/
theorem bondingCount_two_of_det_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (hS : A.charpoly.Splits)
    (hDet : A.det < 0) : bondingCount A = 1 := by
  obtain ⟨hCard, hProd, -⟩ := roots_facts A hS
  have hNZ := roots_ne_zero_of_det A hS hDet.ne
  have hOdd : ¬ Even (A.charpoly.roots.countP (· < 0)) := by
    rw [← prod_pos_iff_even hNZ, ← hProd]; exact not_lt.mpr hDet.le
  have hLe := Multiset.countP_le_card (· < 0) A.charpoly.roots
  unfold bondingCount
  rw [Nat.even_iff] at hOdd
  omega

/-- A 3 × 3 block with real spectrum, positive determinant and negative trace has two bonding
levels. -/
theorem bondingCount_three_of_det_pos_trace_neg (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : A.charpoly.Splits) (hDet : 0 < A.det) (hTr : A.trace < 0) : bondingCount A = 2 := by
  obtain ⟨hCard, hProd, hSum⟩ := roots_facts A hS
  have hNZ := roots_ne_zero_of_det A hS hDet.ne'
  have hEven : Even (A.charpoly.roots.countP (· < 0)) := by
    rw [← prod_pos_iff_even hNZ, ← hProd]; exact hDet
  have hLe := Multiset.countP_le_card (· < 0) A.charpoly.roots
  have hNe : A.charpoly.roots.countP (· < 0) ≠ 0 := by
    intro h0
    have hAll := Multiset.countP_eq_zero.mp h0
    have : 0 ≤ A.charpoly.roots.sum := Multiset.sum_nonneg (fun x hx => not_lt.mp (hAll x hx))
    linarith
  unfold bondingCount
  rw [Nat.even_iff] at hEven
  omega

/-- A 4 × 4 block with real spectrum, positive determinant and zero trace has two bonding
levels. -/
theorem bondingCount_four_of_det_pos_trace_zero (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hS : A.charpoly.Splits) (hDet : 0 < A.det) (hTr : A.trace = 0) : bondingCount A = 2 := by
  obtain ⟨hCard, hProd, hSum⟩ := roots_facts A hS
  have hNZ := roots_ne_zero_of_det A hS hDet.ne'
  have hEven : Even (A.charpoly.roots.countP (· < 0)) := by
    rw [← prod_pos_iff_even hNZ, ← hProd]; exact hDet
  have hLe := Multiset.countP_le_card (· < 0) A.charpoly.roots
  have hNeZero : A.charpoly.roots ≠ 0 := by
    intro h0; rw [h0] at hCard; simp at hCard
  have hNe : A.charpoly.roots.countP (· < 0) ≠ 0 := by
    intro h0
    have hAll := Multiset.countP_eq_zero.mp h0
    have : 0 < A.charpoly.roots.sum := sum_pos_of_pos
      (fun x hx => lt_of_le_of_ne (not_lt.mp (hAll x hx)) (hNZ x hx).symm) hNeZero
    linarith
  have hNe4 : A.charpoly.roots.countP (· < 0) ≠ 4 := by
    intro h4
    have hAll := Multiset.countP_eq_card.mp (h4.trans hCard.symm)
    have hPos : 0 < (A.charpoly.roots.map Neg.neg).sum := sum_pos_of_pos
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        exact neg_pos.mpr (hAll y hy))
      (by simpa using hNeZero)
    rw [Multiset.sum_map_neg, Multiset.map_id'] at hPos
    linarith
  unfold bondingCount
  rw [Nat.even_iff] at hEven
  omega

/-- Vertex positions of the regular octahedron: `±e_x`, `±e_y`, `±e_z` (unit edge scale
`√2`). -/
def octPos : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- Direction of orbital `a` at vertex `i`: `a = 0` is the inward radial hybrid (`-octPos i`),
`a = 1, 2` are the two tangential `p` orbitals along the coordinate axes perpendicular to the
vertex. -/
def octOrb : Fin 6 → Fin 3 → Fin 3 → ℤ :=
  ![![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, -1, 0], ![0, 0, 1], ![1, 0, 0]],
    ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]],
    ![![0, 0, -1], ![1, 0, 0], ![0, 1, 0]],
    ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]]

/-- Dot product of integer 3-vectors. -/
def dot3 (u v : Fin 3 → ℤ) : ℤ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Slater–Koster-type Hückel matrix element between orbital `a` at vertex `i` and orbital `b` at
vertex `j`. Only edge-sharing vertices (orthogonal position vectors) interact. Radial–radial:
`βr`. Radial–tangential: `γ` times the cosine between the hybrid direction and the `p` axis
(`γ` is the `spσ` integral divided by `√2`). Tangential–tangential: `σ` times the product of
the projections on the edge direction plus `π` times the perpendicular remainder (`ppσ`, `ppπ`).
All on-site energies equal the common Coulomb integral, taken as zero. -/
noncomputable def octEntry (βr σ π γ : ℝ) (i : Fin 6) (a : Fin 3) (j : Fin 6) (b : Fin 3) :
    ℝ :=
  if dot3 (octPos i) (octPos j) = 0 then
    if a = 0 ∧ b = 0 then βr
    else if a = 0 ∨ b = 0 then γ * (dot3 (octOrb i a) (octOrb j b) : ℝ)
    else
      let mΔ : ℝ := dot3 (octOrb i a) (octPos j - octPos i)
      let nΔ : ℝ := dot3 (octOrb j b) (octPos j - octPos i)
      σ * (mΔ * nΔ / 2) + π * ((dot3 (octOrb i a) (octOrb j b) : ℝ) - mΔ * nΔ / 2)
  else 0

/-- Geometric skeletal Hückel Hamiltonian of an octahedral `B₆` cage: 18 orbitals indexed by
(vertex, orbital). -/
noncomputable def octahedronHamiltonian (βr σ π γ : ℝ) :
    Matrix (Fin 6 × Fin 3) (Fin 6 × Fin 3) ℝ :=
  Matrix.of fun x y => octEntry βr σ π γ x.1 x.2 y.1 y.2

private def octDiagCols : Fin 12 → Fin 6 → Fin 3 → ℤ :=
  ![![![1, 0, 0], ![1, 0, 0], ![1, 0, 0], ![1, 0, 0], ![1, 0, 0], ![1, 0, 0]],
    ![![-1, 0, 0], ![-1, 0, 0], ![1, 0, 0], ![1, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![-1, 0, 0], ![-1, 0, 0], ![-1, 0, 0], ![-1, 0, 0], ![2, 0, 0], ![2, 0, 0]],
    ![![0, 0, -1], ![0, 0, -1], ![0, 1, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, -1], ![0, 0, -1], ![0, 1, 0], ![0, 1, 0]],
    ![![0, -1, 0], ![0, -1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 1], ![0, 0, 1]],
    ![![0, -1, 0], ![0, 1, 0], ![0, 0, -1], ![0, 0, 1], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, -1], ![0, 0, 1], ![0, 0, 0], ![0, 0, 0], ![0, -1, 0], ![0, 1, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, -1, 0], ![0, 1, 0], ![0, 0, -1], ![0, 0, 1]],
    ![![0, 1, 0], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 1], ![0, 0, -1], ![0, 0, 0], ![0, 0, 0], ![0, -1, 0], ![0, 1, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]]
private def octPairCols : Fin 6 → Fin 6 → Fin 3 → ℤ :=
  ![![![1, 0, 0], ![-1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, -1], ![0, 0, -1], ![0, -1, 0], ![0, -1, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, -1, 0], ![0, -1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, -1], ![0, 0, -1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![-1, 0, 0]],
    ![![0, 0, -1], ![0, 0, -1], ![0, -1, 0], ![0, -1, 0], ![0, 0, 0], ![0, 0, 0]]]

private abbrev OctBlocks := Fin 12 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2))

private def octCol : OctBlocks → Fin 6 → Fin 3 → ℤ
  | Sum.inl k => octDiagCols k
  | Sum.inr (Sum.inl k) => octPairCols ⟨k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inl k)) => octPairCols ⟨2 + k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr k)) => octPairCols ⟨4 + k, by omega⟩

private def octP : Matrix (Fin 6 × Fin 3) OctBlocks ℝ :=
  Matrix.of fun x k => (octCol k x.1 x.2 : ℝ)

private noncomputable def octPairBlock (π γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 4 * γ; 2 * γ, 2 * π]

private noncomputable def octD (βr σ π γ : ℝ) : Matrix OctBlocks OctBlocks ℝ :=
  Matrix.fromBlocks
    (diagonal ![4 * βr, -2 * βr, -2 * βr, -2 * π, -2 * π, -2 * π, π - σ, π - σ, π - σ,
      σ - π, σ - π, σ - π]) 0 0
    (Matrix.fromBlocks (octPairBlock π γ) 0 0
      (Matrix.fromBlocks (octPairBlock π γ) 0 0 (octPairBlock π γ)))

set_option maxHeartbeats 4000000 in
private theorem oct_intertwine (βr σ π γ : ℝ) :
    octahedronHamiltonian βr σ π γ * octP = octP * octD βr σ π γ := by
  ext ⟨i, a⟩ k
  rcases k with k | k | k | k <;> fin_cases i <;> fin_cases a <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_succ,
      octahedronHamiltonian, octEntry, octP, octCol, octD, octPairBlock, octPos, octOrb, dot3,
      octDiagCols, octPairCols, Matrix.diagonal_apply] <;> ring

private def octNorm : OctBlocks → ℝ
  | Sum.inl k => ![6, 4, 12, 4, 4, 4, 4, 4, 4, 4, 4, 4] k
  | Sum.inr (Sum.inl k) => ![2, 4] k
  | Sum.inr (Sum.inr (Sum.inl k)) => ![2, 4] k
  | Sum.inr (Sum.inr (Sum.inr k)) => ![2, 4] k

private noncomputable def octQ : Matrix OctBlocks (Fin 6 × Fin 3) ℝ :=
  Matrix.of fun k x => (octCol k x.1 x.2 : ℝ) / octNorm k

set_option maxHeartbeats 4000000 in
private theorem oct_left_inverse : octQ * octP = 1 := by
  ext k l
  rcases k with k | k | k | k <;> rcases l with l | l | l | l <;> fin_cases k <;> fin_cases l <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, octQ, octP, octCol,
      octNorm, octDiagCols, octPairCols] <;> norm_num

/-- The dot product is symmetric. -/
theorem dot3_comm (u v : Fin 3 → ℤ) : dot3 u v = dot3 v u := by
  unfold dot3; ring

/-- The geometric matrix elements are symmetric under exchange of the two orbitals. -/
theorem octEntry_symm (βr σ π γ : ℝ) (i : Fin 6) (a : Fin 3) (j : Fin 6) (b : Fin 3) :
    octEntry βr σ π γ i a j b = octEntry βr σ π γ j b i a := by
  have hSwap : ∀ u : Fin 3 → ℤ,
      dot3 u (octPos i - octPos j) = -dot3 u (octPos j - octPos i) := by
    intro u; unfold dot3; simp only [Pi.sub_apply]; ring
  simp only [octEntry, dot3_comm (octPos i) (octPos j), dot3_comm (octOrb i a) (octOrb j b),
    hSwap, and_comm, or_comm]
  split_ifs <;> push_cast <;> ring

/-- The octahedral skeletal Hamiltonian is real symmetric. -/
theorem octahedron_isHermitian (βr σ π γ : ℝ) :
    (octahedronHamiltonian βr σ π γ).IsHermitian := by
  ext x y
  simp [octahedronHamiltonian, octEntry_symm]

private noncomputable def octEquiv : OctBlocks ≃ Fin 6 × Fin 3 :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sum, Fintype.card_prod])

/-- **Octahedral closo count.** In the geometric skeletal Hückel model of the octahedron, with
`βr < 0`, `π < 0`, `γ ≠ 0` and `σ ≠ π`, exactly `7 = n + 1` of the 18 skeletal levels are
bonding. -/
theorem octahedron_seven_bonding {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigmaPi : σ ≠ π) :
    bondingCount (octahedronHamiltonian βr σ π γ) = 7 := by
  have hChar := charpoly_eq_of_intertwine _ _ octP octQ octEquiv oct_left_inverse
    (oct_intertwine βr σ π γ)
  have hS : (octD βr σ π γ).charpoly.Splits := by
    rw [← hChar]; exact (octahedron_isHermitian βr σ π γ).splits_charpoly
  have hBlock : (octPairBlock π γ).charpoly.Splits := by
    refine hS.of_dvd (octD βr σ π γ).charpoly_monic.ne_zero ?_
    simp only [octD, charpoly_fromBlocks_zero₁₂]
    exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
  have hDet : (octPairBlock π γ).det < 0 := by
    simp [octPairBlock, Matrix.det_fin_two_of]
    nlinarith [sq_pos_of_ne_zero hMix]
  have hTwo := bondingCount_two_of_det_neg _ hBlock hDet
  have hEq : bondingCount (octahedronHamiltonian βr σ π γ) = bondingCount (octD βr σ π γ) := by
    unfold bondingCount; rw [hChar]
  rw [hEq, octD, bondingCount_fromBlocks, bondingCount_fromBlocks, bondingCount_fromBlocks,
    hTwo, bondingCount_diagonal]
  rcases lt_or_gt_of_ne hSigmaPi with h | h
  · have hSet : (Finset.univ.filter fun i => (![4 * βr, -2 * βr, -2 * βr, -2 * π, -2 * π,
        -2 * π, π - σ, π - σ, π - σ, σ - π, σ - π, σ - π] : Fin 12 → ℝ) i < 0) =
        {0, 9, 10, 11} := by
      ext i
      fin_cases i <;> simp <;> linarith
    rw [hSet]
    rfl
  · have hSet : (Finset.univ.filter fun i => (![4 * βr, -2 * βr, -2 * βr, -2 * π, -2 * π,
        -2 * π, π - σ, π - σ, π - σ, σ - π, σ - π, σ - π] : Fin 12 → ℝ) i < 0) =
        {0, 6, 7, 8} := by
      ext i
      fin_cases i <;> simp <;> linarith
    rw [hSet]
    rfl

/-- **`B₆H₆²⁻`.** If the skeletal electrons of `B₆H₆^q` exactly fill the bonding levels of the
geometric octahedral model, then `q = -2`. -/
theorem octahedron_borane_dianion {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigmaPi : σ ≠ π) (charge : ℤ)
    (hClosedShell : skeletalElectrons 6 0 0 charge =
      2 * (bondingCount (octahedronHamiltonian βr σ π γ) : ℤ)) :
    charge = -2 := by
  rw [octahedron_seven_bonding hRadial hPi hMix hSigmaPi] at hClosedShell
  simp only [skeletalElectrons] at hClosedShell
  push_cast at hClosedShell
  linarith

end Coelestis.Inorganic
