import Coelestis.Inorganic.OctahedralSkeletalModel

/-!
# Polyhedral skeletal electron pair (Wade–Mingos) rules: nido square pyramid (IC-09)

**The empirical rule.** Wade (1971) and Mingos (1972): a nido cage with `n` vertices (a closo
deltahedron with `n + 1` vertices minus one vertex) has `n + 2` skeletal electron pairs; for the
square pyramid, `B₅H₉` has `7` pairs, the same number as its octahedral closo parent. The
structural rule is empirical and is not formalized.

**What is formalized (theoretical model).** The geometric skeletal Hückel model of
`OctahedralSkeletalModel` restricted to the five vertices `±e_x, ±e_y, +e_z`: the vertex `-e_z`
and its three orbitals are deleted and every remaining matrix element is unchanged
(`pyramidHamiltonian_eq_submatrix`). No parent hypothesis is assumed.

Derived (`squarePyramid_seven_bonding`): in the same parameter region as the octahedron
(`βr < 0`, `π < 0`, `γ ≠ 0`, `σ ≠ π`) the 15 × 15 Hamiltonian has exactly `7 = n + 2` bonding
levels, so the nido cage keeps the bonding count of its closo parent
(`squarePyramid_keeps_parent_count`), and a neutral closed-shell `B₅H_(5+h)` has `h = 4`
(`B₅H₉`). The proof uses an explicit `C₄ᵥ`-adapted basis: four one-dimensional levels
`-2βr`, `-2π`, `π - σ`, `σ - π`; an `a₁` 3 × 3 block with trace `2βr + 2π < 0` and determinant
`-8βr(βr π + γ²) > 0` (two bonding levels); and two `e` 4 × 4 blocks with trace `0` and
determinant `2γ²(π - σ)² > 0` (two bonding levels each).

Not covered: arachno cages, other nido cages, positions of the bridging hydrogens, relaxation
of the geometry or of the parameters on vertex removal, and the structural prediction itself.

Catalogue id: IC-09. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open Matrix Polynomial

/-- The five square-pyramid vertices as octahedral vertices: `+e_x, -e_x, +e_y, -e_y, +e_z`. -/
def pyrSite : Fin 5 → Fin 6 := ![0, 1, 2, 3, 4]

/-- Skeletal Hückel Hamiltonian of the square pyramid: the octahedral matrix elements between
the 15 orbitals of the remaining five vertices. -/
noncomputable def pyramidHamiltonian (βr σ π γ : ℝ) :
    Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 3) ℝ :=
  Matrix.of fun x y => octEntry βr σ π γ (pyrSite x.1) x.2 (pyrSite y.1) y.2

/-- The square-pyramid Hamiltonian is the octahedral one with the vertex `-e_z` deleted. -/
theorem pyramidHamiltonian_eq_submatrix (βr σ π γ : ℝ) :
    pyramidHamiltonian βr σ π γ = (octahedronHamiltonian βr σ π γ).submatrix
      (fun x => (pyrSite x.1, x.2)) (fun x => (pyrSite x.1, x.2)) := rfl

/-- The square-pyramid Hamiltonian is real symmetric. -/
theorem pyramid_isHermitian (βr σ π γ : ℝ) : (pyramidHamiltonian βr σ π γ).IsHermitian := by
  rw [pyramidHamiltonian_eq_submatrix]
  exact (octahedron_isHermitian βr σ π γ).submatrix _

private def pyrDiagCols : Fin 4 → Fin 5 → Fin 3 → ℤ :=
  ![![![-1, 0, 0], ![-1, 0, 0], ![1, 0, 0], ![1, 0, 0], ![0, 0, 0]],
    ![![0, 0, -1], ![0, 0, -1], ![0, 1, 0], ![0, 1, 0], ![0, 0, 0]],
    ![![0, -1, 0], ![0, 1, 0], ![0, 0, -1], ![0, 0, 1], ![0, 0, 0]],
    ![![0, 1, 0], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1], ![0, 0, 0]]]

private def pyrA1Cols : Fin 3 → Fin 5 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0]],
    ![![1, 0, 0], ![1, 0, 0], ![1, 0, 0], ![1, 0, 0], ![0, 0, 0]],
    ![![0, 0, 1], ![0, 0, 1], ![0, 1, 0], ![0, 1, 0], ![0, 0, 0]]]

private def pyrECols : Fin 8 → Fin 5 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 1, 0]],
    ![![1, 0, 0], ![-1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 1], ![0, 0, -1], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1], ![0, 0, 1], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 0]],
    ![![0, 1, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]

private abbrev PyrBlocks := Fin 4 ⊕ (Fin 3 ⊕ (Fin 4 ⊕ Fin 4))

private def pyrCol : PyrBlocks → Fin 5 → Fin 3 → ℤ
  | Sum.inl k => pyrDiagCols k
  | Sum.inr (Sum.inl k) => pyrA1Cols k
  | Sum.inr (Sum.inr (Sum.inl k)) => pyrECols ⟨k, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr k)) => pyrECols ⟨4 + k, by omega⟩

private def pyrP : Matrix (Fin 5 × Fin 3) PyrBlocks ℝ :=
  Matrix.of fun x k => (pyrCol k x.1 x.2 : ℝ)

private noncomputable def pyrA1Block (βr π γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 4 * βr, -4 * γ; βr, 2 * βr, 0; -γ, 0, 2 * π]

private noncomputable def pyrEBlock (σ π γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -2 * γ, π - σ, 2 * π; -γ, 0, 0, -2 * γ; (π - σ) / 2, 0, 0, 0; π, -2 * γ, 0, 0]

private noncomputable def pyrD (βr σ π γ : ℝ) : Matrix PyrBlocks PyrBlocks ℝ :=
  Matrix.fromBlocks (diagonal ![-2 * βr, -2 * π, π - σ, σ - π]) 0 0
    (Matrix.fromBlocks (pyrA1Block βr π γ) 0 0
      (Matrix.fromBlocks (pyrEBlock σ π γ) 0 0 (pyrEBlock σ π γ)))

set_option maxHeartbeats 4000000 in
private theorem pyr_intertwine (βr σ π γ : ℝ) :
    pyramidHamiltonian βr σ π γ * pyrP = pyrP * pyrD βr σ π γ := by
  ext ⟨i, a⟩ k
  rcases k with k | k | k | k <;> fin_cases i <;> fin_cases a <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_succ,
      pyramidHamiltonian, pyrSite, octEntry, pyrP, pyrCol, pyrD, pyrA1Block, pyrEBlock, octPos,
      octOrb, dot3, pyrDiagCols, pyrA1Cols, pyrECols, Matrix.diagonal_apply] <;> ring

private def pyrNorm : PyrBlocks → ℝ
  | Sum.inl k => ![4, 4, 4, 4] k
  | Sum.inr (Sum.inl k) => ![1, 4, 4] k
  | Sum.inr (Sum.inr (Sum.inl k)) => ![1, 2, 2, 2] k
  | Sum.inr (Sum.inr (Sum.inr k)) => ![1, 2, 2, 2] k

private noncomputable def pyrQ : Matrix PyrBlocks (Fin 5 × Fin 3) ℝ :=
  Matrix.of fun k x => (pyrCol k x.1 x.2 : ℝ) / pyrNorm k

set_option maxHeartbeats 4000000 in
private theorem pyr_left_inverse : pyrQ * pyrP = 1 := by
  ext k l
  rcases k with k | k | k | k <;> rcases l with l | l | l | l <;> fin_cases k <;> fin_cases l <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, pyrQ, pyrP, pyrCol,
      pyrNorm, pyrDiagCols, pyrA1Cols, pyrECols] <;> norm_num

private noncomputable def pyrEquiv : PyrBlocks ≃ Fin 5 × Fin 3 :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sum, Fintype.card_prod])

/-- **Nido square pyramid.** In the geometric skeletal Hückel model restricted to the square
pyramid, with `βr < 0`, `π < 0`, `γ ≠ 0` and `σ ≠ π`, exactly `7 = n + 2` of the 15 skeletal
levels are bonding (`n = 5`). -/
theorem squarePyramid_seven_bonding {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigmaPi : σ ≠ π) :
    bondingCount (pyramidHamiltonian βr σ π γ) = 7 := by
  have hChar := charpoly_eq_of_intertwine _ _ pyrP pyrQ pyrEquiv pyr_left_inverse
    (pyr_intertwine βr σ π γ)
  have hS : (pyrD βr σ π γ).charpoly.Splits := by
    rw [← hChar]; exact (pyramid_isHermitian βr σ π γ).splits_charpoly
  have hDvd : (pyrD βr σ π γ).charpoly = (diagonal ![-2 * βr, -2 * π, π - σ, σ - π]).charpoly *
      ((pyrA1Block βr π γ).charpoly * ((pyrEBlock σ π γ).charpoly *
        (pyrEBlock σ π γ).charpoly)) := by
    simp only [pyrD, charpoly_fromBlocks_zero₁₂]
  have hS3 : (pyrA1Block βr π γ).charpoly.Splits := by
    refine hS.of_dvd (pyrD βr σ π γ).charpoly_monic.ne_zero ?_
    rw [hDvd]
    exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
  have hS4 : (pyrEBlock σ π γ).charpoly.Splits := by
    refine hS.of_dvd (pyrD βr σ π γ).charpoly_monic.ne_zero ?_
    rw [hDvd]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_right _ _) _) _
  have hDet3 : 0 < (pyrA1Block βr π γ).det := by
    have hVal : (pyrA1Block βr π γ).det = -8 * βr * (βr * π + γ ^ 2) := by
      simp [pyrA1Block, Matrix.det_fin_three]; ring
    rw [hVal]
    have hProd : 0 < βr * π := mul_pos_of_neg_of_neg hRadial hPi
    have hInner : 0 < βr * π + γ ^ 2 := by positivity
    nlinarith
  have hTr3 : (pyrA1Block βr π γ).trace < 0 := by
    simp [pyrA1Block, Matrix.trace, Fin.sum_univ_succ]; linarith
  have hDet4 : 0 < (pyrEBlock σ π γ).det := by
    have hVal : (pyrEBlock σ π γ).det = 2 * γ ^ 2 * (π - σ) ^ 2 := by
      have hA : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
      have hB : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
      rw [pyrEBlock, Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_succ, Matrix.det_fin_three, hA, hB]
      ring
    rw [hVal]
    have hG : 0 < γ ^ 2 := by positivity
    have hD : 0 < (π - σ) ^ 2 := by
      have : π - σ ≠ 0 := sub_ne_zero.mpr hSigmaPi.symm
      positivity
    positivity
  have hTr4 : (pyrEBlock σ π γ).trace = 0 := by
    simp [pyrEBlock, Matrix.trace, Fin.sum_univ_succ]
  have hEq : bondingCount (pyramidHamiltonian βr σ π γ) = bondingCount (pyrD βr σ π γ) := by
    unfold bondingCount; rw [hChar]
  rw [hEq, pyrD, bondingCount_fromBlocks, bondingCount_fromBlocks, bondingCount_fromBlocks,
    bondingCount_three_of_det_pos_trace_neg _ hS3 hDet3 hTr3,
    bondingCount_four_of_det_pos_trace_zero _ hS4 hDet4 hTr4, bondingCount_diagonal]
  rcases lt_or_gt_of_ne hSigmaPi with h | h
  · have hSet : (Finset.univ.filter fun i =>
        (![-2 * βr, -2 * π, π - σ, σ - π] : Fin 4 → ℝ) i < 0) = {3} := by
      ext i
      fin_cases i <;> simp <;> linarith
    rw [hSet]
    rfl
  · have hSet : (Finset.univ.filter fun i =>
        (![-2 * βr, -2 * π, π - σ, σ - π] : Fin 4 → ℝ) i < 0) = {2} := by
      ext i
      fin_cases i <;> simp <;> linarith
    rw [hSet]
    rfl

/-- **Parent hypothesis discharged for the octahedron.** Deleting one vertex of the octahedral
cage leaves the number of bonding skeletal levels unchanged. -/
theorem squarePyramid_keeps_parent_count {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigmaPi : σ ≠ π) :
    bondingCount (pyramidHamiltonian βr σ π γ) =
      bondingCount (octahedronHamiltonian βr σ π γ) := by
  rw [squarePyramid_seven_bonding hRadial hPi hMix hSigmaPi,
    octahedron_seven_bonding hRadial hPi hMix hSigmaPi]

/-- **`B₅H₉`.** A neutral square-pyramidal borane `B₅H_(5+h)` whose skeletal electrons exactly
fill the bonding levels of the model has `h = 4` extra hydrogens. -/
theorem squarePyramid_borane_extra_hydrogens {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigmaPi : σ ≠ π) (extraH : ℕ)
    (hClosedShell : skeletalElectrons 5 0 extraH 0 =
      2 * (bondingCount (pyramidHamiltonian βr σ π γ) : ℤ)) :
    extraH = 4 := by
  rw [squarePyramid_seven_bonding hRadial hPi hMix hSigmaPi] at hClosedShell
  simp only [skeletalElectrons] at hClosedShell
  push_cast at hClosedShell
  omega

end Coelestis.Inorganic
