import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Coelestis.Elasticity.SchmidLaw
import Coelestis.Elasticity.YieldCriteria

/-!
# Von Mises condition for fcc crystals: five independent {111}⟨110⟩ slip systems (proof)

**Theory.** A slip system `(n, s)` (plane normal `n`, slip direction `s` in the plane, `s·n = 0`)
shears the crystal with plastic strain increment proportional to the symmetrised Schmid tensor
`P = ½ (s nᵀ + n sᵀ)`. Plastic slip preserves volume, so every `P` is symmetric and traceless.
Von Mises (1928) observed that an arbitrary isochoric plastic strain needs slip systems whose
Schmid tensors span the 5-dimensional space of traceless symmetric `3 × 3` matrices, hence at least
five independent systems. For the 12 face-centred cubic systems {111}⟨110⟩ this file proves:

* `span_fccSchmid`: the 12 symmetrised Schmid tensors span exactly the traceless symmetric matrices;
* `finrank_tracelessSymmetric`: that space has dimension 5;
* `fccSchmid_five_linearIndependent` and `span_fccSchmid_five`: the explicit systems
  `(111)[01̄1], (111)[1̄01], (111̄)[011], (111̄)[101], (11̄1)[011]` (indices `0, 1, 3, 4, 6`)
  are linearly independent and already span the space;
* `fccSchmid_four_not_span`: no four systems span it, so five is the minimum;
* `resolvedShearStress_fcc_eq_zero_iff`: for symmetric stress, the resolved shear stress vanishes
  on all 12 systems iff the stress deviator (`stressDeviator`, EA-40) is zero, i.e. iff the stress
  is hydrostatic. This joins the Schmid law (EA-07) to the deviatoric yield picture (EA-40).

**Setting and conventions.** Cartesian cubic axes, Mathlib matrices over `ℝ`. Slip normals and
directions are the integer Miller vectors, not normalized; normalizing multiplies each Schmid
tensor by the nonzero constant `1/√6`, which changes neither spans, linear independence nor the
vanishing of resolved shear stresses. Planes are ordered `(111), (111̄), (11̄1), (1̄11)`, with three
directions each (systems `3p, 3p+1, 3p+2` lie on plane `p`). The three directions on each plane sum
to zero, so three coplanar systems are always linearly dependent; the chosen five take two systems
from each of the first two planes and one from the third. Symmetry of the stress is an explicit
hypothesis (`hSymm`) of the corollary.

**Proof sketch.** Each Schmid tensor is symmetric by construction and traceless because
`tr(s nᵀ) = s·n = 0`, checked for each system. For a traceless symmetric `M` with entries
`a = M₀₀, b = M₁₁, x = M₀₁, y = M₀₂, z = M₁₂`, the explicit rational coefficients
`(−a/2 + x − y, −a/2 + z, b/2 + y, a/2 + z, −a/2 − b/2 + x)` on systems `0, 1, 3, 4, 6` reproduce
`M` (computed with exact fractions and checked entrywise). The five tensors are independent because
the entries `00, 11, 01, 02, 12` of a vanishing combination give a nonsingular `5 × 5` linear system.
Dimension 5 follows from `finrank_span_eq_card`, and four vectors span at most dimension 4. For the
corollary, the resolved shear stresses on systems `0, 1, 3, 4, 6` are five linear forms in the stress
entries whose common zeros (for symmetric `σ`) are the multiples of the identity; conversely a
hydrostatic stress gives `p (s·n) = 0`.

**Not covered.** Taylor's selection of the active five-system combination, the Taylor factor
(≈ 3.06 for fcc), the count of independent five-subsets (384 of 792, checked numerically only),
bcc or hcp slip families, and the converse statement that crystals with fewer than five independent
systems cannot deform homogeneously beyond the dimension count.

Sources to be checked: von Mises (1928), Z. Angew. Math. Mech.; Taylor (1938), J. Inst. Metals;
Kocks (1970). Definitions of the 12 systems written locally; a comparable definition appears in
google-deepmind/formal-papers-2024 (`CrystalPlasticity.lean`, Apache-2.0), which was not used.

Catalogue id: EA-62 (extension of EA-07). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Matrix

/-- Slip-plane normals (Miller indices) of the 12 fcc {111}⟨110⟩ systems: system `3p + k` lies on
plane `p` of `(111), (111̄), (11̄1), (1̄11)`. -/
noncomputable def fccSlipNormal : Fin 12 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1],
    ![1, 1, -1], ![1, 1, -1], ![1, 1, -1],
    ![1, -1, 1], ![1, -1, 1], ![1, -1, 1],
    ![-1, 1, 1], ![-1, 1, 1], ![-1, 1, 1]]

/-- Slip directions ⟨110⟩ of the 12 fcc systems, three lying in each slip plane. -/
noncomputable def fccSlipDir : Fin 12 → Fin 3 → ℝ :=
  ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0],
    ![0, 1, 1], ![1, 0, 1], ![1, -1, 0],
    ![0, 1, 1], ![1, 0, -1], ![1, 1, 0],
    ![0, 1, -1], ![1, 0, 1], ![1, 1, 0]]

/-- Symmetrised Schmid tensor `P = ½ (s nᵀ + n sᵀ)` of fcc slip system `α`. -/
noncomputable def fccSchmid (α : Fin 12) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (vecMulVec (fccSlipDir α) (fccSlipNormal α) +
    vecMulVec (fccSlipNormal α) (fccSlipDir α))

/-- The space of traceless symmetric `3 × 3` matrices (isochoric strains, stress deviators). -/
def tracelessSymmetric : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {M | Mᵀ = M ∧ M.trace = 0}
  add_mem' := by
    intro A B hA hB
    obtain ⟨hA1, hA2⟩ := hA
    obtain ⟨hB1, hB2⟩ := hB
    show (A + B)ᵀ = A + B ∧ (A + B).trace = 0
    exact ⟨by rw [transpose_add, hA1, hB1], by rw [trace_add, hA2, hB2, add_zero]⟩
  zero_mem' := by
    show (0 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 0 ∧ (0 : Matrix (Fin 3) (Fin 3) ℝ).trace = 0
    exact ⟨transpose_zero, trace_zero _ _⟩
  smul_mem' := by
    intro c A hA
    obtain ⟨hA1, hA2⟩ := hA
    show (c • A)ᵀ = c • A ∧ (c • A).trace = 0
    exact ⟨by rw [transpose_smul, hA1], by rw [trace_smul, hA2, smul_zero]⟩

/-- The explicit independent choice: systems `0, 1, 3, 4, 6`. -/
def fccFive : Fin 5 → Fin 12 := ![0, 1, 3, 4, 6]

theorem mem_tracelessSymmetric (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M ∈ tracelessSymmetric ↔ Mᵀ = M ∧ M.trace = 0 := Iff.rfl

/-- Every fcc slip direction lies in its slip plane. -/
theorem fccSlipDir_dotProduct_fccSlipNormal (α : Fin 12) :
    fccSlipDir α ⬝ᵥ fccSlipNormal α = 0 := by
  fin_cases α <;> simp [fccSlipDir, fccSlipNormal, dotProduct, Fin.sum_univ_three]

/-- Each symmetrised Schmid tensor is symmetric and traceless. -/
theorem fccSchmid_mem (α : Fin 12) : fccSchmid α ∈ tracelessSymmetric := by
  rw [mem_tracelessSymmetric]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [fccSchmid, transpose_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply,
      smul_eq_mul]
    ring
  · rw [fccSchmid, trace_smul, trace_add, trace_vecMulVec, trace_vecMulVec, dotProduct_comm
      (fccSlipNormal α), fccSlipDir_dotProduct_fccSlipNormal, add_zero, smul_zero]

/-- Systems `0, 1, 3, 4, 6` already span all traceless symmetric matrices. -/
theorem span_fccSchmid_five :
    Submodule.span ℝ (Set.range (fccSchmid ∘ fccFive)) = tracelessSymmetric := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact fccSchmid_mem (fccFive k)
  · intro M hM
    rw [mem_tracelessSymmetric] at hM
    obtain ⟨hSym, hTr⟩ := hM
    have h10 : M 1 0 = M 0 1 := by
      have := congrFun (congrFun hSym 0) 1
      rwa [transpose_apply] at this
    have h20 : M 2 0 = M 0 2 := by
      have := congrFun (congrFun hSym 0) 2
      rwa [transpose_apply] at this
    have h21 : M 2 1 = M 1 2 := by
      have := congrFun (congrFun hSym 1) 2
      rwa [transpose_apply] at this
    have hTr' : M 0 0 + M 1 1 + M 2 2 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_three] using hTr
    have hExp : M = ∑ k : Fin 5,
        (![-M 0 0 / 2 + M 0 1 - M 0 2, -M 0 0 / 2 + M 1 2, M 1 1 / 2 + M 0 2,
          M 0 0 / 2 + M 1 2, -M 0 0 / 2 - M 1 1 / 2 + M 0 1] : Fin 5 → ℝ) k •
          (fccSchmid ∘ fccFive) k := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.sum_apply, Fin.sum_univ_five, fccFive, fccSchmid, fccSlipDir,
          fccSlipNormal, vecMulVec_apply] <;> linarith
    rw [hExp]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The 12 fcc symmetrised Schmid tensors span exactly the traceless symmetric matrices. -/
theorem span_fccSchmid :
    Submodule.span ℝ (Set.range fccSchmid) = tracelessSymmetric := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    exact fccSchmid_mem α
  · rw [← span_fccSchmid_five]
    exact Submodule.span_mono (Set.range_comp_subset_range _ _)

/-- The Schmid tensors of systems `0, 1, 3, 4, 6` are linearly independent. -/
theorem fccSchmid_five_linearIndependent : LinearIndependent ℝ (fccSchmid ∘ fccFive) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e : ∀ i j : Fin 3, (∑ k : Fin 5, g k • (fccSchmid ∘ fccFive) k) i j = 0 := by
    intro i j
    rw [hg]
    rfl
  have e00 := e 0 0
  have e11 := e 1 1
  have e01 := e 0 1
  have e02 := e 0 2
  have e12 := e 1 2
  simp [Matrix.sum_apply, Fin.sum_univ_five, fccFive, fccSchmid, fccSlipDir, fccSlipNormal,
    vecMulVec_apply] at e00 e11 e01 e02 e12
  intro k
  fin_cases k <;> (try simp) <;> linarith

/-- The traceless symmetric `3 × 3` matrices form a 5-dimensional space. -/
theorem finrank_tracelessSymmetric : Module.finrank ℝ tracelessSymmetric = 5 := by
  rw [← span_fccSchmid_five]
  exact (finrank_span_eq_card fccSchmid_five_linearIndependent).trans (Fintype.card_fin 5)

/-- No four fcc slip systems span the traceless symmetric matrices: five is the minimum. -/
theorem fccSchmid_four_not_span (S : Fin 4 → Fin 12) :
    Submodule.span ℝ (Set.range (fccSchmid ∘ S)) ≠ tracelessSymmetric := by
  intro h
  have hle := finrank_range_le_card (R := ℝ) (fccSchmid ∘ S)
  unfold Set.finrank at hle
  rw [h, finrank_tracelessSymmetric, Fintype.card_fin] at hle
  omega

/-- For a symmetric stress, the resolved shear stress vanishes on all 12 fcc slip systems iff the
stress deviator vanishes (the stress is hydrostatic). -/
theorem resolvedShearStress_fcc_eq_zero_iff (σ : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : σᵀ = σ) :
    (∀ α : Fin 12, resolvedShearStress σ (fccSlipDir α) (fccSlipNormal α) = 0) ↔
      stressDeviator σ = 0 := by
  constructor
  · intro hZero
    have h10 : σ 1 0 = σ 0 1 := by
      have := congrFun (congrFun hSymm 0) 1
      rwa [transpose_apply] at this
    have h20 : σ 2 0 = σ 0 2 := by
      have := congrFun (congrFun hSymm 0) 2
      rwa [transpose_apply] at this
    have h21 : σ 2 1 = σ 1 2 := by
      have := congrFun (congrFun hSymm 1) 2
      rwa [transpose_apply] at this
    have r0 := hZero 0
    have r1 := hZero 1
    have r3 := hZero 3
    have r4 := hZero 4
    have r6 := hZero 6
    simp [resolvedShearStress, fccSlipDir, fccSlipNormal, dotProduct, mulVec,
      Fin.sum_univ_three] at r0 r1 r3 r4 r6
    have hx : σ 0 1 = 0 := by linarith
    have hy : σ 0 2 = 0 := by linarith
    have hz : σ 1 2 = 0 := by linarith
    have hab : σ 0 0 = σ 2 2 := by linarith
    have hbc : σ 1 1 = σ 2 2 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stressDeviator, Matrix.trace, Fin.sum_univ_three, Matrix.one_apply] <;> linarith
  · intro hDev α
    have hσ : σ = (trace σ / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := sub_eq_zero.mp hDev
    rw [hσ, resolvedShearStress, smul_mulVec, one_mulVec, dotProduct_smul,
      fccSlipDir_dotProduct_fccSlipNormal, smul_zero]

end Coelestis.Elasticity
