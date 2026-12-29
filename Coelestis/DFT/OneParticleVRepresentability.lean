import QM.Finite.GroundState

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# DF-06 · Which one-particle lattice densities are ground-state densities

One particle on a finite set of sites, a real symmetric reference matrix `H0` whose
off-diagonal entries are nonpositive, and an arbitrary real site potential. A normalized
density `ρ`, possibly vanishing on some sites, is the density of a real ground state of
`H0 + diag v` for some `v` if and only if no matrix element of `H0` connects a site with
`ρ = 0` to a site with `ρ ≠ 0`. This contains the boundary case left open by DF-06.2 and
DF-29 for one particle.

Proof sketch. Sufficiency: let `θ = √ρ` on the support and `θ = 1` elsewhere, and choose
`v = -(H0 θ)/θ`. Then `K = H0 + diag v` annihilates `θ > 0` and has nonpositive off-diagonal
entries, so `⟨φ,Kφ⟩ = -½ Σ K_ij θ_i θ_j (φ_i/θ_i - φ_j/θ_j)² ≥ 0`, and `K √ρ = 0`.
Necessity: `|ψ|` is again a ground state, and its eigenvalue equation at a site where it
vanishes is a sum of nonpositive terms equal to zero.

The sign hypothesis cannot be dropped: `frustrated_boundary_density` gives a connected
triangle with positive hopping entries and a ground state vanishing at one site.
Not covered: several particles, complex hopping.
Catalogue id: DF-06. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open QM.Finite Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma oneParticle_qf_sum (M : Matrix V V ℝ) (φ : V → ℝ) :
    qf M φ = ∑ i, ∑ j, M i j * (φ i * φ j) := by
  change (∑ i, φ i * (∑ j, M i j * φ j)) = _
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring


/-- One-particle ground-state densities of a reference matrix with nonpositive off-diagonal
entries: the density may vanish exactly on sets of sites uncoupled from its support. -/
theorem one_particle_density_representable_iff (H0 : Matrix V V ℝ) (hSymm : H0.IsSymm)
    (hOff : ∀ i j, i ≠ j → H0 i j ≤ 0) (ρ : V → ℝ) (hNonneg : ∀ i, 0 ≤ ρ i)
    (hSum : ∑ i, ρ i = 1) :
    (∃ v ψ : V → ℝ, IsGroundState (H0 + diagonal v) ψ ∧ ∀ i, ψ i ^ 2 = ρ i) ↔
      ∀ i j, ρ i = 0 → ρ j ≠ 0 → H0 i j = 0 := by
  classical
  constructor
  · rintro ⟨v, ψ, hGround, hDensity⟩
    let M := H0 + diagonal v
    let φ (i : V) := |ψ i|
    have hNorm : φ ⬝ᵥ φ = ψ ⬝ᵥ ψ := by
      apply Finset.sum_congr rfl
      intro i _
      change |ψ i| * |ψ i| = ψ i * ψ i
      simpa only [pow_two] using sq_abs (ψ i)
    have hφ0 : φ ≠ 0 := by
      intro h
      apply hGround.1
      funext i
      have := congrFun h i
      exact abs_eq_zero.mp this
    have hMOff (i j : V) (h : i ≠ j) : M i j ≤ 0 := by
      simpa [M, Matrix.diagonal_apply_ne _ h] using hOff i j h
    have hEnergy : qf M φ ≤ qf M ψ := by
      simp only [oneParticle_qf_sum]
      apply Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases h : i = j
      · subst j
        simpa [φ, pow_two] using
          le_of_eq (congrArg (fun z => M i i * z) (sq_abs (ψ i)))
      · exact mul_le_mul_of_nonpos_left
          (by simpa [φ, abs_mul] using le_abs_self (ψ i * ψ j)) (hMOff i j h)
    have hRayleigh (z : V → ℝ) : 0 ≤ z ⬝ᵥ z :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hSymM : M.IsSymm := hSymm.add (Matrix.isSymm_diagonal v)
    have hPhi : IsGroundState M φ := by
      refine ⟨hφ0, fun z => ?_⟩
      rw [hNorm]
      exact (mul_le_mul_of_nonneg_right hEnergy (hRayleigh z)).trans (hGround.2 z)
    have hEigen := isGroundState_eigen hSymM hPhi
    intro i j hi hj
    have hPhiI : φ i = 0 := abs_eq_zero.mpr (sq_eq_zero_iff.mp (by rw [hDensity, hi] : ψ i ^ 2 = 0))
    have hPhiJ : φ j ≠ 0 := by
      intro h
      have hzero := abs_eq_zero.mp h
      exact hj (by rw [← hDensity, hzero]; norm_num)
    have hEntry (k : V) : M i k * φ k ≤ 0 := by
      by_cases hk : i = k
      · subst k; simp [hPhiI]
      · exact mul_nonpos_of_nonpos_of_nonneg (hMOff i k hk) (abs_nonneg _)
    have hRow := congrFun hEigen i
    change (∑ k, M i k * φ k) = (qf M φ / (φ ⬝ᵥ φ)) * φ i at hRow
    rw [hPhiI, mul_zero] at hRow
    have hZero := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => hEntry k)).mp hRow j (mem_univ j)
    have hij : i ≠ j := by intro h; exact hj (h ▸ hi)
    simpa [M, Matrix.diagonal_apply_ne _ hij] using (mul_eq_zero.mp hZero).resolve_right hPhiJ
  · intro hSeparated
    let ψ (i : V) := Real.sqrt (ρ i)
    let θ (i : V) := if ρ i = 0 then 1 else ψ i
    let v (i : V) := -((H0 *ᵥ θ) i) / θ i
    let M := H0 + diagonal v
    have hθ (i : V) : 0 < θ i := by
      unfold θ
      split_ifs with h
      · exact zero_lt_one
      · exact Real.sqrt_pos.mpr (lt_of_le_of_ne (hNonneg i) (Ne.symm h))
    have hMOff (i j : V) (h : i ≠ j) : M i j ≤ 0 := by
      simpa [M, Matrix.diagonal_apply_ne _ h] using hOff i j h
    have hSymM : M.IsSymm := hSymm.add (Matrix.isSymm_diagonal v)
    have hSymEntry (i j : V) : M i j = M j i := hSymM.apply i j |>.symm
    have hNull (i : V) : (M *ᵥ θ) i = 0 := by
      change ((H0 + diagonal v) *ᵥ θ) i = 0
      rw [Matrix.add_mulVec]
      change (H0 *ᵥ θ) i + (∑ j, diagonal v i j * θ j) = 0
      simp [Matrix.diagonal_apply, ite_mul, v, div_mul_cancel₀ _ (hθ i).ne']
    have hRow (i : V) : (∑ j, M i j * θ j) = 0 := hNull i
    have hZeroOff (i j : V) (hi : ρ i = 0) (hj : ρ j ≠ 0) : M i j = 0 := by
      have hn : i ≠ j := by intro h; exact hj (h ▸ hi)
      simp [M, Matrix.diagonal_apply_ne _ hn, hSeparated i j hi hj]
    have hψ (i : V) : ψ i ^ 2 = ρ i := Real.sq_sqrt (hNonneg i)
    have hNullPsi : M *ᵥ ψ = 0 := by
      funext i
      change (∑ j, M i j * ψ j) = 0
      by_cases hi : ρ i = 0
      · apply Finset.sum_eq_zero
        intro j _
        by_cases hj : ρ j = 0
        · simp [ψ, hj]
        · rw [hZeroOff i j hi hj, zero_mul]
      · rw [← hRow i]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : ρ j = 0
        · rw [hSymEntry, hZeroOff j i hj hi, zero_mul, zero_mul]
        · simp [θ, hj]
    have hPSD (φ : V → ℝ) : 0 ≤ qf M φ := by
      let A (i j : V) := (M i j * θ j) * (φ i ^ 2 / θ i)
      have hBelow (i j : V) : (A i j + A j i) / 2 ≤ M i j * (φ i * φ j) := by
        by_cases hij : i = j
        · subst j
          unfold A
          field_simp [(hθ i).ne'] <;> ring_nf <;> rfl
        · have hD : 0 < θ i * θ j := mul_pos (hθ i) (hθ j)
          have hSquare : 0 ≤ (θ j * φ i - θ i * φ j) ^ 2 := sq_nonneg _
          have hProd := mul_nonpos_of_nonpos_of_nonneg (hMOff i j hij) hSquare
          unfold A
          rw [← hSymEntry i j]
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have hScale :
              (M i j * θ j * (φ i ^ 2 / θ i) + M i j * θ i * (φ j ^ 2 / θ j)) *
                (θ i * θ j) =
              M i j * (θ j ^ 2 * φ i ^ 2 + θ i ^ 2 * φ j ^ 2) := by
            field_simp [(hθ i).ne', (hθ j).ne'] <;> ring
          apply le_of_mul_le_mul_right _ hD
          rw [hScale]
          nlinarith only [hProd]
      have hSumA (i : V) : (∑ j, A i j) = 0 := by
        unfold A
        rw [← Finset.sum_mul, hRow, zero_mul]
      rw [oneParticle_qf_sum]
      calc
        0 = ∑ i, ∑ j, (A i j + A j i) / 2 := by
          have hRev : (∑ i, ∑ j, A j i) = 0 := by
            rw [Finset.sum_comm]
            simp_rw [hSumA, Finset.sum_const_zero]
          have hPer (i : V) : (∑ j, (A i j + A j i) / 2) = (∑ j, A j i) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, hSumA, zero_add]
          simp_rw [hPer]
          rw [← Finset.sum_div, hRev, zero_div]
        _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hBelow i j
    have hNonzero : ψ ≠ 0 := by
      intro hz
      have hAll (i : V) : ρ i = 0 := by simpa [hz] using (hψ i).symm
      simp [hAll] at hSum
    refine ⟨v, ψ, ⟨hNonzero, fun φ => ?_⟩, hψ⟩
    change qf M ψ * (φ ⬝ᵥ φ) ≤ qf M φ * (ψ ⬝ᵥ ψ)
    simp [qf, hNullPsi]
    exact mul_nonneg (hPSD φ) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

/-- Reference matrix of a triangle with positive hopping entries. -/
def positiveTriangle : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 1; 1, 1, 0]

/-- With positive hopping entries a ground state may vanish at a site that is coupled to the
support, so the sign hypothesis of the criterion is needed. -/
theorem frustrated_boundary_density :
    IsGroundState positiveTriangle ![1, -1, 0] ∧ positiveTriangle 2 0 ≠ 0 := by
  refine ⟨⟨?_, ?_⟩, by norm_num [positiveTriangle]⟩
  · intro h
    have := congrFun h (0 : Fin 3)
    norm_num at this
  · intro φ
    rw [oneParticle_qf_sum, oneParticle_qf_sum]
    simp only [dotProduct, Fin.sum_univ_three]
    norm_num [positiveTriangle]
    nlinarith only [sq_nonneg (φ 0 + φ 1 + φ 2)]

end Coelestis.DFT
