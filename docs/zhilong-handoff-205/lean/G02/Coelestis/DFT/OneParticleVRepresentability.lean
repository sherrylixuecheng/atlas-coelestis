import QM.Finite.GroundState
import Mathlib.Analysis.Real.Sqrt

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
Catalogue id: DF-06. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open QM.Finite Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem qf_eq_sum (M : Matrix V V ℝ) (φ : V → ℝ) :
    qf M φ = ∑ i, ∑ j, M i j * φ i * φ j := by
  simp only [qf, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem qf_nonneg_of_positive_null {K : Matrix V V ℝ} (hSymm : ∀ i j, K i j = K j i)
    (hOff : ∀ i j, i ≠ j → K i j ≤ 0) {θ : V → ℝ} (hθ : ∀ i, 0 < θ i)
    (hNull : ∀ i, ∑ j, K i j * θ j = 0) (φ : V → ℝ) : 0 ≤ qf K φ := by
  have hRow : ∑ i, ∑ j, K i j * θ i * θ j * (φ i / θ i) ^ 2 = 0 := by
    apply sum_eq_zero
    intro i _
    calc ∑ j, K i j * θ i * θ j * (φ i / θ i) ^ 2
        = ∑ j, (θ i * (φ i / θ i) ^ 2) * (K i j * θ j) :=
          sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [← mul_sum, hNull i, mul_zero]
  have hCol : ∑ i, ∑ j, K i j * θ i * θ j * (φ j / θ j) ^ 2 = 0 := by
    rw [sum_comm, ← hRow]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hSymm j i]; ring
  have hSquares : 0 ≤ ∑ i, ∑ j, -(K i j * θ i * θ j * (φ i / θ i - φ j / θ j) ^ 2) := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    by_cases hij : i = j
    · subst hij
      simp
    · have hP : 0 ≤ θ i * θ j * (φ i / θ i - φ j / θ j) ^ 2 :=
        mul_nonneg (mul_pos (hθ i) (hθ j)).le (sq_nonneg _)
      nlinarith [mul_nonneg (neg_nonneg.mpr (hOff i j hij)) hP]
  have hExpand : ∑ i, ∑ j, -(K i j * θ i * θ j * (φ i / θ i - φ j / θ j) ^ 2) =
      2 * (∑ i, ∑ j, K i j * φ i * φ j) -
        (∑ i, ∑ j, K i j * θ i * θ j * (φ i / θ i) ^ 2) -
        (∑ i, ∑ j, K i j * θ i * θ j * (φ j / θ j) ^ 2) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    have hi := (hθ i).ne'
    have hj := (hθ j).ne'
    obtain ⟨x, hx⟩ : ∃ x, φ i = x * θ i := ⟨φ i / θ i, (div_mul_cancel₀ _ hi).symm⟩
    obtain ⟨y, hy⟩ : ∃ y, φ j = y * θ j := ⟨φ j / θ j, (div_mul_cancel₀ _ hj).symm⟩
    rw [hx, hy, mul_div_cancel_right₀ x hi, mul_div_cancel_right₀ y hj]
    ring
  rw [hExpand, hRow, hCol] at hSquares
  rw [qf_eq_sum]
  linarith

private theorem abs_ground {M : Matrix V V ℝ} (hOff : ∀ i j, i ≠ j → M i j ≤ 0)
    {ψ : V → ℝ} (hGround : IsGroundState M ψ) : IsGroundState M (fun i => |ψ i|) := by
  obtain ⟨hNe, hMin⟩ := hGround
  have hNorm : (fun i => |ψ i|) ⬝ᵥ (fun i => |ψ i|) = ψ ⬝ᵥ ψ := by
    simp [dotProduct, abs_mul_abs_self]
  have hEnergy : qf M (fun i => |ψ i|) ≤ qf M ψ := by
    rw [qf_eq_sum, qf_eq_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst hij
      rw [mul_assoc, mul_assoc, abs_mul_abs_self]
    · have hAbs : ψ i * ψ j ≤ |ψ i| * |ψ j| := by
        rw [← abs_mul]
        exact le_abs_self _
      nlinarith [mul_le_mul_of_nonneg_left hAbs (neg_nonneg.mpr (hOff i j hij))]
  refine ⟨?_, fun φ => ?_⟩
  · intro hZero
    apply hNe
    funext i
    simpa using congrFun hZero i
  · rw [hNorm]
    have hφ : 0 ≤ φ ⬝ᵥ φ := by
      simp only [dotProduct]
      exact sum_nonneg fun i _ => mul_self_nonneg _
    exact (mul_le_mul_of_nonneg_right hEnergy hφ).trans (hMin φ)

/-- One-particle ground-state densities of a reference matrix with nonpositive off-diagonal
entries: the density may vanish exactly on sets of sites uncoupled from its support. -/
theorem one_particle_density_representable_iff (H0 : Matrix V V ℝ) (hSymm : H0.IsSymm)
    (hOff : ∀ i j, i ≠ j → H0 i j ≤ 0) (ρ : V → ℝ) (hNonneg : ∀ i, 0 ≤ ρ i)
    (hSum : ∑ i, ρ i = 1) :
    (∃ v ψ : V → ℝ, IsGroundState (H0 + diagonal v) ψ ∧ ∀ i, ψ i ^ 2 = ρ i) ↔
      ∀ i j, ρ i = 0 → ρ j ≠ 0 → H0 i j = 0 := by
  constructor
  · rintro ⟨v, ψ, hGround, hDens⟩ i j hi hj
    have hOffM : ∀ a b, a ≠ b → (H0 + diagonal v) a b ≤ 0 := by
      intro a b hab
      rw [Matrix.add_apply, diagonal_apply_ne _ hab, add_zero]
      exact hOff a b hab
    have hSymmM : (H0 + diagonal v).IsSymm := hSymm.add (isSymm_diagonal v)
    have hEig := congrFun (isGroundState_eigen hSymmM (abs_ground hOffM hGround)) i
    have hψi : ψ i = 0 := by
      have h := hDens i
      rw [hi] at h
      exact eq_zero_of_pow_eq_zero h
    have hψj : ψ j ≠ 0 := by
      intro h
      apply hj
      rw [← hDens j, h]
      norm_num
    have hij : i ≠ j := fun h => hψj (h ▸ hψi)
    have hRow : ∑ k, (H0 + diagonal v) i k * |ψ k| = 0 := by
      simpa [mulVec, dotProduct, Pi.smul_apply, hψi] using hEig
    have hTerm : ∀ k ∈ (univ : Finset V), (H0 + diagonal v) i k * |ψ k| ≤ 0 := by
      intro k _
      by_cases hik : i = k
      · subst hik
        simp [hψi]
      · exact mul_nonpos_of_nonpos_of_nonneg (hOffM i k hik) (abs_nonneg _)
    have hZero := (sum_eq_zero_iff_of_nonpos hTerm).mp hRow j (mem_univ j)
    rw [Matrix.add_apply, diagonal_apply_ne _ hij, add_zero] at hZero
    exact (mul_eq_zero.mp hZero).resolve_right (abs_ne_zero.mpr hψj)
  · intro hCut
    let θ : V → ℝ := fun i => if ρ i = 0 then 1 else Real.sqrt (ρ i)
    let v : V → ℝ := fun i => -(∑ j, H0 i j * θ j) / θ i
    let K : Matrix V V ℝ := H0 + diagonal v
    have hθ : ∀ i, 0 < θ i := by
      intro i
      by_cases hi : ρ i = 0
      · simp [θ, hi]
      · simp only [θ, hi, if_false]
        exact Real.sqrt_pos.mpr (lt_of_le_of_ne (hNonneg i) (Ne.symm hi))
    have hApply : ∀ (φ : V → ℝ) (i : V),
        ∑ j, K i j * φ j = (∑ j, H0 i j * φ j) + v i * φ i := by
      intro φ i
      have h := congrFun (add_mulVec H0 (diagonal v) φ) i
      rw [Pi.add_apply, mulVec_diagonal] at h
      exact h
    have hNull : ∀ i, ∑ j, K i j * θ j = 0 := by
      intro i
      rw [hApply]
      change (∑ j, H0 i j * θ j) + -(∑ j, H0 i j * θ j) / θ i * θ i = 0
      rw [div_mul_cancel₀ _ (hθ i).ne', add_neg_cancel]
    have hSymmK : ∀ i j, K i j = K j i := by
      intro i j
      exact (hSymm.add (isSymm_diagonal v)).apply j i
    have hOffK : ∀ i j, i ≠ j → K i j ≤ 0 := by
      intro i j hij
      simp only [K]
      rw [Matrix.add_apply, diagonal_apply_ne _ hij, add_zero]
      exact hOff i j hij
    let ψ : V → ℝ := fun i => Real.sqrt (ρ i)
    have hKψ : K *ᵥ ψ = 0 := by
      funext i
      change ∑ j, K i j * ψ j = 0
      by_cases hi : ρ i = 0
      · rw [hApply]
        have hTerms : ∑ j, H0 i j * ψ j = 0 := by
          apply sum_eq_zero
          intro j _
          by_cases hj : ρ j = 0
          · simp [ψ, hj]
          · rw [hCut i j hi hj, zero_mul]
        rw [hTerms]
        simp [ψ, hi]
      · have hSame : ∑ j, K i j * ψ j = ∑ j, K i j * θ j := by
          apply sum_congr rfl
          intro j _
          by_cases hj : ρ j = 0
          · have hij : i ≠ j := fun h => hi (h ▸ hj)
            have hKij : K i j = 0 := by
              rw [hSymmK i j]
              simp only [K]
              rw [Matrix.add_apply, diagonal_apply_ne _ hij.symm, add_zero]
              exact hCut j i hj hi
            rw [hKij, zero_mul, zero_mul]
          · simp [ψ, θ, hj]
        rw [hSame, hNull i]
    refine ⟨v, ψ, ⟨?_, fun φ => ?_⟩, fun i => Real.sq_sqrt (hNonneg i)⟩
    · intro hZero
      have hAll : ∀ i, ρ i = 0 := by
        intro i
        have h : Real.sqrt (ρ i) = 0 := congrFun hZero i
        rw [← Real.sq_sqrt (hNonneg i), h]
        norm_num
      simp [hAll] at hSum
    · have hEnergy : qf K ψ = 0 := by
        rw [qf, hKψ, dotProduct_zero]
      have hNormψ : 0 ≤ ψ ⬝ᵥ ψ := by
        simp only [dotProduct]
        exact sum_nonneg fun i _ => mul_self_nonneg _
      change qf K ψ * (φ ⬝ᵥ φ) ≤ qf K φ * (ψ ⬝ᵥ ψ)
      rw [hEnergy, zero_mul]
      exact mul_nonneg (qf_nonneg_of_positive_null hSymmK hOffK hθ hNull φ) hNormψ

/-- Reference matrix of a triangle with positive hopping entries. -/
def positiveTriangle : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 1; 1, 1, 0]

/-- With positive hopping entries a ground state may vanish at a site that is coupled to the
support, so the sign hypothesis of the criterion is needed. -/
theorem frustrated_boundary_density :
    IsGroundState positiveTriangle ![1, -1, 0] ∧ positiveTriangle 2 0 ≠ 0 := by
  refine ⟨⟨?_, fun φ => ?_⟩, by norm_num [positiveTriangle]⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · rw [qf_eq_sum, qf_eq_sum]
    simp [positiveTriangle, dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (φ 0 + φ 1 + φ 2)]

end Coelestis.DFT
