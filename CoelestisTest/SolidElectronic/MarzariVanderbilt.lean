import Coelestis.SolidElectronic.MarzariVanderbilt

/-!
# Tests for BS-15 · Marzari–Vanderbilt spread decomposition

1. **The hypotheses can hold together.** The one-dimensional nearest-neighbour shell
   `b = ±β`, `w_b = 1/(2β²)` (MV's simple-cubic shell in one dimension) has positive weights
   and satisfies the completeness condition `Σ_b w_b b² = 1` (`shell1d_complete`). The
   empty-lattice band `ψ_k(R) = N^{-1/2} e^{ik·R}` on one orbital per cell is a Bloch family,
   normalized at every `k` (`planeBand_isBloch`, `planeBand_orthonormal`); `nonvacuous_zmod2`
   bundles all hypotheses of results (1)–(3) on the two-cell ring `ZMod 2`.
2. **Known answer (empty lattice).** The cell-periodic part of a plane wave is constant, so
   every overlap is `M^{(k,b)} = 1` (`overlapMatrix_planeBand`) and the band has zero spread,
   `Ω_I = 0` and `Ω = 0` (`spreadI_planeBand`, `spread_planeBand`).
3. **Known answer (one overlap `1/2`).** One k-point, one neighbour with `w = 1`, `b = 1`, one
   band and `M = 1/2`: `Ω_I = 1 − 1/4 = 3/4`, `Ω_OD = Ω_D = 0` and `Ω = 3/4`
   (`spread_half`, `spreadI_half`, `spreadOD_half`, `spreadD_half`), consistent with (1).
-/

namespace Coelestis.SolidElectronic.SpreadTest

open Coelestis.SolidElectronic QM.Finite Matrix
open scoped InnerProductSpace ComplexConjugate

/-! ### A complete shell in one dimension -/

/-- Weights `w_b = 1/(2β²)` of the one-dimensional nearest-neighbour shell. -/
noncomputable def shellW (β : ℝ) : Bool → ℝ := fun _ => 1 / (2 * β ^ 2)

/-- Vectors `b = ±β` of the one-dimensional nearest-neighbour shell. -/
def shellVec (β : ℝ) : Bool → Fin 1 → ℝ := fun b _ => if b then β else -β

theorem shellW_pos {β : ℝ} (hβ : β ≠ 0) (b : Bool) : 0 < shellW β b := by
  unfold shellW; positivity

theorem shell1d_complete {β : ℝ} (hβ : β ≠ 0) (α γ : Fin 1) :
    ∑ b, shellW β b * shellVec β b α * shellVec β b γ = if α = γ then 1 else 0 := by
  rw [Subsingleton.elim α γ, ite_eq_left_iff.2 (fun h => absurd rfl h)]
  simp only [Fintype.sum_bool, shellW, shellVec, ite_true, Bool.false_eq_true, ite_false]
  field_simp
  ring

/-! ### The empty-lattice band -/

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- One band of plane waves on one orbital per cell, `ψ_k(R) = N^{-1/2} e^{ik·R}`. -/
noncomputable def planeBand : Fin 1 → AddChar G ℂ → EuclideanSpace ℂ (G × Unit) :=
  fun _ k => WithLp.toLp 2 fun p => blochNorm G * k p.1

private lemma star_mul_self' (k : AddChar G ℂ) (R : G) : star (k R) * k R = 1 := by
  rw [show star (k R) = k (-R) by rw [AddChar.map_neg_eq_conj]; rfl,
    ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

theorem planeBand_isBloch (n : Fin 1) : IsBlochFamily (planeBand (G := G) n) := by
  intro k a R i
  show blochNorm G * k (R + a) = k a * (blochNorm G * k R)
  rw [AddChar.map_add_eq_mul]; ring

theorem periodicPart_planeBand (n : Fin 1) (k : AddChar G ℂ) :
    periodicPart (planeBand (G := G) n) k = WithLp.toLp 2 fun _ => blochNorm G := by
  ext p
  show star (k p.1) * (blochNorm G * k p.1) = blochNorm G
  linear_combination blochNorm G * star_mul_self' k p.1

private lemma inner_const :
    ⟪(WithLp.toLp 2 fun _ => blochNorm G : EuclideanSpace ℂ (G × Unit)),
      WithLp.toLp 2 fun _ => blochNorm G⟫_ℂ = 1 := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_unit, mul_one, nsmul_eq_mul]
  rw [mul_comm (blochNorm G), ← Complex.star_def, blochNorm_sq]
  have : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

theorem planeBand_orthonormal (k : AddChar G ℂ) :
    Orthonormal ℂ fun n => planeBand (G := G) n k := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [Subsingleton.elim i j, ite_eq_left_iff.2 (fun h => absurd rfl h)]
  have h := inner_periodicPart_eq (planeBand (G := G) j) k
  rw [← h, periodicPart_planeBand, inner_const]
where
  inner_periodicPart_eq (ψ : AddChar G ℂ → EuclideanSpace ℂ (G × Unit)) (k : AddChar G ℂ) :
      ⟪periodicPart ψ k, periodicPart ψ k⟫_ℂ = ⟪ψ k, ψ k⟫_ℂ := by
    simp only [periodicPart, PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h := star_mul_self' k p.1
    simp only [map_mul, ← Complex.star_def, star_star] at h ⊢
    linear_combination (ψ k p * star (ψ k p)) * h

/-- Non-vacuity: on the two-cell ring `ZMod 2`, a Bloch band normalized at every `k`, a
complete shell with positive weights and a unitary gauge field (the identity) exist together. -/
theorem nonvacuous_zmod2 :
    ∃ (ψ : Fin 1 → AddChar (ZMod 2) ℂ → EuclideanSpace ℂ (ZMod 2 × Unit))
      (w : Bool → ℝ) (bVec : Bool → Fin 1 → ℝ) (U : AddChar (ZMod 2) ℂ → Matrix (Fin 1) (Fin 1) ℂ),
      (∀ n, IsBlochFamily (ψ n)) ∧ (∀ k, Orthonormal ℂ fun n => ψ n k) ∧ (∀ b, 0 < w b) ∧
      (∀ α γ, ∑ b, w b * bVec b α * bVec b γ = if α = γ then 1 else 0) ∧
      (∀ k, U k ∈ Matrix.unitaryGroup (Fin 1) ℂ) :=
  ⟨planeBand, shellW 1, shellVec 1, fun _ => 1, planeBand_isBloch, planeBand_orthonormal,
    shellW_pos one_ne_zero, shell1d_complete one_ne_zero, fun _ => one_mem _⟩

/-- Known answer: every overlap of the empty-lattice band is `1`. -/
theorem overlapMatrix_planeBand {B : Type*} (bChar : B → AddChar G ℂ) (k : AddChar G ℂ)
    (b : B) : overlapMatrix (planeBand (G := G)) bChar k b = 1 := by
  ext i j
  rw [Subsingleton.elim i j, Matrix.one_apply_eq]
  simp only [overlapMatrix, periodicPart_planeBand, inner_const]

/-- Known answer: the empty-lattice band has `Ω_I = 0`. -/
theorem spreadI_planeBand {B : Type*} [Fintype B] (bChar : B → AddChar G ℂ) (w : B → ℝ) :
    spreadI w (overlapMatrix (planeBand (G := G)) bChar) = 0 := by
  simp [spreadI, overlapMatrix_planeBand]

/-- Known answer: the empty-lattice band has total spread `Ω = 0`. -/
theorem spread_planeBand {B : Type*} [Fintype B] {d : ℕ} (bChar : B → AddChar G ℂ)
    (w : B → ℝ) (bVec : B → Fin d → ℝ) :
    spread w bVec (overlapMatrix (planeBand (G := G)) bChar) = 0 := by
  simp [spread, secondMoment, wannierCentre, overlapMatrix_planeBand]

/-! ### One overlap `M = 1/2` -/

/-- The overlap family with one k-point, one neighbour, one band and `M = 1/2`. -/
noncomputable def halfM : Unit → Unit → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => fun _ _ => 1 / 2

private lemma log_half_im : (Complex.log (1 / 2 : ℂ)).im = 0 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_log (by norm_num), Complex.ofReal_im]

theorem spreadI_half : spreadI (fun _ : Unit => (1 : ℝ)) halfM = 3 / 4 := by
  simp only [spreadI, halfM, Fintype.card_unit, Nat.cast_one, inv_one, one_mul,
    Finset.univ_unique, Finset.sum_singleton]
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
  norm_num

theorem spreadOD_half : spreadOD (fun _ : Unit => (1 : ℝ)) halfM = 0 := by
  simp [spreadOD]

theorem spreadD_half : spreadD (fun _ : Unit => (1 : ℝ)) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) halfM = 0 := by
  simp [spreadD, wannierCentre, halfM]

theorem spread_half : spread (fun _ : Unit => (1 : ℝ)) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) halfM = 3 / 4 := by
  simp only [spread, secondMoment, wannierCentre, halfM, log_half_im]
  simp only [Fintype.card_unit, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
    Finset.sum_singleton]
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
  norm_num

end Coelestis.SolidElectronic.SpreadTest
