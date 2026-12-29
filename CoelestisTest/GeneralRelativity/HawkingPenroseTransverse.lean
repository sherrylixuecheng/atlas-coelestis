import Coelestis.GeneralRelativity.HawkingPenroseTransverse

/-!
# GR-45 · Checks for the dimension-`n` chain

Known answers: with one transverse direction and `K = k • 1` the vector index form is the scalar
index form of the scalar chain; in flat space (`K = 0`) the index form is `∫ |η'|² ≥ 0` on every
segment, so the generic condition is not redundant. An oscillating traceless tidal tensor
`K(t) = cos t · diag(1, -1)`, for which no fixed direction has `⟨K e, e⟩ ≥ 0` and the scalar
focusing step does not apply, still gives a negative index form. A witness on `ℝ` shows that all
hypotheses of the incompleteness theorem hold together.
-/

namespace Coelestis.GeneralRelativity.Test

open Set Matrix Coelestis.GeneralRelativity

/-- Known answer: for `m = 1` and `K = k • 1` the vector index form is the scalar index form. -/
theorem vecIndexForm_one (k : ℝ → ℝ) (a c : ℝ) (η η' : ℝ → ℝ) :
    vecIndexForm (fun t => k t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) a c (fun t _ => η t)
      (fun t _ => η' t) = jacobiIndexForm k a c η η' := by
  unfold vecIndexForm jacobiIndexForm
  congr 1
  funext t
  simp [dotProduct, mulVec, sq, mul_assoc]

/-- Flat space: the index form is `∫ |η'|² ≥ 0` on every segment. -/
theorem vecIndexFormNonneg_flat {m : ℕ} {a c : ℝ} (hac : a ≤ c) :
    VecIndexFormNonneg (fun _ => (0 : Matrix (Fin m) (Fin m) ℝ)) a c := by
  intro η η' _
  unfold vecIndexForm
  refine intervalIntegral.integral_nonneg hac fun t _ => ?_
  show 0 ≤ η' t ⬝ᵥ η' t - ((0 : Matrix (Fin m) (Fin m) ℝ) *ᵥ η t) ⬝ᵥ η t
  rw [zero_mulVec, zero_dotProduct, sub_zero]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (η' t i)

/-- The oscillating traceless tidal tensor `cos t · diag(1, -1)`. -/
noncomputable def oscillatingTidal (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cos t • !![1, 0; 0, -1]

theorem oscillatingTidal_continuous : Continuous oscillatingTidal :=
  Real.continuous_cos.smul continuous_const

theorem oscillatingTidal_symm (t : ℝ) : (oscillatingTidal t)ᵀ = oscillatingTidal t := by
  unfold oscillatingTidal
  rw [transpose_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem oscillatingTidal_trace (t : ℝ) : trace (oscillatingTidal t) = 0 := by
  simp [oscillatingTidal, trace, Fin.sum_univ_two]

theorem oscillatingTidal_ne_zero : oscillatingTidal 0 ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [oscillatingTidal] at this

/-- Traceless, sign-changing tidal tensor: focusing still yields a negative index form. -/
example : ∃ a c, a < c ∧ ∃ η η' : ℝ → Fin 2 → ℝ, VecAdmissibleVariation a c η η' ∧
    vecIndexForm oscillatingTidal a c η η' < 0 :=
  vec_indexForm_neg_of_generic oscillatingTidal_continuous oscillatingTidal_symm
    (fun t => (oscillatingTidal_trace t).ge) ⟨0, oscillatingTidal_ne_zero⟩

/-- All hypotheses of the incompleteness theorem hold together: the `true` geodesic is complete
with the oscillating tidal tensor, the `false` geodesic is incomplete, flat and maximizing. -/
example : ∃ g : Bool, (g = false) ∧ ¬ (g = true) :=
  hawking_penrose_incomplete_of_compact_time_level_transverse (M := ℝ) (G := Bool)
    (chronological := (· < ·)) (time := id) continuous_id id continuous_id (fun _ => rfl)
    (fun _ _ h => h) (by simp)
    (fun g => g = true) (fun g => g = false)
    (fun g => if g then oscillatingTidal else fun _ => 0)
    (fun _ => ⟨false, rfl⟩)
    (fun g hg => by subst hg; exact oscillatingTidal_continuous)
    (fun g hg t => by subst hg; exact oscillatingTidal_symm t)
    (fun g hg t => by subst hg; exact (oscillatingTidal_trace t).ge)
    (fun g hg => by subst hg; exact ⟨0, oscillatingTidal_ne_zero⟩)
    (fun g hComplete hMax => by subst hComplete; exact absurd hMax (by decide))

end Coelestis.GeneralRelativity.Test
