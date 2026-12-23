import Coelestis.Nuclear.Isochron

/-!
# NR-06 · Isochron dating tests

Known answers: with `λ = 1` and `t = ln 2` the single-parent slope is `e^{ln 2} − 1 = 1` and the age
formula returns `ln 2`; at `t = 0` both the slope and the age vanish. For the Pb–Pb slope with
`λ₂₃₈ = 1`, `λ₂₃₅ = 2`, `r = 1` and `t = ln 2`, `(e^{2 ln 2} − 1)/(e^{ln 2} − 1) = 3/1 = 3`.

Non-vacuity: a two-sample closed system (Rb–Sr) whose hypotheses all hold, with different parent
ratios, so `isochron_collinear` and `isochron_age_of_two_samples` apply to real data; and a two-sample
Pb–Pb system for `pbPb_collinear` and `pbPb_age_of_two_samples`.
-/

namespace Coelestis.Nuclear.Test

open ChemPaperLib.NuclearAndRadiochemistry.DecayChains

/-- Known answer: slope `1` for `λ = 1`, `t = ln 2` (the parent has decayed by half). -/
theorem isochronSlope_log_two : isochronSlope 1 (Real.log 2) = 1 := by
  unfold isochronSlope
  rw [one_mul, Real.exp_log (by norm_num)]
  norm_num

/-- Known answer: the age formula returns `ln 2` from slope `1`. -/
theorem isochronAge_one : isochronAge 1 1 = Real.log 2 := by
  unfold isochronAge; norm_num

/-- Known answer: a zero-age isochron is flat. -/
theorem isochronSlope_zero (l : ℝ) : isochronSlope l 0 = 0 := by
  simp [isochronSlope]

/-- Known answer: Pb–Pb slope `3` for `λ₂₃₈ = 1`, `λ₂₃₅ = 2`, `r = 1`, `t = ln 2`. -/
theorem pbPbSlope_log_two : pbPbSlope 1 2 1 (Real.log 2) = 3 := by
  unfold pbPbSlope
  have h2 : Real.exp (2 * Real.log 2) = 4 := by
    rw [show 2 * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add,
      Real.exp_log (by norm_num)]
    norm_num
  rw [h2, one_mul, one_mul, Real.exp_log (by norm_num)]
  norm_num

/-- Initial parent amounts of a two-sample Rb–Sr witness. -/
def P0w : Fin 2 → ℝ := ![1, 2]

/-- Non-vacuity of the Rb–Sr hypotheses: two samples with reference amount `S = 1`, initial ratio
`R₀ = 7/10`, parents `P₀ = 1, 2` evolved for `t = 1` with `λ = 1`, satisfy every hypothesis of
`isochron_age_of_two_samples` with different parent ratios, and the theorem returns `t = 1`. -/
example :
    (1 : ℝ) = isochronAge 1
      (((fun i => 7 / 10 + (P0w i - batemanN1 1 (P0w i) 1)) 1 / 1 -
          (fun i => 7 / 10 + (P0w i - batemanN1 1 (P0w i) 1)) 0 / 1) /
        ((fun i => batemanN1 1 (P0w i) 1) 1 / 1 - (fun i => batemanN1 1 (P0w i) 1) 0 / 1)) := by
  refine isochron_age_of_two_samples P0w (fun _ => 7 / 10) (fun _ => 1)
    (fun i => batemanN1 1 (P0w i) 1) (fun i => 7 / 10 + (P0w i - batemanN1 1 (P0w i) 1))
    1 1 (7 / 10) one_ne_zero (fun _ => one_ne_zero) (fun _ => by norm_num) (fun _ => rfl)
    (fun _ => rfl) 0 1 ?_
  simp only [P0w, batemanN1, div_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  intro h
  have hpos : (0 : ℝ) < Real.exp (-1 * 1) := Real.exp_pos _
  linarith

/-- Non-vacuity of the Pb–Pb hypotheses: two samples with ²⁰⁴Pb = 1, initial ratios
`a₀ = b₀ = 0`, ²³⁸U₀ = 1, 2 and ²³⁵U₀ chosen so that the present ²³⁵U/²³⁸U ratio is `r = 1`
(`U5₀ = U8₀ e^{(λ₂₃₅ − λ₂₃₈)t}`), with `λ₂₃₈ = 1`, `λ₂₃₅ = 2`, `t = 1`. All hypotheses of
`pbPb_age_of_two_samples` hold with `t' = t`. Known answer: the isochron slope through the two
samples equals `pbPbSlope 1 2 1 1`. -/
example : pbPbSlope 1 2 1 1 =
    ((0 + ((![1, 2] : Fin 2 → ℝ) 1 * Real.exp 1 -
          batemanN1 2 ((![1, 2] : Fin 2 → ℝ) 1 * Real.exp 1) 1)) / 1 -
      (0 + ((![1, 2] : Fin 2 → ℝ) 0 * Real.exp 1 -
          batemanN1 2 ((![1, 2] : Fin 2 → ℝ) 0 * Real.exp 1) 1)) / 1) /
    ((0 + ((![1, 2] : Fin 2 → ℝ) 1 - batemanN1 1 ((![1, 2] : Fin 2 → ℝ) 1) 1)) / 1 -
      (0 + ((![1, 2] : Fin 2 → ℝ) 0 - batemanN1 1 ((![1, 2] : Fin 2 → ℝ) 0) 1)) / 1) := by
  let U8₀ : Fin 2 → ℝ := ![1, 2]
  let U5₀ : Fin 2 → ℝ := fun i => U8₀ i * Real.exp 1
  let U8 : Fin 2 → ℝ := fun i => batemanN1 1 (U8₀ i) 1
  let U5 : Fin 2 → ℝ := fun i => batemanN1 2 (U5₀ i) 1
  have hRatio : ∀ i, U5 i = 1 * U8 i := by
    intro i
    simp only [U5, U8, U5₀, batemanN1, one_mul]
    rw [mul_assoc, ← Real.exp_add]
    norm_num
  have hij : (fun i => 0 + (U8₀ i - U8 i)) 0 / (fun _ => (1 : ℝ)) 0 ≠
      (fun i => 0 + (U8₀ i - U8 i)) 1 / (fun _ => (1 : ℝ)) 1 := by
    simp only [U8, U8₀, batemanN1, div_one, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    intro h
    have hlt : Real.exp (-1 * 1) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hline := pbPb_collinear U8₀ U5₀ (fun _ => 1) (fun _ => 0) (fun _ => 0) U8 U5
    (fun i => 0 + (U8₀ i - U8 i)) (fun i => 0 + (U5₀ i - U5 i)) 1 2 1 0 0 1 one_ne_zero
    one_ne_zero (fun _ => one_ne_zero) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hRatio
  have hsub : (fun i => 0 + (U8₀ i - U8 i)) 1 / (fun _ => (1 : ℝ)) 1 -
      (fun i => 0 + (U8₀ i - U8 i)) 0 / (fun _ => (1 : ℝ)) 0 ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hij)
  have hslope : pbPbSlope 1 2 1 1 =
      ((fun i => 0 + (U5₀ i - U5 i)) 1 / (fun _ => (1 : ℝ)) 1 -
          (fun i => 0 + (U5₀ i - U5 i)) 0 / (fun _ => (1 : ℝ)) 0) /
        ((fun i => 0 + (U8₀ i - U8 i)) 1 / (fun _ => (1 : ℝ)) 1 -
          (fun i => 0 + (U8₀ i - U8 i)) 0 / (fun _ => (1 : ℝ)) 0) := by
    rw [eq_div_iff hsub]
    have h0 := hline 0
    have h1 := hline 1
    simp only [sub_zero] at h0 h1
    linear_combination h0 - h1
  have := pbPb_age_of_two_samples U8₀ U5₀ (fun _ => 1) (fun _ => 0) (fun _ => 0) U8 U5
    (fun i => 0 + (U8₀ i - U8 i)) (fun i => 0 + (U5₀ i - U5 i)) 1 2 1 0 0 1 one_pos one_pos
    one_lt_two one_pos (fun _ => one_ne_zero) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hRatio 0 1 hij one_pos hslope
  exact hslope

end Coelestis.Nuclear.Test
