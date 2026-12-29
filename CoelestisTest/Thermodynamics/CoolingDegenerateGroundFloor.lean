import Coelestis.Thermodynamics.CoolingDegenerateGroundFloor

set_option autoImplicit false
open Finset
namespace Coelestis.Thermodynamics

/-! Joint witness. A qubit (`σ = Bool`, ground `false`, gap `Δ = 1`, `J = 1`) already in its Gibbs
state at `T' = 1`, a one-level bath (`ι = Unit`, `E = 0`, `β = 1`) and the identity protocol
(doubly stochastic, work `w = 0`). With `X = 0` the counting floor is `lamMin · (2·1 - 1·1)`
with `lamMin = e^{-1}/(1+e^{-1})`, which is positive, and the final population equals the Gibbs
value: every hypothesis of `mo_final_temperature_lower_bound` holds at once. -/

private noncomputable def dgε : Bool → ℝ := fun s => if s then 1 else 0
private noncomputable def dgLam : Bool → ℝ :=
  fun s => if s then Real.exp (-1) / (1 + Real.exp (-1)) else 1 / (1 + Real.exp (-1))
private def dgE : Unit → ℝ := fun _ => 0
private def dgG : Finset Bool := {false}

private lemma dgLam_min : ∀ s, Real.exp (-1) / (1 + Real.exp (-1)) ≤ dgLam s := by
  intro s
  cases s
  · simp only [dgLam, Bool.false_eq_true, ↓reduceIte]
    exact div_le_div_of_nonneg_right (by
      rw [Real.exp_le_one_iff]; norm_num) (by positivity)
  · simp [dgLam]

private lemma dg_final :
    moFinalExcited 1 dgLam dgE dgG (1 : Matrix (Bool × Unit) (Bool × Unit) ℝ) =
      moGibbsExcited dgε dgG 1 := by
  have hf : (univ.filter fun y : Bool × Unit => y.1 ∉ dgG) = {(true, ())} := by decide
  have hg : (univ.filter fun s : Bool => s ∉ dgG) = {true} := by decide
  have hL : moFinalExcited 1 dgLam dgE dgG (1 : Matrix (Bool × Unit) (Bool × Unit) ℝ) =
      Real.exp (-1) / (1 + Real.exp (-1)) := by
    rw [moFinalExcited, hf, sum_singleton]
    simp [moInitial, moBathPartition, dgLam, dgE, Matrix.one_apply]
  have hR : moGibbsExcited dgε dgG 1 = Real.exp (-1) / (1 + Real.exp (-1)) := by
    rw [moGibbsExcited, hg, sum_singleton, Fintype.sum_bool]
    first
      | (simp [dgε]; done)
      | (simp [dgε]; ring)
  rw [hL, hR]

private lemma dg_floor_pos :
    0 < moExcitedFloor 1 dgE dgG (Real.exp (-1) / (1 + Real.exp (-1))) 1 0 0 := by
  have h1 : moBathCount dgE 0 = 1 := by simp [moBathCount, dgE]
  have h2 : moBathCount dgE (0 + 1 + 0) = 1 := by simp [moBathCount, dgE]
  simp only [moExcitedFloor, h1, h2, moBathPartition, dgE, dgG]
  simp
  positivity

/-- The final-temperature theorem applies to the witness and returns `1 ≥ 1/log(2/L)`. -/
example :
    1 / Real.log ((Fintype.card Bool : ℝ) / (dgG.card *
      moExcitedFloor 1 dgE dgG (Real.exp (-1) / (1 + Real.exp (-1))) 1 0 0)) ≤ 1 :=
  mo_final_temperature_lower_bound dgε dgE dgLam dgG 1 (by norm_num) one_pos one_pos
    (by positivity) dgLam_min
    (fun y x => by rw [Matrix.one_apply]; split_ifs <;> norm_num)
    (fun y => by simp [Matrix.one_apply])
    (fun x => by simp [Matrix.one_apply, eq_comm])
    ⟨false, by simp [dgG]⟩
    (fun s hs => by simp [dgG] at hs; simp [hs, dgε])
    (fun s hs => by cases s <;> simp_all [dgG, dgε])
    (fun s => by cases s <;> simp [dgε])
    (fun y x hyx => by
      rw [Matrix.one_apply] at hyx
      split_ifs at hyx with h
      · simp [h]
      · exact absurd rfl hyx)
    dg_final dg_floor_pos

/-! Known answers. -/

/-- Three bath levels with energies `0, 1, 2`: two lie at or below `X = 1`. -/
example : moBathCount (![0, 1, 2] : Fin 3 → ℝ) 1 = 2 := by
  have h : (univ.filter fun i : Fin 3 => (![0, 1, 2] : Fin 3 → ℝ) i ≤ 1) = {0, 1} := by
    ext i
    fin_cases i <;> norm_num
  rw [moBathCount, h]
  decide

/-- Three levels with a doubly degenerate ground (`g = 2`) at `T = 1`: the excited population is
`e^{-1}/(2 + e^{-1})`. -/
example : moGibbsExcited (![0, 0, 1] : Fin 3 → ℝ) {0, 1} 1 =
    Real.exp (-1) / (2 + Real.exp (-1)) := by
  have h : (univ.filter fun s : Fin 3 => s ∉ ({0, 1} : Finset (Fin 3))) = {2} := by decide
  rw [moGibbsExcited, h, sum_singleton, Fin.sum_univ_three]
  norm_num

end Coelestis.Thermodynamics
