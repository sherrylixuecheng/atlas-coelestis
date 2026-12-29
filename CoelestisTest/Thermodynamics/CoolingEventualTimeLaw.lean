import Coelestis.Thermodynamics.CoolingEventualTimeLaw

set_option autoImplicit false
open Finset
namespace Coelestis.Thermodynamics

/-! Joint witness for `mo_radiation_eventual_time_bound` (no dominance premise). The data are
those of the round-3 test (`CoolingPowerEntropyTimeLaw`): six-level system, ground `{0}`, excited
energies `1`, Gibbs at `T' = 1`; eight bath levels at energy `0`, `β = 10`; identity protocol,
`w = 0`; `α = 2`, `V = 1`, `ν = 1/2 = D/(D+1)` with `D = 1`, `κ = 4/e`, so `ℓ = 1`, `E₀ = 1`.
New data: `log Z_B = log 8 ≤ 3 · V` (`c = 3`), `V₀ = 1`, `u₀ = 1` with `u₀ t = 1 ≤ J + w`, and the
onset time `t₀ = (A/10)^{1/2} ≤ 1` because `A = 3 + max(log(3 Z_S e), 0) ≤ 10`. The helper
lemmas below repeat the round-3 ones (they are private there). -/

private noncomputable def evε : Fin 6 → ℝ := fun s => if s = 0 then 0 else 1
private def evE : Fin 8 → ℝ := fun _ => 0
private def evG : Finset (Fin 6) := {0}
private noncomputable def evZ : ℝ := ∑ s, Real.exp (-evε s / 1)
private noncomputable def evLam : Fin 6 → ℝ := fun s => Real.exp (-evε s / 1) / evZ
private noncomputable def evLamMin : ℝ := Real.exp (-1) / evZ

private lemma evε_nonneg (s : Fin 6) : 0 ≤ evε s := by unfold evε; split_ifs <;> norm_num
private lemma evε_le (s : Fin 6) : evε s ≤ 1 := by unfold evε; split_ifs <;> norm_num

private lemma evZ_pos : 0 < evZ := Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

private lemma evZ_le : evZ ≤ 6 := by
  calc evZ ≤ ∑ _s : Fin 6, (1 : ℝ) := Finset.sum_le_sum fun s _ => by
        rw [Real.exp_le_one_iff, div_one, neg_nonpos]; exact evε_nonneg s
    _ = 6 := by simp

/-- The identity protocol leaves the system populations unchanged. -/
private lemma final_identity {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ]
    [DecidableEq ι] [Nonempty ι] (β : ℝ) (lam : σ → ℝ) (E : ι → ℝ) (G : Finset σ) :
    moFinalExcited β lam E G (1 : Matrix (σ × ι) (σ × ι) ℝ) =
      ∑ s ∈ univ.filter (fun s => s ∉ G), lam s := by
  unfold moFinalExcited
  have h1 : ∀ y, ∑ x, moInitial β lam E x * (1 : Matrix (σ × ι) (σ × ι) ℝ) y x =
      moInitial β lam E y := by
    intro y
    simp [Matrix.one_apply]
  simp_rw [h1]
  rw [show univ.filter (fun y : σ × ι => y.1 ∉ G) = (univ.filter fun s => s ∉ G) ×ˢ univ by
    ext y; simp, Finset.sum_product]
  refine sum_congr rfl fun s _ => ?_
  simp only [moInitial]
  rw [← Finset.mul_sum, ← Finset.sum_div,
    show (∑ b, Real.exp (-β * E b)) = moBathPartition β E from rfl,
    div_self (moBathPartition_pos β E).ne', mul_one]

private lemma ev_final : moFinalExcited 10 evLam evE evG 1 = moGibbsExcited evε evG 1 := by
  rw [final_identity, moGibbsExcited, Finset.sum_div]
  rfl

private lemma ev_log :
    Real.log (2 * (Fintype.card (Fin 6) : ℝ) / (3 * (evG.card : ℝ) * (4 / Real.exp 1))) = 1 := by
  have he := Real.exp_pos 1
  rw [show 2 * (Fintype.card (Fin 6) : ℝ) / (3 * (evG.card : ℝ) * (4 / Real.exp 1)) =
      Real.exp 1 by simp [evG]; field_simp; ring, Real.log_exp]

private lemma ev_E0 : (1 : ℝ) = moPowerThreshold 2 1 (1 / 2) (1 + 0)
    (Real.log (2 * (Fintype.card (Fin 6) : ℝ) / (3 * (evG.card : ℝ) * (4 / Real.exp 1)))) := by
  rw [ev_log, moPowerThreshold]
  norm_num

private lemma ev_S1 : moPowerEntropy 2 1 (1 / 2) 1 = 2 := by simp [moPowerEntropy]

private lemma ev_S2 : moPowerEntropy 2 1 (1 / 2) (1 + (1 + 0)) = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
  simp [moPowerEntropy]
  norm_num

private lemma ev_count (X : ℝ) (hX : 0 ≤ X) : (moBathCount evE X : ℝ) = 8 := by
  simp [moBathCount, evE, hX]

private lemma ev_low : Real.exp (moPowerEntropy 2 1 (1 / 2) 1) ≤ moBathCount evE 1 := by
  rw [ev_S1, ev_count 1 zero_le_one, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have := Real.exp_one_lt_d9
  have := Real.exp_pos 1
  nlinarith

private lemma ev_up : (moBathCount evE (1 + (1 + 0)) : ℝ) ≤
    4 / Real.exp 1 * Real.exp (moPowerEntropy 2 1 (1 / 2) (1 + (1 + 0))) := by
  rw [ev_S2, ev_count _ (by norm_num)]
  have hs : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have he := Real.exp_pos 1
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp : Real.exp 1 * Real.exp 1 ≤ Real.exp (2 * (2 : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  nlinarith

private lemma ev_dg : 3 * (evG.card : ℝ) * (4 / Real.exp 1) < 2 * (Fintype.card (Fin 6) : ℝ) := by
  rw [show (evG.card : ℝ) = 1 by simp [evG], show (Fintype.card (Fin 6) : ℝ) = 6 by simp]
  have h : 4 / Real.exp 1 < 4 := div_lt_self (by norm_num) (by linarith [Real.exp_one_gt_d9])
  linarith

private lemma ev_ZB : moBathPartition 10 evE = 8 := by simp [moBathPartition, evE]

private lemma ev_logZ : Real.log (moBathPartition 10 evE) ≤ 3 * 1 := by
  rw [ev_ZB, mul_one, Real.log_le_iff_le_exp (by norm_num)]
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h3]
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he2 3]

private lemma ev_rate : moDomRate 3 (evG.card : ℝ) evLamMin 1 ≤ 10 := by
  unfold moDomRate
  rw [div_one]
  have hZ := evZ_pos
  have hval : 3 / ((evG.card : ℝ) * evLamMin) = 3 * evZ * Real.exp 1 := by
    simp only [evG, card_singleton, Nat.cast_one, one_mul, evLamMin, Real.exp_neg]
    field_simp
  rw [hval]
  have hpos : 0 < 3 * evZ * Real.exp 1 := by positivity
  have hle : 3 * evZ * Real.exp 1 ≤ Real.exp 7 := by
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
    have hpow : (2 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he2 7
    have := evZ_le
    nlinarith [Real.exp_pos 1]
  have := (Real.log_le_iff_le_exp hpos).2 hle
  have : max (Real.log (3 * evZ * Real.exp 1)) 0 ≤ 7 := max_le this (by norm_num)
  linarith

private lemma ev_onset :
    moDomTime 2 (1 / 2) 1
      (Real.log (2 * (Fintype.card (Fin 6) : ℝ) / (3 * (evG.card : ℝ) * (4 / Real.exp 1)))) 10
      (moDomRate 3 (evG.card : ℝ) evLamMin 1) ≤ 1 := by
  rw [ev_log, moDomTime]
  have hA : 0 ≤ moDomRate 3 (evG.card : ℝ) evLamMin 1 := by
    unfold moDomRate
    have : 0 ≤ max (Real.log (3 / ((evG.card : ℝ) * evLamMin))) 0 / 1 :=
      div_nonneg (le_max_right _ _) zero_le_one
    linarith
  have h := Real.rpow_le_one (div_nonneg hA (by norm_num : (0 : ℝ) ≤ 10))
    ((div_le_one (by norm_num)).2 ev_rate) (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)
  norm_num at h ⊢
  exact h

/-- The eventual radiation time law applies to the witness at `t = 1 ≥ t₀`. -/
example :
    1 / (2 * 10 * 1 ^ 1 *
        (2 * 2 * 1 / Real.log (2 * (Fintype.card (Fin 6) : ℝ) /
          (3 * (evG.card : ℝ) * (4 / Real.exp 1)))) ^ (((1 : ℕ) : ℝ) + 1)) *
      (1 : ℝ) ^ (-(2 * ((1 : ℕ) : ℝ) + 1)) ≤ 1 :=
  mo_radiation_eventual_time_bound evε evE evLam evG 1 (β := 10) (Δ := 1) (J := 1) (w := 0)
    (lamMin := evLamMin) (T' := 1) (α := 2) (V := 1) (ν := 1 / 2) (κ := 4 / Real.exp 1)
    (E₀ := 1) (t := 1) (v := 1) (u := 1) (c := 3) (V₀ := 1) (u₀ := 1) 1 le_rfl
    (by norm_num) (by norm_num) one_pos one_pos (div_pos (Real.exp_pos _) evZ_pos)
    (fun s => div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by
      have := evε_le s; rw [div_one]; linarith)) evZ_pos.le)
    (fun y x => by rw [Matrix.one_apply]; split_ifs <;> norm_num)
    (fun y => by simp [Matrix.one_apply])
    (fun x => by simp [Matrix.one_apply, eq_comm])
    ⟨0, by simp [evG]⟩
    (fun s hs => by simp [evG] at hs; simp [hs, evε])
    (fun s hs => by simp [evG] at hs; simp [hs, evε])
    evε_le
    (fun y x hyx => by
      rw [Matrix.one_apply] at hyx
      split_ifs at hyx with h
      · simp [h]
      · exact absurd rfl hyx)
    ev_final (by norm_num) (by norm_num) (div_pos (by norm_num) (Real.exp_pos 1))
    ev_dg ev_E0 ev_low ev_up one_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ev_logZ one_pos le_rfl one_pos (by norm_num) ev_onset

/-! Known answers. -/

/-- Onset time for `α = 2`, `ν = 1/2`, `u₀ = 1`, `ℓ = 1`, `β = 10`, `A = 10`: `t₀ = 1`. -/
example : moDomTime 2 (1 / 2) 1 1 10 10 = 1 := by
  norm_num [moDomTime]

/-- Dominance rate with `c = 1`, `g = 1`, `λ_min = 3`, `V₀ = 2`: `log 1 = 0`, so `A = 1`. -/
example : moDomRate 1 1 3 2 = 1 := by
  norm_num [moDomRate]

end Coelestis.Thermodynamics
