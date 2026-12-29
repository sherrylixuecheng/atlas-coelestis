import Coelestis.Thermodynamics.CoolingPowerEntropyTimeLaw

set_option autoImplicit false
open Finset
namespace Coelestis.Thermodynamics

/-! Joint witness. A six-level system (`σ = Fin 6`, ground `{0}`, excited energies `1`, so
`d = 6`, `g = 1`, `Δ = J = 1`) starts in its Gibbs state at `T' = 1`. The bath has eight levels at
energy `0` (`β = 10`), the protocol is the identity (`w = 0`). The bath entropy is
`S(E) = 2 · 1^{1/2} · E^{1/2}` (`α = 2`, `V = 1`, `ν = 1/2`) with slack `κ = 4/e`, so
`ℓ = log(2·6/(3·1·4/e)) = 1`, `E₀ = 1`, `S(E₀) = 2`, `S(E₀ + 1) = 2√2`, and
`e^2 ≤ N(1) = 8 ≤ (4/e) e^{2√2}`. With `t = v = u = 1` and `D = 1` every hypothesis of
`mo_power_entropy_time_bound` (hence of `mo_power_entropy_temperature_bound`) holds at once. -/

private noncomputable def peε : Fin 6 → ℝ := fun s => if s = 0 then 0 else 1
private def peE : Fin 8 → ℝ := fun _ => 0
private def peG : Finset (Fin 6) := {0}
private noncomputable def peZ : ℝ := ∑ s, Real.exp (-peε s / 1)
private noncomputable def peLam : Fin 6 → ℝ := fun s => Real.exp (-peε s / 1) / peZ
private noncomputable def peLamMin : ℝ := Real.exp (-1) / peZ

private lemma peε_nonneg (s : Fin 6) : 0 ≤ peε s := by unfold peε; split_ifs <;> norm_num
private lemma peε_le (s : Fin 6) : peε s ≤ 1 := by unfold peε; split_ifs <;> norm_num

private lemma peZ_pos : 0 < peZ := Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

private lemma peZ_le : peZ ≤ 6 := by
  calc peZ ≤ ∑ _s : Fin 6, (1 : ℝ) := Finset.sum_le_sum fun s _ => by
        rw [Real.exp_le_one_iff, div_one, neg_nonpos]; exact peε_nonneg s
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

private lemma pe_final : moFinalExcited 10 peLam peE peG 1 = moGibbsExcited peε peG 1 := by
  rw [final_identity, moGibbsExcited, Finset.sum_div]
  rfl

private lemma pe_log :
    Real.log (2 * (Fintype.card (Fin 6) : ℝ) / (3 * (peG.card : ℝ) * (4 / Real.exp 1))) = 1 := by
  have he := Real.exp_pos 1
  rw [show 2 * (Fintype.card (Fin 6) : ℝ) / (3 * (peG.card : ℝ) * (4 / Real.exp 1)) =
      Real.exp 1 by simp [peG]; field_simp; ring, Real.log_exp]

private lemma pe_E0 : (1 : ℝ) = moPowerThreshold 2 1 (1 / 2) (1 + 0)
    (Real.log (2 * (Fintype.card (Fin 6) : ℝ) / (3 * (peG.card : ℝ) * (4 / Real.exp 1)))) := by
  rw [pe_log, moPowerThreshold]
  norm_num

private lemma pe_S1 : moPowerEntropy 2 1 (1 / 2) 1 = 2 := by simp [moPowerEntropy]

private lemma pe_S2 : moPowerEntropy 2 1 (1 / 2) (1 + (1 + 0)) = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
  simp [moPowerEntropy]
  norm_num

private lemma pe_count (X : ℝ) (hX : 0 ≤ X) : (moBathCount peE X : ℝ) = 8 := by
  simp [moBathCount, peE, hX]

private lemma pe_low : Real.exp (moPowerEntropy 2 1 (1 / 2) 1) ≤ moBathCount peE 1 := by
  rw [pe_S1, pe_count 1 zero_le_one, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have := Real.exp_one_lt_d9
  have := Real.exp_pos 1
  nlinarith

private lemma pe_up : (moBathCount peE (1 + (1 + 0)) : ℝ) ≤
    4 / Real.exp 1 * Real.exp (moPowerEntropy 2 1 (1 / 2) (1 + (1 + 0))) := by
  rw [pe_S2, pe_count _ (by norm_num)]
  have hs : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have he := Real.exp_pos 1
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp : Real.exp 1 * Real.exp 1 ≤ Real.exp (2 * (2 : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  nlinarith

private lemma pe_dom : Real.log (3 * moBathPartition 10 peE / (peG.card * peLamMin)) -
    moPowerEntropy 2 1 (1 / 2) 1 ≤ 10 * 1 := by
  rw [pe_S1]
  have hZB : moBathPartition 10 peE = 8 := by simp [moBathPartition, peE]
  have hZ := peZ_pos
  have hval : 3 * moBathPartition 10 peE / (peG.card * peLamMin) =
      24 * peZ * Real.exp 1 := by
    rw [hZB]
    simp only [peG, card_singleton, Nat.cast_one, one_mul, peLamMin, Real.exp_neg]
    field_simp
    ring
  rw [hval]
  have hpos : 0 < 24 * peZ * Real.exp 1 := by positivity
  have hle : 24 * peZ * Real.exp 1 ≤ Real.exp 12 := by
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h12 : Real.exp 12 = Real.exp 1 ^ 12 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have hpow : (2 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 := pow_le_pow_left₀ (by norm_num) he2 12
    have := peZ_le
    nlinarith [Real.exp_pos 1]
  have := (Real.log_le_iff_le_exp hpos).2 hle
  linarith

private lemma pe_dg : 3 * (peG.card : ℝ) * (4 / Real.exp 1) < 2 * (Fintype.card (Fin 6) : ℝ) := by
  rw [show (peG.card : ℝ) = 1 by simp [peG], show (Fintype.card (Fin 6) : ℝ) = 6 by simp]
  have h : 4 / Real.exp 1 < 4 := div_lt_self (by norm_num) (by linarith [Real.exp_one_gt_d9])
  linarith

/-- The time law applies to the witness: `1 ≥ 1/(2·10·1·(2·2·1/ℓ)^2) · 1^{-3}` with `ℓ = 1`. -/
example :
    1 / (2 * 10 * 1 ^ 1 *
        (2 * 2 * 1 / Real.log (2 * (Fintype.card (Fin 6) : ℝ) /
          (3 * (peG.card : ℝ) * (4 / Real.exp 1)))) ^ (1 / (1 - 1 / 2 : ℝ))) *
      (1 : ℝ) ^ (-((1 : ℕ) + 1 / (1 - 1 / 2) : ℝ)) ≤ 1 :=
  mo_power_entropy_time_bound peε peE peLam peG 1 (β := 10) (Δ := 1) (J := 1) (w := 0)
    (lamMin := peLamMin) (T' := 1) (α := 2) (V := 1) (ν := 1 / 2) (κ := 4 / Real.exp 1)
    (E₀ := 1) (t := 1) (v := 1) (u := 1) 1
    (by norm_num) one_pos one_pos (div_pos (Real.exp_pos _) peZ_pos)
    (fun s => div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by
      have := peε_le s; rw [div_one]; linarith)) peZ_pos.le)
    (fun y x => by rw [Matrix.one_apply]; split_ifs <;> norm_num)
    (fun y => by simp [Matrix.one_apply])
    (fun x => by simp [Matrix.one_apply, eq_comm])
    ⟨0, by simp [peG]⟩
    (fun s hs => by simp [peG] at hs; simp [hs, peε])
    (fun s hs => by simp [peG] at hs; simp [hs, peε])
    peε_le
    (fun y x hyx => by
      rw [Matrix.one_apply] at hyx
      split_ifs at hyx with h
      · simp [h]
      · exact absurd rfl hyx)
    pe_final (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)
    (div_pos (by norm_num) (Real.exp_pos 1))
    pe_dg
    pe_E0 pe_low pe_up one_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    pe_dom

/-! Known answers. -/

/-- `S(4) = 2 · 4^{1/2} = 4` for `α = 2`, `V = 1`, `ν = 1/2`. -/
example : moPowerEntropy 2 1 (1 / 2) 4 = 4 := by
  rw [moPowerEntropy, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Threshold for `α = 1`, `V = 2`, `ν = 1/2`, `δ = 2`, `ℓ = 1/2`: `E₀ = 2 · 2^2 = 8`. -/
example : moPowerThreshold 1 2 (1 / 2) 2 (1 / 2) = 8 := by
  rw [moPowerThreshold, show (1 : ℝ) / (1 - 1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

end Coelestis.Thermodynamics
