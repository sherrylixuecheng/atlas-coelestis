import Coelestis.Organic.BronstedCatalysis

/-!
# Tests for OR-06 · Brønsted catalysis law

1. **The hypotheses can hold together**: a two-acid family (`ι = Bool`) with `k_B = h = R = T = 1`,
   `ΔG° = (0, 1)`, `α = 1/2`, `c = 1` and `ΔG‡ = α ΔG° + c`, `K_a = exp(−ΔG°)`, `k = eyringRate`
   satisfies every hypothesis of the theorems, including `0 ≤ α ≤ 1` and `K_a,j ≤ K_a,i`.
2. **Known answer, Brønsted law**: for that family the law gives
   `log₁₀ kᵢ = (1/2) log₁₀ K_a,i − 1/ln 10`; for the acid with `ΔG° = 0` (`K_a = 1`) this is
   `log₁₀ k = −1/ln 10`, i.e. `k = e⁻¹`, which agrees with the Eyring form directly.
3. **Known answer, ratio**: `k_false / k_true = (K_false / K_true)^{1/2} = e^{1/2}`.
4. **Known answer, Marcus**: `α = transferCoeff λ x` is `1/2` at `x = 0`, `1/4` at `x = −λ/2`,
   `3/4` at `x = λ/2` (here `λ = 1`); the secant slope between `x = −1/2` and `x = 1/2` is `1/2`,
   the value at the midpoint `0`.
-/

namespace Coelestis.Organic.Test.Bronsted

open ChemPaperLib.Electrochemistry.Marcus

/-- Dissociation free energies of a two-acid family: `true ↦ 1`, `false ↦ 0`. -/
private noncomputable def dG0 : Bool → ℝ := fun b => if b then 1 else 0
private noncomputable def dGa : Bool → ℝ := fun b => 1 / 2 * dG0 b + 1
private noncomputable def Ka : Bool → ℝ := fun b => Real.exp (-dG0 b / (1 * 1))
private noncomputable def k : Bool → ℝ := fun b => eyringRate 1 1 1 1 (dGa b)

/-- The acid with `ΔG° = 0` is the stronger one. -/
private lemma Ka_le : Ka true ≤ Ka false := by
  simp only [Ka, dG0, ite_true, Bool.false_eq_true, ite_false]
  exact Real.exp_le_exp.mpr (by norm_num)

/-- Non-vacuity: all hypotheses hold together for the two-acid family. -/
example : (0 : ℝ) < 1 ∧ (∀ i, Ka i = Real.exp (-dG0 i / (1 * 1))) ∧
    (∀ i, k i = eyringRate 1 1 1 1 (dGa i)) ∧ (∀ i, dGa i = 1 / 2 * dG0 i + 1) ∧
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧ Ka true ≤ Ka false := by
  exact ⟨one_pos, fun _ => rfl, fun _ => rfl, fun _ => rfl, by norm_num, by norm_num, Ka_le⟩

/-- The Brønsted law for the family, at the acid with `ΔG° = 0`. -/
example : Real.logb 10 (k false) =
    1 / 2 * Real.logb 10 (Ka false) + (Real.logb 10 (1 * 1 / 1) - 1 / (1 * 1 * Real.log 10)) :=
  bronsted_law one_pos one_pos one_pos one_pos (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) false

/-- Known answer: directly, `k false = e⁻¹` and `K_a false = 1`. -/
example : k false = Real.exp (-1) ∧ Ka false = 1 := by
  constructor
  · simp only [k, eyringRate, dGa, dG0, Bool.false_eq_true, ite_false]; norm_num
  · simp [Ka, dG0]

/-- Known answer: so `log₁₀ k false = −1/ln 10`, which is what the law gives. -/
example : Real.logb 10 (k false) = -1 / Real.log 10 := by
  rw [bronsted_law (dG0 := dG0) (dGa := dGa) (k := k) (Ka := Ka) (α := 1 / 2) (c := 1) one_pos one_pos one_pos one_pos (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) false]
  simp [Ka, dG0]; ring

/-- Ratio form for the family: `k false / k true = (e¹)^{1/2} = e^{1/2}`. -/
example : k false / k true = Real.exp (1 / 2) := by
  rw [bronsted_rate_ratio (dG0 := dG0) (dGa := dGa) (k := k) (Ka := Ka) (α := 1 / 2) (c := 1) one_pos one_pos one_pos one_pos (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) false true]
  simp only [Ka, dG0, ite_true, Bool.false_eq_true, ite_false]
  rw [← Real.exp_sub, ← Real.exp_mul]
  norm_num

/-- Brønsted range for the family: the stronger acid (`false`) is faster, by at most `e`. -/
example : k true ≤ k false ∧ k false / k true ≤ Ka false / Ka true :=
  bronsted_rate_ratio_bounds (α := 1 / 2) (c := 1) one_pos one_pos one_pos one_pos (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (by norm_num) (by norm_num) Ka_le

/-- Known answers for the Marcus coefficient with `λ = 1`. -/
example : transferCoeff 1 0 = 1 / 2 ∧ transferCoeff 1 (-1 / 2) = 1 / 4 ∧
    transferCoeff 1 (1 / 2) = 3 / 4 := by
  norm_num [transferCoeff]

/-- The theorem agrees: `α(0) = 1/2`, and `α(1/2) ∈ (0, 1)`. -/
example : transferCoeff 1 0 = 1 / 2 ∧ transferCoeff 1 (1 / 2) ∈ Set.Ioo 0 1 :=
  ⟨(bronsted_marcus_alpha one_pos).1,
    ((bronsted_marcus_alpha one_pos).2.2.1 (1 / 2)).mp (by rw [abs_lt]; constructor <;> norm_num)⟩

/-- Secant Brønsted slope between `x = −1/2` and `x = 1/2` with `λ = 1` is `α(0) = 1/2`. -/
example : (Real.logb 10 (eyringRate 1 1 1 1 (marcusBarrier 1 (1 / 2))) -
      Real.logb 10 (eyringRate 1 1 1 1 (marcusBarrier 1 (-1 / 2)))) /
    (Real.logb 10 (Real.exp (-(1 / 2) / (1 * 1))) -
      Real.logb 10 (Real.exp (-(-1 / 2) / (1 * 1)))) = 1 / 2 := by
  rw [bronsted_marcus_secant one_pos one_pos one_pos one_pos one_pos (by norm_num)]
  norm_num [transferCoeff]

/-! ### OR-06.8 and OR-06.9: the Marcus model

5. **Non-vacuity, approximate law**: with `λ = 1`, `d = 0`, `δ = 1/2` and `ΔG° = (1/2, 0)`, every
   hypothesis of `bronsted_law_of_marcus` holds.
6. **Known answer, second difference**: `B(2) − 2B(1) + B(0) = 9/4 − 2 + 1/4 = 1/2 = s²/(2λ)` for
   `λ = s = 1`, which is why `marcus_not_linear` applies at `x = 0`, `s = 1`.
-/

private noncomputable def dG0M : Bool → ℝ := fun b => if b then 1 / 2 else 0
private noncomputable def KaM : Bool → ℝ := fun b => Real.exp (-dG0M b / (1 * 1))
private noncomputable def kM : Bool → ℝ := fun b => eyringRate 1 1 1 1 (marcusBarrier 1 (dG0M b + 0))

/-- The window hypothesis `|ΔG° + d| ≤ δ` holds for both acids with `δ = 1/2`. -/
private lemma dG0M_small : ∀ b, |dG0M b + 0| ≤ 1 / 2 := by
  intro b; cases b <;> norm_num [dG0M, abs_of_nonneg]

/-- The approximate Brønsted law for the Marcus family. -/
example : |Real.logb 10 (kM true / kM false) - 1 / 2 * Real.logb 10 (KaM true / KaM false)| ≤
    1 / 2 / (2 * 1) * |Real.logb 10 (KaM true / KaM false)| :=
  bronsted_law_of_marcus one_pos one_pos one_pos one_pos one_pos (fun _ => rfl) (fun _ => rfl)
    dG0M_small true false

/-- Known answer: the second difference of the Marcus barrier with `λ = 1`, step `1`. -/
example : marcusBarrier 1 2 - 2 * marcusBarrier 1 1 + marcusBarrier 1 0 = 1 / 2 := by
  norm_num [marcusBarrier]

/-- Three equally spaced acids never satisfy an exact linear relation in the Marcus model. -/
example : ¬ ∃ α c : ℝ, marcusBarrier 1 0 = α * 0 + c ∧ marcusBarrier 1 (0 + 1) = α * (0 + 1) + c ∧
    marcusBarrier 1 (0 + 2 * 1) = α * (0 + 2 * 1) + c :=
  marcus_not_linear one_pos one_ne_zero

end Coelestis.Organic.Test.Bronsted
