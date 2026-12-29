import Coelestis.Thermodynamics.CoolingProtocolFamilyDivergence

set_option autoImplicit false
open Filter Topology
namespace Coelestis.Thermodynamics

/-! A qubit (gap `Δ = 1`) at bath inverse temperature `β = 1`, coupled to a two-level bath with
energies `(0, a)`. The joint swap `|excited, 0⟩ ↔ |ground, 1⟩` is a doubly stochastic
permutation and leaves the qubit with excited population `e^{-a}/(1 + e^{-a})`, the Gibbs value
at `T = 1/a`. Choosing `a = 1/T` gives a family of protocols reaching every `T > 0`. -/

private def pfσ : Equiv.Perm (Bool × Fin 2) := Equiv.swap (true, 0) (false, 1)

private noncomputable def pfP : Matrix (Bool × Fin 2) (Bool × Fin 2) ℝ :=
  fun y x => if x = pfσ y then 1 else 0

private noncomputable def pfE (a : ℝ) : Fin 2 → ℝ := ![0, a]

private lemma pfP_cooling : IsCoolingTransition pfP := by
  refine ⟨?_, ?_, ?_⟩
  · intro y x
    simp only [pfP]
    split <;> norm_num
  · intro y
    simp [pfP]
  · intro x
    have h (y : Bool × Fin 2) : (x = pfσ y) ↔ (y = pfσ x) := by
      rw [eq_comm, pfσ, Equiv.swap_apply_eq_iff]
    simp only [pfP, h]
    simp

private lemma pfPopulation (a : ℝ) :
    coolingExcitedPopulation 1 1 (pfE a) pfP =
      Real.exp (-a) / (1 + Real.exp (-a)) := by
  have h1 : Real.exp (-a + -1) = Real.exp (-a) * Real.exp (-1) := by
    rw [← Real.exp_add]
  simp [coolingExcitedPopulation, coolingPartition, coolingGibbsWeight, pfP, pfσ, pfE,
    Fintype.sum_prod_type, Fin.sum_univ_two, Equiv.swap_apply_def]
  rw [h1]
  have hpos : 0 < 1 + Real.exp (-a) := by positivity
  have hpos' : 0 < 1 + Real.exp (-1) := by positivity
  field_simp
  ring

private lemma pfPopulation_T (T : ℝ) :
    coolingExcitedPopulation 1 1 (pfE (1 / T)) pfP =
      Real.exp (-1 / T) / (1 + Real.exp (-1 / T)) := by
  rw [pfPopulation, neg_div]

/-- Joint energy changes along allowed swap transitions are at most `a + 1` when `a > 0`. -/
private lemma pfWork {a : ℝ} (ha : 0 < a) (y x : Bool × Fin 2) (hyx : pfP y x ≠ 0) :
    coolingJointEnergy 1 (pfE a) x - coolingJointEnergy 1 (pfE a) y ≤ a + 1 := by
  have hx : x = pfσ y := by
    by_contra hne
    exact hyx (by simp [pfP, hne])
  subst hx
  rcases y with ⟨b, i⟩
  fin_cases i <;> cases b <;>
    simp [coolingJointEnergy, pfσ, pfE, Equiv.swap_apply_def] <;> linarith

/-- Joint witness: one family of protocols satisfies every hypothesis of the time-plus-work
theorem at once (bandwidth window `[0, 1/T]`, linear access with `rate = 1`, work cap
`1/T + 1`). -/
example : Tendsto (fun T : ℝ => 1 / T + (1 / T + 1)) (𝓝[>] (0 : ℝ)) atTop :=
  cooling_family_time_work_diverges (ι := fun _ => Fin 2) (β := 1) (Δ := 1) (rate := 1)
    one_pos one_pos one_pos (fun T => pfE (1 / T)) (fun _ => pfP)
    (fun _ => 0) (fun T => 1 / T) (fun T => 1 / T) (fun T => 1 / T + 1)
    (by
      filter_upwards [eventually_mem_nhdsWithin] with T hT b
      have hT' : (0 : ℝ) < T := hT
      fin_cases b <;> simp [pfE, hT'.le])
    (Eventually.of_forall fun _ => pfP_cooling)
    (Eventually.of_forall pfPopulation_T)
    (Eventually.of_forall fun T => by simp)
    (by
      filter_upwards [eventually_mem_nhdsWithin] with T hT y x hyx
      have hT' : (0 : ℝ) < T := hT
      exact pfWork (one_div_pos.mpr hT') y x hyx)

/-- Joint witness for the bath-size theorem: `N T = ⌈1/T⌉₊` bath terms, each of width at most
`1`, each carrying energy `1/(T · N T)` on the upper level. -/
example : Tendsto (fun T : ℝ => ⌈1 / T⌉₊) (𝓝[>] (0 : ℝ)) atTop := by
  have hsum (T : ℝ) (hT : 0 < T) :
      (fun i => ∑ _j : Fin ⌈1 / T⌉₊, pfE (1 / (T * ⌈1 / T⌉₊)) i) = pfE (1 / T) := by
    have hN : (0 : ℝ) < ⌈1 / T⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr (one_div_pos.mpr hT)
    funext i
    fin_cases i
    · simp [pfE]
    · simp [pfE]
      field_simp
  refine cooling_family_bath_size_diverges (ι := fun _ => Fin 2) (β := 1) (Δ := 1) (J := 1)
    one_pos one_pos one_pos (fun T => ⌈1 / T⌉₊)
    (fun T _ => pfE (1 / (T * ⌈1 / T⌉₊))) (fun _ _ => 0) (fun _ => pfP) ?_
    (Eventually.of_forall fun _ => pfP_cooling) ?_
  · filter_upwards [eventually_mem_nhdsWithin] with T hT j i
    have hT' : (0 : ℝ) < T := hT
    have hN : (0 : ℝ) < ⌈1 / T⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr (one_div_pos.mpr hT')
    have hle : 1 ≤ T * ⌈1 / T⌉₊ := by
      have := Nat.le_ceil (1 / T)
      rw [div_le_iff₀ hT'] at this
      linarith
    have hpos : 0 < T * ⌈1 / T⌉₊ := mul_pos hT' hN
    fin_cases i
    · simp [pfE]
    · show (0 : ℝ) ≤ 1 / (T * ⌈1 / T⌉₊) ∧ 1 / (T * ⌈1 / T⌉₊) ≤ 0 + 1
      rw [zero_add]
      exact ⟨(one_div_pos.mpr hpos).le, (div_le_one hpos).mpr hle⟩
  · filter_upwards [eventually_mem_nhdsWithin] with T hT
    rw [hsum T hT]
    exact pfPopulation_T T

/-- Known answer: the bandwidth floor `Δ/(βT) - Δ` at `β = Δ = 1`, `T = 1/2` equals `1`, and the
witness window width `1/T = 2` respects it. -/
example : (1 : ℝ) / (1 * (1 / 2)) - 1 = 1 ∧ (1 : ℝ) / (1 * (1 / 2)) - 1 ≤ 1 / (1 / 2) := by
  norm_num

/-- Known answer: at `a = 2` (target `T = 1/2`) the swap's largest allowed energy change is
`a - Δ = 1`, and the work bound reads `Δ/T = 2 ≤ 1 + log(1 + e)`. -/
example : (1 : ℝ) / (1 / 2) ≤ 1 * 1 + Real.log (1 + Real.exp (1 * 1)) := by
  have hle := cooling_gap_over_temperature_le_work (β := 1) (Δ := 1) (W := 1) (T := 1 / 2)
    (pfE 2) pfP one_pos pfP_cooling (fun y x hyx => by
      have hx : x = pfσ y := by
        by_contra hne
        exact hyx (by simp [pfP, hne])
      subst hx
      rcases y with ⟨b, i⟩
      fin_cases i <;> cases b <;>
        simp [coolingJointEnergy, pfσ, pfE, Equiv.swap_apply_def, one_add_one_eq_two])
    (by rw [pfPopulation]; norm_num)
  exact hle

end Coelestis.Thermodynamics
