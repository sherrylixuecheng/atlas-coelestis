import Coelestis.Thermodynamics.CoolingCountableWeight
import CoelestisTest.Thermodynamics.CoolingCountableBath
import CoelestisTest.Thermodynamics.CoolingRealLineWeight

set_option autoImplicit false
open Finset MeasureTheory

namespace Coelestis.Thermodynamics

/-! Round 21 tests: the harmonic-oscillator bath `E_k = k` with the real-line weight register. -/

/-- Known answer: the symbol of the point displacement `ν = δ_0` is `â(ξ) = a(0)`. -/
theorem r21_symbol_dirac (a : ℝ → ℂ) (ξ : ℝ) : moMeasSymbol (Measure.dirac 0) a ξ = a 0 := by
  rw [moMeasSymbol, MeasureTheory.integral_dirac]
  simp [mo_chi_zero]

/-- Known answer: `∫ a(t) T_t ψ dδ_0(t) = a(0) ψ`. -/
theorem r21_apply_dirac (a : ℝ → ℂ) (ψ : MoWeightL2) :
    moMeasApply (Measure.dirac 0) a ψ = a 0 • ψ := by
  rw [moMeasApply, MeasureTheory.integral_dirac, mo_shift_zero]

/-- Known answer: `ν = δ_0`, `A ≡ 1`, weight in the indicator state `1_{[0,1]}` give the identity
transition on any (possibly infinite) index set. -/
theorem r21_identity_transition {Y : Type*} [DecidableEq Y] (y x : Y) :
    moMeasTransitionI (Measure.dirac 0) (fun _ => (1 : Matrix Y Y ℂ)) (fun _ : Unit => (1 : ℝ))
      (fun _ => r14Psi) y x = if y = x then 1 else 0 := by
  unfold moMeasTransitionI
  rw [tsum_fintype, Fintype.sum_unique]
  simp only [r21_apply_dirac, norm_smul, mul_pow, r14_psi_norm, Matrix.one_apply]
  split_ifs <;> simp

theorem r21_unit_hasSum : HasSum (fun _ : Unit => (1 : ℝ)) 1 := by
  simp

/-- The identity unitary on `ℓ²(Fin 2 × ℕ)` has the symbol of `A ≡ 1`, `ν = δ_0`. -/
theorem r21_symbol_identity (ξ : ℝ) (y x : Fin 2 × ℕ) :
    (LinearIsometryEquiv.refl ℂ (lp (fun _ : Fin 2 × ℕ => ℂ) 2) (lp.single 2 x (1 : ℂ))) y =
      moMeasSymbol (Measure.dirac 0)
        (fun t => (fun _ => (1 : Matrix (Fin 2 × ℕ) (Fin 2 × ℕ) ℂ)) t y x) ξ := by
  rw [r21_symbol_dirac]
  simp [Pi.single_apply, Matrix.one_apply]

/-- **Non-vacuity of the floor TH-35.47 with an infinite bath spectrum**: harmonic-oscillator bath
`E_k = k` at `β = 1`, two-level system, uniform populations `1/2`, real-line weight in the
indicator state, `ν = δ_0`, `A ≡ 1`, `u_ξ = 1`, work cap `w = 0`. -/
theorem r21_harmonic_weight_floor_witness (X : ℝ) :
    moExcitedFloorI 1 (fun k : ℕ => (k : ℝ)) ({0} : Finset (Fin 2)) (1 / 2) 1 0 X ≤
      moFinalExcitedI 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun k : ℕ => (k : ℝ)) {0}
        (moMeasTransitionI (Measure.dirac 0) (fun _ => (1 : Matrix (Fin 2 × ℕ) (Fin 2 × ℕ) ℂ))
          (fun _ : Unit => (1 : ℝ)) (fun _ => r14Psi)) :=
  mo_meas_countable_excited_population_floor (Measure.dirac 0) r20Eps _ _ _ _
    (fun _ => LinearIsometryEquiv.refl ℂ _) _ _ (r20_harmonic_summable one_pos) zero_le_one
    (by norm_num) (fun _ => le_rfl) (fun _ _ => integrable_const _) r21_symbol_identity
    (fun y x hlt => Filter.Eventually.of_forall fun t => by
      have hyx : y ≠ x := by
        rintro rfl
        simp at hlt
      simp [hyx])
    (fun _ => zero_le_one) r21_unit_hasSum (fun _ => r14_psi_norm)
    (fun s hs => by simp [r20Eps, Finset.mem_singleton.1 hs])
    (fun s => by unfold r20Eps; split_ifs <;> norm_num)

/-- In that witness the transition is the identity, so the final excited population is the
initial one, `1/2`, and the floor at `X = 1` is the positive number `(1 - e^{-1})/(2e)`. -/
theorem r21_harmonic_weight_final :
    moFinalExcitedI 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun k : ℕ => (k : ℝ)) {0}
        (moMeasTransitionI (Measure.dirac 0) (fun _ => (1 : Matrix (Fin 2 × ℕ) (Fin 2 × ℕ) ℂ))
          (fun _ : Unit => (1 : ℝ)) (fun _ => r14Psi)) = 1 / 2 := by
  have hfun : moMeasTransitionI (Measure.dirac 0)
      (fun _ => (1 : Matrix (Fin 2 × ℕ) (Fin 2 × ℕ) ℂ)) (fun _ : Unit => (1 : ℝ))
      (fun _ => r14Psi) = fun y x => if y = x then 1 else 0 := by
    funext y x
    exact r21_identity_transition y x
  rw [hfun, r20_final_excited_identity 1 _ _ _ (r20_harmonic_summable one_pos), Finset.sum_const,
    nsmul_eq_mul]
  have hcard : (univ.filter fun s : Fin 2 => s ∉ ({0} : Finset (Fin 2))).card = 1 := by decide
  rw [hcard]
  norm_num

/-- **Joint witness for the time law TH-35.50** (countable bath × real-line weight): for every
`D ≥ 1` there is `t₁ ≥ 1` such that for every `t ≥ t₁` the six-level system Gibbs at `T' = 1`, the
countable power-law bath of `mo_countable_power_bath_family` (`V = t^D`, `ν = D/(D+1)`, `β = 1`, `κ = 2`, no cutoff), the
real-line weight in the indicator state, `ν' = δ_0`, `A ≡ 1`, `u_ξ = 1` and `w = t - 1` satisfy every
hypothesis of `mo_meas_countable_radiation_eventual_time_bound`; its conclusion is returned. The
protocol does not cool, so this shows joint satisfiability only. -/
theorem r21_countable_weight_time_law_witness (D : ℕ) (hD : 1 ≤ D) :
    ∃ t₁ : ℝ, 1 ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t →
      1 / (2 * 1 * 1 ^ D *
        (2 * Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2)) * 1 /
          Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2))) ^ ((D : ℝ) + 1)) *
        t ^ (-(2 * (D : ℝ) + 1)) ≤ 1 := by
  set ℓ : ℝ := Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2)) with hℓdef
  set ν : ℝ := (D : ℝ) / (D + 1) with hνdef
  set c : ℝ := moPowerBathRate ℓ 1 ν + Real.log 3 with hcdef
  refine ⟨max 1 (moDomTime ℓ ν 1 ℓ 1 (moDomRate c moWitnessGround.card moWitnessLamMin 1)),
    le_max_left _ _, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hℓ2 : ℓ = Real.log 2 := by
    rw [hℓdef]
    norm_num [moWitnessGround]
  have hℓ : 0 < ℓ := by rw [hℓ2]; exact Real.log_pos (by norm_num)
  have hν0 : 0 < ν := div_pos (by linarith) (by linarith)
  have hν1 : ν < 1 := by
    rw [hνdef, div_lt_one (by linarith)]; linarith
  have hV1 : 1 ≤ t ^ D := one_le_pow₀ ht1
  have hZS : 0 < ∑ r, Real.exp (-moWitnessEps r / 1) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hTop : ∀ s, moWitnessEps s ≤ 1 := fun s => by unfold moWitnessEps; split_ifs <;> norm_num
  obtain ⟨-, hSum, hB, hZ⟩ := mo_countable_power_bath_family (β := 1) hℓ one_pos hν0 hν1 hV1
  have hE₀ : 0 ≤ moPowerThreshold ℓ (t ^ D) ν (1 + (t - 1)) ℓ := by
    unfold moPowerThreshold
    have : 0 ≤ ℓ * ν * (1 + (t - 1)) / ℓ :=
      div_nonneg (mul_nonneg (mul_nonneg hℓ.le hν0.le) (by linarith)) hℓ.le
    positivity
  have hc0 : 0 ≤ c := by
    have := mo_power_gain_le hℓ one_pos hν0 hν1 (le_refl 0)
    rw [Real.zero_rpow (one_div_pos.2 hν0).ne'] at this
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    rw [hcdef]
    linarith
  have hfun : moMeasTransitionI (Measure.dirac 0)
      (fun _ => (1 : Matrix (Fin 6 × ℕ) (Fin 6 × ℕ) ℂ)) (fun _ : Unit => (1 : ℝ))
      (fun _ => r14Psi) = fun y x => if y = x then 1 else 0 := by
    funext y x
    exact r21_identity_transition y x
  exact mo_meas_countable_radiation_eventual_time_bound (σ := Fin 6) (ι := ℕ) (Measure.dirac 0)
    moWitnessEps (moPowerBathEnergyN ℓ (t ^ D) ν) moWitnessLam moWitnessGround
    (fun _ => (1 : Matrix (Fin 6 × ℕ) (Fin 6 × ℕ) ℂ))
    (fun _ => LinearIsometryEquiv.refl ℂ _) (fun _ : Unit => (1 : ℝ)) (fun _ => r14Psi)
    (β := 1) (Δ := 1) (J := 1) (w := t - 1) (lamMin := moWitnessLamMin) (T' := 1) (α := ℓ)
    (V := t ^ D) (ν := ν) (κ := 2) (E₀ := moPowerThreshold ℓ (t ^ D) ν (1 + (t - 1)) ℓ)
    (t := t) (v := 1) (u' := 1) (c := c) (V₀ := 1) (u₀ := 1) D hD rfl hSum one_pos one_pos
    one_pos (div_pos (Real.exp_pos _) hZS)
    (fun s => div_le_div_of_nonneg_right (Real.exp_le_exp.2
      (by have := hTop s; rw [div_one]; linarith)) hZS.le)
    (fun _ _ => integrable_const _)
    (fun ξ y x => by rw [r21_symbol_dirac]; simp [Pi.single_apply, Matrix.one_apply])
    (fun y x hlt => Filter.Eventually.of_forall fun s => by
      have hyx : y ≠ x := by
        rintro rfl
        have : t - 1 < 0 := by simpa using hlt
        linarith
      simp [hyx])
    (fun _ => zero_le_one) r21_unit_hasSum (fun _ => r14_psi_norm)
    (by simp [moWitnessGround])
    (fun s hs => by simp [moWitnessGround] at hs; simp [hs, moWitnessEps])
    (fun s hs => by simp [moWitnessGround] at hs; simp [hs, moWitnessEps]) hTop
    (by
      rw [hfun, r20_final_excited_identity 1 moWitnessLam _ moWitnessGround hSum, moGibbsExcited,
        Finset.sum_div]
      rfl)
    hℓ (by linarith) two_pos (by norm_num [moWitnessGround]) rfl
    (hB _ hE₀).1
    (hB _ (by linarith)).2
    (by linarith) one_pos one_pos (by rw [one_mul]) (by linarith) (by linarith) hc0
    hZ one_pos hV1 one_pos (by linarith) ((le_max_right _ _).trans ht)

end Coelestis.Thermodynamics
