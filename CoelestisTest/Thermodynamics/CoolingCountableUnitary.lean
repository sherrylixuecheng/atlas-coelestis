import Coelestis.Thermodynamics.CoolingCountableUnitary
import CoelestisTest.Thermodynamics.CoolingCountableWeight

set_option autoImplicit false
open Finset MeasureTheory

namespace Coelestis.Thermodynamics

/-! Round 22 tests: unitarity stated on `U` itself over `ℓ²(system × countable bath) ⊗ L²(ℝ)`. -/

/-- Known answer: the identity of `ℓ²(Y; L²(ℝ))` is the protocol `ν = δ_0`, `A ≡ 1`, on any
(possibly infinite) index set. -/
theorem r22_identity_protocol {Y : Type*} [DecidableEq Y] (x : Y) (ψ : MoWeightL2) (y : Y) :
    (LinearIsometryEquiv.refl ℂ (lp (fun _ : Y => MoWeightL2) 2)) (lp.single 2 x ψ) y =
      moMeasApply (Measure.dirac 0) (fun t => (fun _ => (1 : Matrix Y Y ℂ)) t y x) ψ := by
  rw [r21_apply_dirac]
  show (lp.single 2 x ψ : lp (fun _ : Y => MoWeightL2) 2) y = _
  beta_reduce
  rw [lp.single_apply, Pi.single_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Known answer: the identity matrix on `ℕ` has orthonormal columns and rows, and the unitary that
`mo_lp_unitary_of_orthonormal` returns sends `e_x` to `e_x`. -/
theorem r22_identity_matrix_unitary :
    ∃ v : lp (fun _ : ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2,
      ∀ y x, v (lp.single 2 x 1) y = if y = x then 1 else 0 :=
  mo_lp_unitary_of_orthonormal (fun y x => if y = x then (1 : ℂ) else 0)
    (fun x x' => by
      by_cases h : x = x'
      · subst h
        have : (fun y => star (if y = x then (1 : ℂ) else 0) * if y = x then 1 else 0) =
            fun y => if y = x then (1 : ℂ) else 0 := by
          funext y
          split_ifs <;> simp
        rw [this, mo_ite_self]
        exact hasSum_ite_eq x (1 : ℂ)
      · have : (fun y => star (if y = x then (1 : ℂ) else 0) * if y = x' then 1 else 0) =
            fun _ => 0 := by
          funext y
          split_ifs with h1 h2 <;> simp_all
        rw [this]
        simp [h])
    (fun y y' => by
      by_cases h : y = y'
      · subst h
        have : (fun x => (if y = x then (1 : ℂ) else 0) * star (if y = x then (1 : ℂ) else 0)) =
            fun x => if x = y then (1 : ℂ) else 0 := by
          funext x
          by_cases hyx : y = x
          · simp [hyx]
          · simp [hyx, Ne.symm hyx]
        rw [this, mo_ite_self]
        exact hasSum_ite_eq y (1 : ℂ)
      · have : (fun x => (if y = x then (1 : ℂ) else 0) * star (if y' = x then (1 : ℂ) else 0)) =
            fun _ => 0 := by
          funext x
          split_ifs with h1 h2 <;> simp_all
        rw [this]
        simp [h])

/-- The hypothesis of the converse `mo_meas_lp_unitary_of_symbol_ae` holds for `ν = δ_0`, `A ≡ 1`
on `Fin 2 × ℕ` (two-level system, harmonic-oscillator bath levels). -/
theorem r22_identity_symbol_ae :
    ∀ᵐ ξ : ℝ, ∃ v : lp (fun _ : Fin 2 × ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Fin 2 × ℕ => ℂ) 2,
      ∀ y x, v (lp.single 2 x 1) y = moMeasSymbol (Measure.dirac 0)
        (fun t => (fun _ => (1 : Matrix (Fin 2 × ℕ) (Fin 2 × ℕ) ℂ)) t y x) ξ :=
  Filter.Eventually.of_forall fun ξ => ⟨LinearIsometryEquiv.refl ℂ _, r21_symbol_identity ξ⟩

/-- **Non-vacuity of the floor `mo_meas_lp_unitary_of_symbol_ae` (unitarity on `U`)**: harmonic-oscillator bath `E_k = k`
at `β = 1`, two-level system, uniform populations `1/2`, real-line weight in the indicator state,
`ν = δ_0`, `A ≡ 1`, `U` the identity of `ℓ²(Fin 2 × ℕ; L²(ℝ))`, work cap `w = 0`. -/
theorem r22_harmonic_lp_floor_witness (X : ℝ) :
    moExcitedFloorI 1 (fun k : ℕ => (k : ℝ)) ({0} : Finset (Fin 2)) (1 / 2) 1 0 X ≤
      moFinalExcitedI 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun k : ℕ => (k : ℝ)) {0}
        (moMeasTransitionI (Measure.dirac 0) (fun _ => (1 : Matrix (Fin 2 × ℕ) (Fin 2 × ℕ) ℂ))
          (fun _ : Unit => (1 : ℝ)) (fun _ => r14Psi)) :=
  mo_meas_lp_countable_excited_population_floor (Measure.dirac 0) r20Eps _ _ _ _
    (LinearIsometryEquiv.refl ℂ _) _ _ (r20_harmonic_summable one_pos) zero_le_one
    (by norm_num) (fun _ => le_rfl) (fun _ _ => integrable_const _) r22_identity_protocol
    (fun y x hlt => Filter.Eventually.of_forall fun t => by
      have hyx : y ≠ x := by
        rintro rfl
        simp at hlt
      simp [hyx])
    (fun _ => zero_le_one) r21_unit_hasSum (fun _ => r14_psi_norm)
    (fun s hs => by simp [r20Eps, Finset.mem_singleton.1 hs])
    (fun s => by unfold r20Eps; split_ifs <;> norm_num)

/-- **Joint witness for the time law TH-35.51** (unitarity on `U`): for every `D ≥ 1` there is
`t₁ ≥ 1` such that for every `t ≥ t₁` round 21's data (six-level system Gibbs at `T' = 1`, the
countable power-law bath of `mo_countable_power_bath_family` with `V = t^D`, real-line weight in the indicator state,
`ν' = δ_0`, `A ≡ 1`, `w = t - 1`) with `U` the identity of `ℓ²(Fin 6 × ℕ; L²(ℝ))` satisfy every
hypothesis of `mo_meas_lp_countable_radiation_eventual_time_bound`. The protocol does not cool, so
this shows joint satisfiability only. -/
theorem r22_lp_time_law_witness (D : ℕ) (hD : 1 ≤ D) :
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
  exact mo_meas_lp_countable_radiation_eventual_time_bound (σ := Fin 6) (ι := ℕ) (Measure.dirac 0)
    moWitnessEps (moPowerBathEnergyN ℓ (t ^ D) ν) moWitnessLam moWitnessGround
    (fun _ => (1 : Matrix (Fin 6 × ℕ) (Fin 6 × ℕ) ℂ))
    (LinearIsometryEquiv.refl ℂ _) (fun _ : Unit => (1 : ℝ)) (fun _ => r14Psi)
    (β := 1) (Δ := 1) (J := 1) (w := t - 1) (lamMin := moWitnessLamMin) (T' := 1) (α := ℓ)
    (V := t ^ D) (ν := ν) (κ := 2) (E₀ := moPowerThreshold ℓ (t ^ D) ν (1 + (t - 1)) ℓ)
    (t := t) (v := 1) (u' := 1) (c := c) (V₀ := 1) (u₀ := 1) D hD rfl hSum one_pos one_pos
    one_pos (div_pos (Real.exp_pos _) hZS)
    (fun s => div_le_div_of_nonneg_right (Real.exp_le_exp.2
      (by have := hTop s; rw [div_one]; linarith)) hZS.le)
    (fun _ _ => integrable_const _) r22_identity_protocol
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


/-- A genuinely coherent two-level state `ρ_S = [[1/2, 1/4], [1/4, 1/2]]`. -/
noncomputable def r22RhoS : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 1 / 4; 1 / 4, 1 / 2]

open scoped MatrixOrder ComplexOrder in
/-- Known answer: `ρ_S - (1/4)·1 = v v†` with `v = (1/2, 1/2)`, so `(1/4)·1 ≤ ρ_S` (Loewner). -/
theorem r22_rho_loewner :
    ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ r22RhoS := by
  rw [Matrix.le_iff]
  have h : r22RhoS - ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.vecMulVec (fun _ => (1 / 2 : ℂ)) (star fun _ => (1 / 2 : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [r22RhoS, Matrix.vecMulVec_apply] <;> norm_num
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- **Non-vacuity of the coherent floor**: the coherent state `r22RhoS` (`λ_min = 1/4`), the
harmonic-oscillator bath `E_k = k` at `β = 1`, the real-line weight in the indicator state,
`ν = δ_0`, `A ≡ 1`, `U = 1` on `ℓ²(Fin 2 × ℕ; L²(ℝ))`, work cap `w = 0`: every hypothesis of
`mo_meas_lp_coherent_excited_population_floor` holds. -/
theorem r22_coherent_floor_witness (X : ℝ) :
    moExcitedFloorI 1 (fun k : ℕ => (k : ℝ)) ({0} : Finset (Fin 2)) (1 / 4) 1 0 X ≤
      moMeasFinalExcitedCohI 1 (fun k : ℕ => (k : ℝ)) ({0} : Finset (Fin 2)) (Measure.dirac 0)
        (fun _ => (1 : Matrix (Fin 2 × ℕ) (Fin 2 × ℕ) ℂ)) (fun _ : Unit => (1 : ℝ))
        (fun _ => r14Psi) r22RhoS :=
  mo_meas_lp_coherent_excited_population_floor (Measure.dirac 0) r20Eps _ _ _
    (LinearIsometryEquiv.refl ℂ _) _ _ _ (r20_harmonic_summable one_pos) zero_le_one
    (by norm_num) r22_rho_loewner (fun _ _ => integrable_const _) r22_identity_protocol
    (fun y x hlt => Filter.Eventually.of_forall fun t => by
      have hyx : y ≠ x := by
        rintro rfl
        simp at hlt
      simp [hyx])
    (fun _ => zero_le_one) r21_unit_hasSum (fun _ => r14_psi_norm)
    (fun s hs => by simp [r20Eps, Finset.mem_singleton.1 hs])
    (fun s => by unfold r20Eps; split_ifs <;> norm_num)

/-- Known answer (consistency `mo_meas_transition_diag_output` style): for the diagonal state `diag(1/2, 1/2)` the coherent
final population equals round 21's incoherent value `1/2` in the identity witness. -/
theorem r22_coherent_diagonal_final :
    moMeasFinalExcitedCohI 1 (fun k : ℕ => (k : ℝ)) ({0} : Finset (Fin 2)) (Measure.dirac 0)
        (fun _ => (1 : Matrix (Fin 2 × ℕ) (Fin 2 × ℕ) ℂ)) (fun _ : Unit => (1 : ℝ))
        (fun _ => r14Psi) (Matrix.diagonal fun _ => ((1 / 2 : ℝ) : ℂ)) = 1 / 2 :=
  (mo_meas_coh_final_diagonal (σ := Fin 2) 1 (fun k : ℕ => (k : ℝ)) {0} (Measure.dirac 0)
    (fun _ => (1 : Matrix (Fin 2 × ℕ) (Fin 2 × ℕ) ℂ)) (fun _ : Unit => (1 : ℝ))
    (fun _ => r14Psi) (moMeasTransitionI (Measure.dirac 0)
      (fun _ => (1 : Matrix (Fin 2 × ℕ) (Fin 2 × ℕ) ℂ)) (fun _ : Unit => (1 : ℝ))
      (fun _ => r14Psi)) (fun _ => (1 / 2 : ℝ)) (r20_harmonic_summable one_pos)
    (fun y x => (mo_meas_transition_hasSum (Measure.dirac 0) _ (fun _ _ => integrable_const _)
      _ _ (fun _ => zero_le_one) r21_unit_hasSum.summable (fun _ => r14_psi_norm.le)
      y x).summable.hasSum)
    (fun y x => by rw [r21_identity_transition]; split_ifs <;> norm_num)
    (fun y x => by rw [r21_identity_transition]; split_ifs <;> norm_num)).trans
    r21_harmonic_weight_final

end Coelestis.Thermodynamics
