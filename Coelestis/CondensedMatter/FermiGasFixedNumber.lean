import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Stoodfast.Materials.FreeElectronHeatCapacity
import Stoodfast.Physics.StatMech.FermiDiracLimits

/-!
# CD-43 · Fixed-mean-number heat capacity from finite grand-canonical occupations

For finitely many one-particle levels εᵢ let pᵢ(T)=1/(1+exp((εᵢ−μ(T))/T))
in units k_B=1. If the mean particle number is stationary at positive T,
differentiation and elimination of μ′ give the weighted-variance form
C=(M₂−M₁²/M₀)/T² with Mₖ=Σ pᵢ(1−pᵢ)(εᵢ−μ)^k. This verifies the
derivative at a point before a density-of-states or Sommerfeld limit.
An exactly fixed particle number in the canonical ensemble is not assumed.
-/

namespace Coelestis.CondensedMatter

/-- Grand-canonical occupation of a one-particle level. -/
noncomputable def fermiOccupation (ε μ T : ℝ) : ℝ :=
  (1 + Real.exp ((ε - μ) / T))⁻¹

/-- Weight p(1-p), expressed in exponential form. -/
noncomputable def fermiThermalWeight (ε μ T : ℝ) : ℝ :=
  Real.exp ((ε - μ) / T) / (1 + Real.exp ((ε - μ) / T)) ^ 2

/-- Thermal moments of the finite set of levels about the chemical potential. -/
noncomputable def fermiThermalMoment {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ T : ℝ) (k : ℕ) : ℝ :=
  ∑ i, fermiThermalWeight (ε i) μ T * (ε i - μ) ^ k

/-- Eliminating the derivative of the chemical potential at fixed mean particle number. -/
theorem fermi_fixed_number_heat_capacity {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) {μ : ℝ → ℝ} {T μdot : ℝ} (hT : 0 < T)
    (hμ : HasDerivAt μ μdot T) (hM : fermiThermalMoment ε (μ T) T 0 ≠ 0)
    (hN : HasDerivAt (fun t => ∑ i, fermiOccupation (ε i) (μ t) t) 0 T) :
    HasDerivAt (fun t => ∑ i, ε i * fermiOccupation (ε i) (μ t) t)
      ((fermiThermalMoment ε (μ T) T 2 -
        fermiThermalMoment ε (μ T) T 1 ^ 2 / fermiThermalMoment ε (μ T) T 0) / T ^ 2) T := by
  let z := fun i => ε i - μ T
  let w := fun i => fermiThermalWeight (ε i) (μ T) T
  have hOcc (i : ι) : HasDerivAt (fun t => fermiOccupation (ε i) (μ t) t)
      (w i * (μdot / T + z i / T ^ 2)) T := by
    have hh := (hμ.const_sub (ε i)).div (hasDerivAt_id T) hT.ne'
    have he := hh.exp.const_add 1
    have hpos : 0 < 1 + Real.exp ((ε i - μ T) / T) :=
      add_pos zero_lt_one (Real.exp_pos _)
    convert he.inv hpos.ne' using 1
    · rfl
    · dsimp [w, z, fermiThermalWeight]
      field_simp [hT.ne', hpos.ne']
      ring
  have hWeighted (a : ι → ℝ) :
      HasDerivAt (fun t => ∑ i, a i * fermiOccupation (ε i) (μ t) t)
        (μdot / T * (∑ i, a i * w i) + (1 / T ^ 2) * (∑ i, a i * w i * z i)) T := by
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hOcc i).const_mul (a i)) using 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hNum : μdot / T * fermiThermalMoment ε (μ T) T 0 +
      (1 / T ^ 2) * fermiThermalMoment ε (μ T) T 1 = 0 := by
    have hNumDeriv := hWeighted (fun _ => 1)
    simp only [one_mul] at hNumDeriv
    simpa [fermiThermalMoment, w, z, mul_comm] using hNumDeriv.unique hN
  have hChoice : μdot / T = -(fermiThermalMoment ε (μ T) T 1 /
      (T ^ 2 * fermiThermalMoment ε (μ T) T 0)) := by
    rw [← neg_div]
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hT.ne') hM)).2
    field_simp [hT.ne'] at hNum ⊢
    linear_combination hNum
  have hRel : HasDerivAt (fun t => ∑ i, z i * fermiOccupation (ε i) (μ t) t)
      (μdot / T * fermiThermalMoment ε (μ T) T 1 +
        (1 / T ^ 2) * fermiThermalMoment ε (μ T) T 2) T := by
    convert hWeighted z using 1
    unfold fermiThermalMoment
    dsimp [z, w]
    simp only [pow_one, pow_two]
    congr 1 <;> congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  rw [hChoice] at hRel
  convert hRel.fun_add (hN.const_mul (μ T)) using 1
  · funext t
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [z]
    ring
  · field_simp [hT.ne', hM]
    ring

-- ==== appended: R-AM01-CD02-CD03 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ### CD-02: Sommerfeld heat capacity of the three-dimensional free electron gas

The free electron gas in three dimensions has the density of states `g(ε) = A √ε` (`A > 0`
collects volume, mass and spin). In the grand-canonical ensemble at temperature `T` and chemical
potential `μ` the mean number and energy are
`N(T, μ) = ∫₀^∞ A ε^{1/2} f(ε) dε` and `E(T, μ) = ∫₀^∞ A ε^{3/2} f(ε) dε`,
with the Fermi–Dirac occupation `f(ε) = 1/(1 + exp((ε − μ)/(k_B T)))` (`fermiOccupation`).
The particle number is fixed at the value `N = (2/3) A E_F^{3/2}` of the filled Fermi sphere,
`E_F = k_B T_F`. Results:
* `freeGasNumber_eq_fermi`, `freeGasEnergy_eq_fermi`: `N = A (k_B T)^{3/2} F_{1/2}(η)`,
  `E = A (k_B T)^{5/2} F_{3/2}(η)` with `η = μ/(k_B T)` and Stoodfast's unnormalised
  Fermi–Dirac integrals `F_j`.
* `freeGas_fixedNumber_exists`: for every `T > 0` some `μ` gives the fixed number `N`.
* `sommerfeld_heat_capacity`: for any `μ(T)` that keeps `N` fixed, the energy `E(T, μ(T))` is
  differentiable at every `T > 0` (no differentiability of `μ` is assumed) with
  `C = dE/dT = N k_B (5/2 F_{3/2}/F_{1/2} − 9/2 F_{1/2}/F_{−1/2})`, and
  `C / (N (π²/2) k_B T/T_F) → 1` as `T → 0⁺`: the linear Sommerfeld heat capacity.
The limit uses Stoodfast's second-order Sommerfeld terms through
`spec_free_electron_heat_capacity_degenerate`; the fixed-number curve is `T = T_F (2/(3F_{1/2}(η)))^{2/3}`,
inverted with `HasDerivAt.of_local_left_inverse`. -/

open Filter Topology
open Stoodfast.Physics.FermiDirac (fermi occ fermi_pos fermi_hasDerivAt fermi_le_gamma_mul_exp
  fermi_div_rpow_tendsto_atTop)
open Stoodfast.Materials.FreeElectron (temperature heatCapacity
  spec_free_electron_heat_capacity_degenerate)

/-- Grand-canonical mean particle number of the 3D free electron gas with density of states
`A √ε`: `N(T, μ) = ∫₀^∞ A ε^{1/2} / (1 + exp((ε − μ)/(k_B T))) dε`. -/
noncomputable def freeGasNumber (A kB T μ : ℝ) : ℝ :=
  ∫ ε in Set.Ioi (0 : ℝ), A * ε ^ (1 / 2 : ℝ) * fermiOccupation ε μ (kB * T)

/-- Grand-canonical mean energy of the 3D free electron gas with density of states `A √ε`:
`E(T, μ) = ∫₀^∞ A ε^{3/2} / (1 + exp((ε − μ)/(k_B T))) dε`. -/
noncomputable def freeGasEnergy (A kB T μ : ℝ) : ℝ :=
  ∫ ε in Set.Ioi (0 : ℝ), A * ε ^ (3 / 2 : ℝ) * fermiOccupation ε μ (kB * T)

private lemma freeGas_integral (A τ μ j e : ℝ) (hτ : 0 < τ) (he : e = j + 1) :
    ∫ ε in Set.Ioi (0 : ℝ), A * ε ^ j * fermiOccupation ε μ τ =
      A * τ ^ e * fermi j (μ / τ) := by
  have key := MeasureTheory.integral_comp_mul_left_Ioi
    (fun ε => A * ε ^ j * fermiOccupation ε μ τ) 0 hτ
  rw [mul_zero] at key
  have hsub : ∫ x in Set.Ioi (0 : ℝ), A * (τ * x) ^ j * fermiOccupation (τ * x) μ τ =
      ∫ x in Set.Ioi (0 : ℝ), (A * τ ^ j) * (x ^ j * occ (μ / τ) x) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    simp only [fermiOccupation, occ]
    rw [Real.mul_rpow hτ.le hx0, show (τ * x - μ) / τ = x - μ / τ by field_simp, one_div]
    ring
  rw [hsub, MeasureTheory.integral_const_mul] at key
  have hfe : fermi j (μ / τ) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ j * occ (μ / τ) x := rfl
  rw [hfe, he, Real.rpow_add_one hτ.ne']
  rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hτ.ne'] at key
  rw [← key]
  ring

/-- **Reduction to Fermi–Dirac integrals (number).** For `k_B T > 0`,
`N(T, μ) = A (k_B T)^{3/2} F_{1/2}(μ/(k_B T))`. -/
theorem freeGasNumber_eq_fermi (A kB T μ : ℝ) (hτ : 0 < kB * T) :
    freeGasNumber A kB T μ =
      A * (kB * T) ^ (3 / 2 : ℝ) * fermi (1 / 2) (μ / (kB * T)) :=
  freeGas_integral A (kB * T) μ (1 / 2) (3 / 2) hτ (by norm_num)

/-- **Reduction to Fermi–Dirac integrals (energy).** For `k_B T > 0`,
`E(T, μ) = A (k_B T)^{5/2} F_{3/2}(μ/(k_B T))`. -/
theorem freeGasEnergy_eq_fermi (A kB T μ : ℝ) (hτ : 0 < kB * T) :
    freeGasEnergy A kB T μ =
      A * (kB * T) ^ (5 / 2 : ℝ) * fermi (3 / 2) (μ / (kB * T)) :=
  freeGas_integral A (kB * T) μ (3 / 2) (5 / 2) hτ (by norm_num)

private lemma fermi_half_pos (η : ℝ) : 0 < fermi (1 / 2) η :=
  fermi_pos _ _ (by norm_num)

private lemma rpow_three_halves_two_thirds {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = x := by
  rw [← Real.rpow_mul hx]; norm_num

/-- On the fixed-number curve the temperature is `T_F (2/(3 F_{1/2}(η)))^{2/3}`. -/
private lemma fixedNumber_temperature (A kB TF T η : ℝ) (hA : 0 < A) (hkB : 0 < kB)
    (hTF : 0 < TF) (hT : 0 < T)
    (hN : A * (kB * T) ^ (3 / 2 : ℝ) * fermi (1 / 2) η =
      A * (2 / 3) * (kB * TF) ^ (3 / 2 : ℝ)) :
    T = temperature TF η := by
  have hF := fermi_half_pos η
  have hx : (kB * T) ^ (3 / 2 : ℝ) =
      2 / (3 * fermi (1 / 2) η) * (kB * TF) ^ (3 / 2 : ℝ) := by
    field_simp
    nlinarith [hN]
  have hb : (0 : ℝ) ≤ 2 / (3 * fermi (1 / 2) η) := by positivity
  have h := congrArg (fun z => z ^ (2 / 3 : ℝ)) hx
  rw [rpow_three_halves_two_thirds (by positivity), Real.mul_rpow hb (by positivity),
    rpow_three_halves_two_thirds (by positivity)] at h
  unfold temperature
  have hkB' : kB ≠ 0 := hkB.ne'
  field_simp at h ⊢
  linarith [h]

private lemma temperature_pos (TF η : ℝ) (hTF : 0 < TF) :
    0 < temperature TF η := by
  unfold temperature
  have := fermi_half_pos η
  positivity

private lemma hasDerivAt_temperature (TF η : ℝ) :
    HasDerivAt (temperature TF)
      (-(1 / 3) * temperature TF η *
        fermi (-1 / 2) η /
          fermi (1 / 2) η) η := by
  have hF := fermi_hasDerivAt (1 / 2) η (by norm_num)
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num] at hF
  have hF0 := fermi_half_pos η
  have h3 : 3 * fermi (1 / 2) η ≠ 0 := by positivity
  have hB := ((hF.const_mul 3).inv h3).const_mul 2
  have hBpos : 0 < 2 * (3 * fermi (1 / 2) η)⁻¹ := by positivity
  have hP := (hB.rpow_const (p := (2 / 3 : ℝ)) (Or.inl hBpos.ne')).const_mul TF
  have hfun : temperature TF = fun y =>
      TF * (2 * (3 * fermi (1 / 2) y)⁻¹) ^ (2 / 3 : ℝ) := by
    funext y
    simp [temperature, div_eq_mul_inv]
  rw [hfun]
  convert hP using 1
  beta_reduce
  simp only [Pi.inv_apply]
  set F := fermi (1 / 2) η with hFdef
  set Fm := fermi (-1 / 2) η
  set B := 2 * (3 * F)⁻¹ with hBdef
  rw [Real.rpow_sub_one hBpos.ne']
  set P := B ^ (2 / 3 : ℝ)
  rw [hBdef]
  field_simp

private lemma temperature_strictAnti (TF : ℝ) (hTF : 0 < TF) :
    StrictAnti (temperature TF) := by
  refine strictAnti_of_hasDerivAt_neg (hasDerivAt_temperature TF) fun η => ?_
  have h1 := temperature_pos TF η hTF
  have h2 := fermi_half_pos η
  have h3 : 0 < fermi (-1 / 2) η :=
    fermi_pos _ _ (by norm_num)
  have : 0 < 1 / 3 * temperature TF η *
      fermi (-1 / 2) η /
        fermi (1 / 2) η := by positivity
  linarith [show -(1 / 3) * temperature TF η *
      fermi (-1 / 2) η /
        fermi (1 / 2) η =
      -(1 / 3 * temperature TF η *
        fermi (-1 / 2) η /
          fermi (1 / 2) η) by ring]

/-- **Fixed particle number is attainable.** For every `T > 0` there is a chemical potential at
which the grand-canonical number equals `N = (2/3) A (k_B T_F)^{3/2}`. -/
theorem freeGas_fixedNumber_exists (A kB TF : ℝ) (hA : 0 < A) (hkB : 0 < kB) (hTF : 0 < TF) :
    ∀ T > 0, ∃ μ, freeGasNumber A kB T μ = A * (2 / 3) * (kB * TF) ^ (3 / 2 : ℝ) := by
  intro T hT
  have hτ : 0 < kB * T := mul_pos hkB hT
  set c : ℝ := (2 / 3) * (kB * TF) ^ (3 / 2 : ℝ) / (kB * T) ^ (3 / 2 : ℝ) with hc
  have hc0 : 0 < c := by positivity
  set F := fermi (1 / 2)
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun η =>
    (fermi_hasDerivAt (1 / 2) η (by norm_num)).continuousAt
  -- small values at `η → −∞`
  have hbot : Tendsto F atBot (𝓝 0) := by
    have hg : Tendsto (fun η => Real.Gamma (1 / 2 + 1) * Real.exp η) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.const_mul (Real.Gamma (1 / 2 + 1)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun η => (fermi_half_pos η).le) fun η => ?_
    exact fermi_le_gamma_mul_exp (1 / 2) η (by norm_num)
  -- large values at `η → +∞`
  have htop : Tendsto F atTop atTop := by
    have hr := fermi_div_rpow_tendsto_atTop (1 / 2) (by norm_num)
    have hp : Tendsto (fun η : ℝ => η ^ ((1 / 2 : ℝ) + 1)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have hprod := hr.pos_mul_atTop (by norm_num) hp
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    have : η ^ ((1 / 2 : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
    simp only [F]
    field_simp
  obtain ⟨a, ha⟩ := (hbot.eventually (gt_mem_nhds hc0)).exists
  obtain ⟨b, hb⟩ := (htop.eventually_gt_atTop c).exists
  obtain ⟨η, hη⟩ := intermediate_value_univ a b hcont ⟨ha.le, hb.le⟩
  refine ⟨η * (kB * T), ?_⟩
  rw [freeGasNumber_eq_fermi A kB T _ hτ, mul_div_cancel_right₀ _ hτ.ne']
  change A * (kB * T) ^ (3 / 2 : ℝ) * F η = _
  rw [hη, hc]
  have : (kB * T) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
  field_simp

/-- **Sommerfeld heat capacity of the free electron gas.** Let the 3D free electron gas with
density of states `A √ε` be held at the fixed particle number `N = (2/3) A (k_B T_F)^{3/2}` by a
chemical potential `μ(T)` (any choice with `N(T, μ(T)) = N` for `T > 0`). Then the energy
`E(T) = E(T, μ(T))` is differentiable at every `T > 0`, with
`dE/dT = N k_B (5/2 F_{3/2}(η)/F_{1/2}(η) − 9/2 F_{1/2}(η)/F_{−1/2}(η))`, `η = μ(T)/(k_B T)`, and
the heat capacity is linear at low temperature: `(dE/dT) / (N (π²/2) k_B T/T_F) → 1` as
`T → 0⁺`. -/
theorem sommerfeld_heat_capacity (A kB TF : ℝ) (hA : 0 < A) (hkB : 0 < kB) (hTF : 0 < TF)
    (μ : ℝ → ℝ)
    (hN : ∀ T > 0, freeGasNumber A kB T (μ T) = A * (2 / 3) * (kB * TF) ^ (3 / 2 : ℝ)) :
    (∀ T > 0, HasDerivAt (fun t => freeGasEnergy A kB t (μ t))
      (A * (2 / 3) * (kB * TF) ^ (3 / 2 : ℝ) * kB *
        (5 / 2 * fermi (3 / 2) (μ T / (kB * T)) /
            fermi (1 / 2) (μ T / (kB * T)) -
          9 / 2 * fermi (1 / 2) (μ T / (kB * T)) /
            fermi (-1 / 2) (μ T / (kB * T)))) T) ∧
    Tendsto (fun T => deriv (fun t => freeGasEnergy A kB t (μ t)) T /
        (A * (2 / 3) * (kB * TF) ^ (3 / 2 : ℝ) * (Real.pi ^ 2 / 2 * kB * T / TF)))
      (𝓝[>] 0) (𝓝 1) := by
  set N : ℝ := A * (2 / 3) * (kB * TF) ^ (3 / 2 : ℝ) with hNdef
  have hN0 : 0 < N := by positivity
  set η : ℝ → ℝ := fun T => μ T / (kB * T) with hηdef
  have hF12 : ∀ e, 0 < fermi (1 / 2) e := fermi_half_pos
  have hFm12 : ∀ e, 0 < fermi (-1 / 2) e := fun e => fermi_pos _ _ (by norm_num)
  have hnum : ∀ T > 0, A * (kB * T) ^ (3 / 2 : ℝ) * fermi (1 / 2) (η T) = N := fun T hT => by
    rw [← freeGasNumber_eq_fermi A kB T (μ T) (mul_pos hkB hT)]; exact hN T hT
  have hcurve : ∀ T > 0, temperature TF (η T) = T := fun T hT =>
    (fixedNumber_temperature A kB TF T (η T) hA hkB hTF hT (hnum T hT)).symm
  have hanti := temperature_strictAnti TF hTF
  have hTc0 : ∀ e, 0 < temperature TF e := fun e => temperature_pos TF e hTF
  -- energy along the fixed-number curve, as a function of `η`
  set Uc : ℝ → ℝ := fun e => N * kB * temperature TF e * (fermi (3 / 2) e / fermi (1 / 2) e)
    with hUc
  have henergy : ∀ T > 0, freeGasEnergy A kB T (μ T) = Uc (η T) := by
    intro T hT
    have hτ : 0 < kB * T := mul_pos hkB hT
    rw [freeGasEnergy_eq_fermi A kB T (μ T) hτ, show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num,
      Real.rpow_add hτ, Real.rpow_one]
    change _ = N * kB * temperature TF (η T) * (fermi (3 / 2) (η T) / fermi (1 / 2) (η T))
    rw [hcurve T hT, ← hnum T hT]
    have := hF12 (η T)
    change A * ((kB * T) * (kB * T) ^ (3 / 2 : ℝ)) * fermi (3 / 2) (η T) = _
    field_simp
  -- `η` inverts the curve: continuity and the inverse derivative
  have hηanti : StrictMonoOn (fun T => -η T) (Set.Ioi 0) := by
    intro T1 hT1 T2 hT2 hlt
    have h1 := hcurve T1 hT1
    have h2 := hcurve T2 hT2
    have : temperature TF (η T1) < temperature TF (η T2) := by rw [h1, h2]; exact hlt
    simpa using (StrictAnti.lt_iff_gt hanti).1 this
  have hηsurj : ∀ e, η (temperature TF e) = e := fun e =>
    hanti.injective (hcurve (temperature TF e) (hTc0 e))
  have hηcont : ∀ T > 0, ContinuousAt η T := by
    intro T hT
    have himg : (fun T => -η T) '' Set.Ioi 0 = Set.univ := by
      refine Set.eq_univ_of_forall fun y => ⟨temperature TF (-y), hTc0 (-y), ?_⟩
      simp only [hηsurj, neg_neg]
    have hc := hηanti.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hT)
      (by rw [himg]; exact Filter.univ_mem)
    simpa using hc.neg
  have hderivUc : ∀ e, HasDerivAt Uc
      (N * kB * ((-(1 / 3) * temperature TF e * fermi (-1 / 2) e / fermi (1 / 2) e) *
          (fermi (3 / 2) e / fermi (1 / 2) e) +
        temperature TF e * ((3 / 2 * fermi (1 / 2) e * fermi (1 / 2) e -
          fermi (3 / 2) e * (1 / 2 * fermi (-1 / 2) e)) / fermi (1 / 2) e ^ 2))) e := by
    intro e
    have h32 := fermi_hasDerivAt (3 / 2) e (by norm_num)
    have h12 := fermi_hasDerivAt (1 / 2) e (by norm_num)
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h32
    rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num] at h12
    have hq := h32.div h12 (hF12 e).ne'
    have := ((hasDerivAt_temperature TF e).mul hq).const_mul (N * kB)
    convert this using 1
    funext x
    simp only [hUc, Pi.mul_apply, Pi.div_apply]
    ring
  have hderiv : ∀ T > 0, HasDerivAt (fun t => freeGasEnergy A kB t (μ t))
      (N * kB * (5 / 2 * fermi (3 / 2) (η T) / fermi (1 / 2) (η T) -
        9 / 2 * fermi (1 / 2) (η T) / fermi (-1 / 2) (η T))) T := by
    intro T hT
    have hpos : 0 < 1 / 3 * temperature TF (η T) * fermi (-1 / 2) (η T) / fermi (1 / 2) (η T) := by
      have := hTc0 (η T); have := hF12 (η T); have := hFm12 (η T)
      positivity
    have hTc' : -(1 / 3) * temperature TF (η T) * fermi (-1 / 2) (η T) / fermi (1 / 2) (η T)
        ≠ 0 := by
      intro h
      linarith [show -(1 / 3) * temperature TF (η T) * fermi (-1 / 2) (η T) /
          fermi (1 / 2) (η T) = -(1 / 3 * temperature TF (η T) * fermi (-1 / 2) (η T) /
            fermi (1 / 2) (η T)) by ring]
    have hinv := HasDerivAt.of_local_left_inverse (hηcont T hT)
      (hasDerivAt_temperature TF (η T)) hTc'
      (by filter_upwards [Ioi_mem_nhds hT] with t ht using hcurve t ht)
    have hcomp := (hderivUc (η T)).comp T hinv
    have heq : (fun t => freeGasEnergy A kB t (μ t)) =ᶠ[𝓝 T] Uc ∘ η := by
      filter_upwards [Ioi_mem_nhds hT] with t ht using henergy t ht
    refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
    have h1 := (hTc0 (η T)).ne'; have h2 := (hF12 (η T)).ne'; have h3 := (hFm12 (η T)).ne'
    generalize temperature TF (η T) = t at h1 ⊢
    generalize fermi (1 / 2) (η T) = a at h2 ⊢
    generalize fermi (-1 / 2) (η T) = b at h3 ⊢
    generalize fermi (3 / 2) (η T) = c
    field_simp
    ring
  refine ⟨fun T hT => hderiv T hT, ?_⟩
  -- the low-temperature limit through Stoodfast's degenerate limit
  have hlim := spec_free_electron_heat_capacity_degenerate kB TF hkB hTF
  have hηtop : Tendsto η (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [Ioo_mem_nhdsGT (hTc0 M)] with T hT
    have h := hcurve T hT.1
    have : temperature TF (η T) < temperature TF M := by rw [h]; exact hT.2
    exact ((StrictAnti.lt_iff_gt hanti).1 this).le
  refine (hlim.comp hηtop).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  simp only [Function.comp, heatCapacity]
  rw [(hderiv T hT).deriv, hcurve T hT]
  have := (hF12 (η T)).ne'; have := (hFm12 (η T)).ne'
  have hkB' := hkB.ne'; have hTF' := hTF.ne'; have hT' := hT.ne'; have hN' := hN0.ne'
  field_simp

end Coelestis.CondensedMatter
