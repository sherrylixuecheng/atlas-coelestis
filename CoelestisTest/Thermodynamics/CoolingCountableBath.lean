import Coelestis.Thermodynamics.CoolingCountableBath

set_option autoImplicit false
open Finset
namespace Coelestis.Thermodynamics

/-- Harmonic-oscillator bath `E_k = k` (`k ∈ ℕ`): finitely many levels below each energy. -/
theorem r20_harmonic_finite (X : ℝ) : {k : ℕ | (k : ℝ) ≤ X}.Finite :=
  (Finset.range (⌊X⌋₊ + 1)).finite_toSet.subset fun k hk => by
    simp only [Set.mem_ofPred_eq] at hk
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.le_floor hk)

/-- Harmonic-oscillator bath: the Gibbs weights `e^{-βk}` are summable for `β > 0`. -/
theorem r20_harmonic_summable {β : ℝ} (hβ : 0 < β) :
    Summable fun k : ℕ => Real.exp (-β * (k : ℝ)) := by
  have h : ∀ k : ℕ, Real.exp (-β * (k : ℝ)) = Real.exp (-β) ^ k := fun k => by
    rw [← Real.exp_natCast_mul]; ring_nf
  simp_rw [h]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))

/-- Known answer: `I(X) = ⌊X⌋₊ + 1` for the harmonic-oscillator bath, `X ≥ 0`. -/
theorem r20_harmonic_count {X : ℝ} (hX : 0 ≤ X) :
    moBathCountI (fun k : ℕ => (k : ℝ)) X = ⌊X⌋₊ + 1 := by
  unfold moBathCountI
  have : {k : ℕ | (k : ℝ) ≤ X} = ↑(range (⌊X⌋₊ + 1)) := by
    ext k
    simp [Nat.le_floor_iff hX]
  rw [this, Set.ncard_coe_finset, card_range]

/-- Known answer: `I(5/2) = 3` (levels `0, 1, 2`). -/
example : moBathCountI (fun k : ℕ => (k : ℝ)) (5 / 2) = 3 := by
  rw [r20_harmonic_count (by norm_num)]
  have : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [this]

/-- Known answer: `Z_B = 1/(1 - e^{-β})` for the harmonic-oscillator bath. -/
theorem r20_harmonic_partition {β : ℝ} (hβ : 0 < β) :
    moBathPartitionI β (fun k : ℕ => (k : ℝ)) = (1 - Real.exp (-β))⁻¹ := by
  unfold moBathPartitionI
  have h : ∀ k : ℕ, Real.exp (-β * (k : ℝ)) = Real.exp (-β) ^ k := fun k => by
    rw [← Real.exp_natCast_mul]; ring_nf
  simp_rw [h]
  exact tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))

/-- Witness system: two levels, ground `0` at energy `0`, excited level at energy `1`. -/
noncomputable def r20Eps : Fin 2 → ℝ := fun s => if s = 0 then 0 else 1

/-- Identity transition on system × bath. -/
noncomputable def r20Id : Fin 2 × ℕ → Fin 2 × ℕ → ℝ := fun y x => if y = x then 1 else 0

/-- **Non-vacuity of the countable floor (`mo_levels_finite_of_summable`) with an infinite spectrum**: every hypothesis
holds for the harmonic-oscillator bath `E_k = k` at `β = 1`, a two-level system, uniform
populations `1/2`, and the identity transition (work cap `w = 0`). -/
theorem r20_harmonic_floor_witness (X : ℝ) :
    moExcitedFloorI 1 (fun k : ℕ => (k : ℝ)) ({0} : Finset (Fin 2)) (1 / 2) 1 0 X ≤
      moFinalExcitedI 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun k : ℕ => (k : ℝ)) {0} r20Id :=
  mo_countable_excited_population_floor r20Eps _ _ _ _
    (r20_harmonic_summable one_pos) zero_le_one (by norm_num) (fun _ => le_rfl)
    (fun y x => by unfold r20Id; split_ifs <;> norm_num)
    (fun y => by
      have := hasSum_ite_eq' (α := ℝ) y 1
      simpa [r20Id] using this)
    (fun x => by
      have := hasSum_ite_eq (α := ℝ) x 1
      simpa [r20Id] using this)
    (fun s hs => by simp [r20Eps, Finset.mem_singleton.1 hs])
    (fun s => by unfold r20Eps; split_ifs <;> norm_num)
    (fun y x hne => by
      have hyx : y = x := by
        by_contra h
        exact hne (by simp [r20Id, h])
      subst hyx
      simp)

/-- Known answer: in this witness the floor at `X = 1` is `(1 - e^{-1})/(2e) > 0`
(`I(1) = 2`, `I(2) = 3`, `d = 2`, `g = 1`). -/
theorem r20_harmonic_floor_value :
    moExcitedFloorI 1 (fun k : ℕ => (k : ℝ)) ({0} : Finset (Fin 2)) (1 / 2) 1 0 1 =
      (1 - Real.exp (-1)) / (2 * Real.exp 1) ∧
      0 < moExcitedFloorI 1 (fun k : ℕ => (k : ℝ)) ({0} : Finset (Fin 2)) (1 / 2) 1 0 1 := by
  have h1 : moBathCountI (fun k : ℕ => (k : ℝ)) 1 = 2 := by
    rw [r20_harmonic_count zero_le_one]; simp
  have h2 : moBathCountI (fun k : ℕ => (k : ℝ)) (1 + 1 + 0) = 3 := by
    rw [r20_harmonic_count (by norm_num)]
    norm_num
  have hZ := r20_harmonic_partition (β := 1) one_pos
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hpos : 0 < (1 - Real.exp (-1)) / (2 * Real.exp 1) :=
    div_pos (by linarith) (by positivity)
  have hval : moExcitedFloorI 1 (fun k : ℕ => (k : ℝ)) ({0} : Finset (Fin 2)) (1 / 2) 1 0 1 =
      (1 - Real.exp (-1)) / (2 * Real.exp 1) := by
    unfold moExcitedFloorI
    rw [h1, h2, hZ, Fintype.card_fin, Finset.card_singleton, Real.exp_neg]
    have : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have : (1 : ℝ) - (Real.exp 1)⁻¹ ≠ 0 := by
      rw [← Real.exp_neg]; linarith
    have hee : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    field_simp
    linear_combination (Real.exp 1 - 1) * hee
  exact ⟨hval, hval ▸ hpos⟩

/-- **Non-vacuity of the bath bridges with an infinite spectrum**: for the countable radiation
bath `ν = 1/2` (`D = 1`), `α = β = V = 1`, at every threshold `X ≥ 0`: `I(X)` finite, Gibbs
weights summable, `e^{S(X)} ≤ I(X) ≤ 2 e^{S(X)}`, `log Z_B ≤ (c₀ + log 3)`. -/
theorem r20_power_bath_bridges (X : ℝ) (hX : 0 ≤ X) :
    {k | moPowerBathEnergyN 1 1 (1 / 2) k ≤ X}.Finite ∧
      Real.exp (moPowerEntropy 1 1 (1 / 2) X) ≤ moBathCountI (moPowerBathEnergyN 1 1 (1 / 2)) X ∧
      (moBathCountI (moPowerBathEnergyN 1 1 (1 / 2)) X : ℝ) ≤
        2 * Real.exp (moPowerEntropy 1 1 (1 / 2) X) ∧
      Real.log (moBathPartitionI 1 (moPowerBathEnergyN 1 1 (1 / 2))) ≤
        (moPowerBathRate 1 1 (1 / 2) + Real.log 3) * 1 := by
  obtain ⟨hF, -, hB, hZ⟩ := mo_countable_power_bath_family (α := 1) (β := 1) (ν := 1 / 2)
    (V := 1) one_pos one_pos (by norm_num) (by norm_num) le_rfl
  exact ⟨hF X, (hB X hX).1, (hB X hX).2, hZ⟩

/-- Known answer: the identity unitary on `ℓ²` gives the identity transition. -/
theorem r20_l2_identity_transition (y x : Fin 2 × ℕ) :
    moL2Transition (LinearIsometryEquiv.refl ℂ (lp (fun _ : Fin 2 × ℕ => ℂ) 2)) y x =
      if y = x then 1 else 0 := by
  unfold moL2Transition
  by_cases h : y = x
  · subst h; simp
  · simp [h]

end Coelestis.Thermodynamics

namespace Coelestis.Thermodynamics

/-- The identity transition leaves the system populations unchanged (countable bath). -/
theorem r20_final_excited_identity {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    [Nonempty ι]
    (β : ℝ) (lam : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    (hSum : Summable fun b => Real.exp (-β * E b)) :
    moFinalExcitedI β lam E G (fun y x => if y = x then 1 else 0) =
      ∑ s ∈ univ.filter (fun s => s ∉ G), lam s := by
  classical
  unfold moFinalExcitedI
  have hZ := moBathPartitionI_pos hSum
  have h1 : ∀ y : σ × ι, ∑' x, moInitialI β lam E x * (if y = x then 1 else 0) =
      moInitialI β lam E y := by
    intro y
    rw [tsum_eq_single y (fun x hx => by simp [Ne.symm hx])]
    simp
  simp_rw [h1]
  have hcomp : ∀ s : σ, HasSum (fun y : σ × ι => if y.1 = s then moInitialI β lam E y else 0)
      (lam s) := by
    intro s
    have hinj : Function.Injective (fun b : ι => (s, b)) := fun a b h => (Prod.mk.inj h).2
    rw [← hinj.hasSum_iff]
    · have h := (hSum.hasSum.div_const (moBathPartitionI β E)).mul_left (lam s)
      rw [show (∑' b, Real.exp (-β * E b)) = moBathPartitionI β E from rfl,
        div_self hZ.ne', mul_one] at h
      convert h using 1
      funext b
      simp [moInitialI]
    · intro y hy
      have : y.1 ≠ s := fun h => hy ⟨y.2, by rw [← h]⟩
      simp [this]
  have hall := hasSum_sum (s := univ.filter (fun s => s ∉ G)) fun s _ => hcomp s
  rw [← hall.tsum_eq]
  refine tsum_congr fun y => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- Identity transition on `Fin 6 × ℕ`. -/
noncomputable def r20Id6 : Fin 6 × ℕ → Fin 6 × ℕ → ℝ := fun y x => if y = x then 1 else 0

/-- **Joint witness for the countable-bath time law (TH-35.43)**: for every `D ≥ 1` there is
`t₁ ≥ 1` such that for every `t ≥ t₁` the six-level system Gibbs at `T' = 1`, the countable
power-law bath `E_k = V (ln k/(ℓV))^{1/ν}`, `k ∈ ℕ` (infinite spectrum, no cutoff), with
`V = t^D`, `ν = D/(D+1)`, `β = 1`, `κ = 2`, and the identity protocol with `w = t - 1` satisfy
every hypothesis of `mo_countable_radiation_eventual_time_bound`; its conclusion is returned.
The identity does not cool, so this shows joint satisfiability only. -/
theorem r20_countable_time_law_witness (D : ℕ) (hD : 1 ≤ D) :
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
  exact mo_countable_radiation_eventual_time_bound (σ := Fin 6) (ι := ℕ) moWitnessEps
    (moPowerBathEnergyN ℓ (t ^ D) ν) moWitnessLam moWitnessGround r20Id6
    (β := 1) (Δ := 1) (J := 1) (w := t - 1) (lamMin := moWitnessLamMin) (T' := 1) (α := ℓ)
    (V := t ^ D) (ν := ν) (κ := 2) (E₀ := moPowerThreshold ℓ (t ^ D) ν (1 + (t - 1)) ℓ)
    (t := t) (v := 1) (u := 1) (c := c) (V₀ := 1) (u₀ := 1) D hD rfl hSum one_pos one_pos
    one_pos (div_pos (Real.exp_pos _) hZS)
    (fun s => div_le_div_of_nonneg_right (Real.exp_le_exp.2
      (by have := hTop s; rw [div_one]; linarith)) hZS.le)
    (fun y x => by unfold r20Id6; split_ifs <;> norm_num)
    (fun y => by
      have := hasSum_ite_eq' (α := ℝ) y 1
      simpa [r20Id6] using this)
    (fun x => by
      have := hasSum_ite_eq (α := ℝ) x 1
      simpa [r20Id6] using this)
    (by simp [moWitnessGround])
    (fun s hs => by simp [moWitnessGround] at hs; simp [hs, moWitnessEps])
    (fun s hs => by simp [moWitnessGround] at hs; simp [hs, moWitnessEps]) hTop
    (fun y x hne => by
      have hyx : y = x := by
        by_contra h
        exact hne (by simp [r20Id6, h])
      subst hyx
      linarith)
    (by
      rw [show r20Id6 = fun y x => if y = x then 1 else 0 from rfl,
        r20_final_excited_identity 1 moWitnessLam _ moWitnessGround hSum, moGibbsExcited,
        Finset.sum_div]
      rfl)
    hℓ (by linarith) two_pos (by norm_num [moWitnessGround]) rfl
    (hB _ hE₀).1
    (hB _ (by linarith)).2
    (by linarith) one_pos one_pos (by rw [one_mul]) (by linarith) (by linarith) hc0
    hZ one_pos hV1 one_pos (by linarith) ((le_max_right _ _).trans ht)

end Coelestis.Thermodynamics
