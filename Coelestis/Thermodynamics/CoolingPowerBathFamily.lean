import Coelestis.Thermodynamics.CoolingRankedCountingFamily

/-!
# TH-35 · Power-law bath families for every `ν ∈ (0,1)` and a non-vacuous radiation instance

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4.
Locators use the continuous equation numbering of the arXiv v4 HTML: radiation-type bath
`S(E) = α V^{1-ν} E^ν` (Suppl. eqs. (58), (122)), threshold `E₀` (eqs. (125)–(127)), canonical
free energy of that bath (eqs. (129)–(130)), time law (main-text eq. (14), Suppl. eq. (60)).

**1. A bath family for every `ν ∈ (0,1)`.** For `α, V > 0` and `n : ℕ`, the bath
`moPowerBathEnergy α V ν n` has the `n + 1` levels `k = 0, …, n` at energies
`E_k = V (ln k/(α V))^{1/ν}`, so that `S(E_k) = ln k`. With the cutoff `n = ⌊e^{V²}⌋₊`
(`moBathCutoff`):
* `mo_power_bath_family`: for every `V ≥ 1` and every shift `δ > 0` with
  `α (α ν δ/ℓ)^{ν/(1-ν)} ≤ V` (equivalently `S(E₀) ≤ V²`), the bridge bounds of rounds 3–4 hold at
  the round-3 threshold `E₀ = V (α ν δ/ℓ)^{1/(1-ν)}`: `e^{S(E₀)} ≤ N(E₀)` and
  `N(E₀ + δ) ≤ 2 e^{S(E₀ + δ)}` (fixed `κ = 2`), and `log Z_B ≤ (c₀ + log 3) V` with
  `c₀ = 2α (2α/β)^{ν/(1-ν)}` (`moPowerBathRate`).
* `mo_radiation_bath_family`: the radiation case `ν = D/(D+1)`, where `ν/(1-ν) = D`, so the range
  is `α (α ν δ/ℓ)^D ≤ V` and `c₀ = 2α (2α/β)^D`.

**2. A fully non-vacuous instance.** `mo_radiation_witness_hypotheses`: for every `D ≥ 1` there is
`t₁` such that for every `t ≥ t₁` the following data satisfy every non-structural hypothesis of the
round-4 eventual radiation time law `mo_radiation_eventual_time_bound`: a six-level system with
ground `{0}` and excited energies `1` (`Δ = J = 1`), initially Gibbs at `T' = 1`; the bath
`moPowerBathEnergy ℓ V ν (moBathCutoff V)` with `V = t^D`, `ν = D/(D+1)`, `α = ℓ = log 2`
(`κ = 2`), at `β = 1`; the identity protocol with work cap `w = t - 1`; `v = u = u₀ = V₀ = 1`.
The identity protocol does not cool, so the final temperature is `1`: this shows that the
hypotheses can hold together for all large `t`, not that the bound is attained.

Proof sketch. `V (ln k/(αV))^{1/ν} ≤ E ⟺ ln k ≤ α V (E/V)^ν = S(E)`; the count of `k ≤ x` is
`⌊x⌋₊ + 1 ∈ [x, 2x]`. For the partition function, `2αy - β y^{1/ν} ≤ c₀` for `y ≥ 0` (either
`y ≤ (2α/β)^{ν/(1-ν)}`, or `β y^{(1-ν)/ν} ≥ 2α`), so `e^{-β E_k} ≤ e^{c₀ V}/k²` and `∑ 1/k² ≤ 2`.
Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset
namespace Coelestis.Thermodynamics

section PowerBath

/-- Power-law bath: levels `k = 0, …, n` at energies `V (ln k/(α V))^{1/ν}`. -/
noncomputable def moPowerBathEnergy (α V ν : ℝ) (n : ℕ) : Fin (n + 1) → ℝ :=
  fun k => V * (Real.log ((k : ℕ) : ℝ) / (α * V)) ^ (1 / ν)

/-- Level cutoff `n(V) = ⌊e^{V²}⌋₊`, i.e. the bath resolves entropies up to `V²`. -/
noncomputable def moBathCutoff (V : ℝ) : ℕ := ⌊Real.exp (V ^ 2)⌋₊

/-- Free-energy rate `c₀ = 2α (2α/β)^{ν/(1-ν)}`. -/
noncomputable def moPowerBathRate (α β ν : ℝ) : ℝ := 2 * α * (2 * α / β) ^ (ν / (1 - ν))

/-- `V (ln k/(α V))^{1/ν} ≤ E ⟺ k ≤ e^{S(E)}` for `E ≥ 0`. -/
theorem mo_power_level_le_iff {α V ν E : ℝ} (hα : 0 < α) (hV : 0 < V) (hν0 : 0 < ν)
    (hE : 0 ≤ E) (k : ℕ) :
    V * (Real.log (k : ℝ) / (α * V)) ^ (1 / ν) ≤ E ↔
      (k : ℝ) ≤ Real.exp (moPowerEntropy α V ν E) := by
  have hp : (1 / ν) ≠ 0 := (one_div_pos.2 hν0).ne'
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, Real.log_zero, zero_div, Real.zero_rpow hp, mul_zero]
    exact iff_of_true hE (Real.exp_pos _).le
  · have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hx : 0 ≤ Real.log (k : ℝ) / (α * V) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hk)) (by positivity)
    have hEV : 0 ≤ E / V := div_nonneg hE hV.le
    rw [← Real.log_le_iff_le_exp hkpos, ← le_div_iff₀' hV,
      ← Real.rpow_le_rpow_iff (Real.rpow_nonneg hx _) hEV hν0, ← Real.rpow_mul hx,
      one_div_mul_cancel hν0.ne', Real.rpow_one, div_le_iff₀ (by positivity)]
    have hVν : 0 < V ^ ν := Real.rpow_pos_of_pos hV ν
    have hS : (E / V) ^ ν * (α * V) = moPowerEntropy α V ν E := by
      unfold moPowerEntropy
      rw [Real.div_rpow hE hV.le, Real.rpow_sub hV, Real.rpow_one]
      field_simp
    rw [hS]

/-- Generic upper count: if `f k ≤ E ⟺ k ≤ x` and `x ≥ 1`, then `N(E) ≤ 2x`. -/
theorem mo_level_count_le {n : ℕ} (f : Fin (n + 1) → ℝ) {E x : ℝ} (hx : 1 ≤ x)
    (hiff : ∀ k : Fin (n + 1), f k ≤ E ↔ ((k : ℕ) : ℝ) ≤ x) :
    (moBathCount f E : ℝ) ≤ 2 * x := by
  have hcard : moBathCount f E ≤ ⌊x⌋₊ + 1 := by
    unfold moBathCount
    have := card_le_card_of_injOn (s := univ.filter fun k : Fin (n + 1) => f k ≤ E)
      (t := range (⌊x⌋₊ + 1)) (fun k => (k : ℕ))
      (by
        intro k hk
        have hk' := (hiff k).1 (mem_filter.1 hk).2
        simp only [coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Nat.le_floor hk'))
      (Fin.val_injective.injOn)
    simpa using this
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have : (moBathCount f E : ℝ) ≤ ⌊x⌋₊ + 1 := by exact_mod_cast hcard
  linarith

/-- Generic lower count: if `f k ≤ E ⟺ k ≤ x` and `0 ≤ x < n + 1`, then `x ≤ N(E)`. -/
theorem mo_level_count_ge {n : ℕ} (f : Fin (n + 1) → ℝ) {E x : ℝ} (hx0 : 0 ≤ x)
    (hn : x < n + 1) (hiff : ∀ k : Fin (n + 1), f k ≤ E ↔ ((k : ℕ) : ℝ) ≤ x) :
    x ≤ moBathCount f E := by
  have hfn : ⌊x⌋₊ ≤ n := Nat.lt_succ_iff.1 ((Nat.floor_lt hx0).2 (by exact_mod_cast hn))
  have hcard : ⌊x⌋₊ + 1 ≤ moBathCount f E := by
    unfold moBathCount
    have := card_le_card_of_injOn (s := range (⌊x⌋₊ + 1))
      (t := univ.filter fun k : Fin (n + 1) => f k ≤ E)
      (fun m => (⟨min m n, by omega⟩ : Fin (n + 1)))
      (by
        intro m hm
        have hm' : m ≤ ⌊x⌋₊ := Nat.lt_succ_iff.1 (by simpa using hm)
        refine mem_filter.2 ⟨mem_univ _, (hiff _).2 ?_⟩
        show ((min m n : ℕ) : ℝ) ≤ x
        rw [min_eq_left (hm'.trans hfn)]
        exact (Nat.cast_le.2 hm').trans (Nat.floor_le hx0))
      (by
        intro a ha b hb hab
        have ha' : a ≤ n := (Nat.lt_succ_iff.1 (by simpa using ha)).trans hfn
        have hb' : b ≤ n := (Nat.lt_succ_iff.1 (by simpa using hb)).trans hfn
        have := congrArg Fin.val hab
        simp only [min_eq_left ha', min_eq_left hb'] at this
        exact this)
    simpa using this
  have : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ moBathCount f E := by exact_mod_cast hcard
  push_cast at this
  linarith [Nat.lt_floor_add_one x]

/-- `2αy - β y^{1/ν} ≤ 2α (2α/β)^{ν/(1-ν)}` for `y ≥ 0`. -/
theorem mo_power_gain_le {α β ν y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hy : 0 ≤ y) : 2 * α * y - β * y ^ (1 / ν) ≤ moPowerBathRate α β ν := by
  have hb : 0 ≤ 2 * α / β := by positivity
  have hY : 0 ≤ (2 * α / β) ^ (ν / (1 - ν)) := Real.rpow_nonneg hb _
  have hrate : moPowerBathRate α β ν = 2 * α * (2 * α / β) ^ (ν / (1 - ν)) := rfl
  have hpow : 0 ≤ β * y ^ (1 / ν) := mul_nonneg hβ.le (Real.rpow_nonneg hy _)
  rcases le_or_gt y ((2 * α / β) ^ (ν / (1 - ν))) with hyY | hyY
  · rw [hrate]
    nlinarith
  · have hypos : 0 < y := hY.trans_lt hyY
    have ha : 0 ≤ (1 - ν) / ν := div_nonneg (by linarith) hν0.le
    have h1ν : (1 - ν) ≠ 0 := by linarith
    have hYa : ((2 * α / β) ^ (ν / (1 - ν))) ^ ((1 - ν) / ν) = 2 * α / β := by
      rw [← Real.rpow_mul hb, show ν / (1 - ν) * ((1 - ν) / ν) = 1 by
        field_simp, Real.rpow_one]
    have hya : 2 * α / β ≤ y ^ ((1 - ν) / ν) := hYa ▸ Real.rpow_le_rpow hY hyY.le ha
    rw [div_le_iff₀ hβ] at hya
    have hsplit : y ^ (1 / ν) = y ^ ((1 - ν) / ν) * y := by
      rw [← Real.rpow_add_one hypos.ne']
      congr 1
      field_simp
      ring
    have hge : 2 * α * y ≤ β * y ^ (1 / ν) := by
      rw [hsplit]
      nlinarith
    have : 0 ≤ moPowerBathRate α β ν := by rw [hrate]; positivity
    linarith

/-- `log Z_B ≤ c₀ V + log 3` for the power-law bath, for any number of levels. -/
theorem mo_power_bath_log_partition_le {α V β ν : ℝ} (hα : 0 < α) (hV : 0 < V) (hβ : 0 < β)
    (hν0 : 0 < ν) (hν1 : ν < 1) (n : ℕ) :
    Real.log (moBathPartition β (moPowerBathEnergy α V ν n)) ≤
      moPowerBathRate α β ν * V + Real.log 3 := by
  set c := moPowerBathRate α β ν * V with hc
  have hc0 : 0 ≤ c := by
    have := mo_power_gain_le hα hβ hν0 hν1 (le_refl 0)
    rw [Real.zero_rpow (one_div_pos.2 hν0).ne'] at this
    rw [hc]
    nlinarith
  let f : ℕ → ℝ := fun m => Real.exp (-β * (V * (Real.log (m : ℝ) / (α * V)) ^ (1 / ν)))
  have hterm : ∀ i : ℕ, f (i + 1) ≤ Real.exp c * (1 / ((i : ℝ) + 1) ^ 2) := by
    intro i
    have hk : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    set s := Real.log ((i : ℝ) + 1) with hs
    have hs0 : 0 ≤ s := Real.log_nonneg (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hy : 0 ≤ s / (α * V) := div_nonneg hs0 (by positivity)
    have hg := mul_le_mul_of_nonneg_right (mo_power_gain_le hα hβ hν0 hν1 hy) hV.le
    have h1 : 2 * α * (s / (α * V)) * V = 2 * s := by field_simp
    have hle : -β * (V * (s / (α * V)) ^ (1 / ν)) ≤ c - 2 * s := by
      rw [hc]
      nlinarith
    have h2s : Real.exp (2 * s) = ((i : ℝ) + 1) ^ 2 := by
      rw [show 2 * s = Real.log (((i : ℝ) + 1) ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    show Real.exp (-β * (V * (Real.log ((i + 1 : ℕ) : ℝ) / (α * V)) ^ (1 / ν))) ≤ _
    push_cast
    calc _ ≤ Real.exp (c - 2 * s) := Real.exp_le_exp.2 hle
      _ = _ := by rw [Real.exp_sub, h2s, div_eq_mul_one_div]
  have hZ : moBathPartition β (moPowerBathEnergy α V ν n) ≤ 3 * Real.exp c := by
    unfold moBathPartition moPowerBathEnergy
    rw [Fin.sum_univ_eq_sum_range f (n + 1), sum_range_succ']
    have h0 : f 0 = 1 := by simp [f, Real.zero_rpow (inv_ne_zero hν0.ne')]
    have hsum : ∑ i ∈ range n, f (i + 1) ≤ Real.exp c * 2 := by
      calc _ ≤ ∑ i ∈ range n, Real.exp c * (1 / ((i : ℝ) + 1) ^ 2) :=
            sum_le_sum fun i _ => hterm i
        _ = Real.exp c * ∑ i ∈ range n, 1 / ((i : ℝ) + 1) ^ 2 := by rw [mul_sum]
        _ ≤ Real.exp c * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have := mo_inv_sq_sum_le n
          have : 0 ≤ 1 / (n : ℝ) := by positivity
          linarith
    have h1 : 1 ≤ Real.exp c := Real.one_le_exp hc0
    rw [h0]
    linarith
  have hZpos : 0 < moBathPartition β (moPowerBathEnergy α V ν n) := moBathPartition_pos β _
  calc _ ≤ Real.log (3 * Real.exp c) := Real.log_le_log hZpos hZ
    _ = c + Real.log 3 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring

/-- At the round-3 threshold, `S(E₀) = α V (α ν δ/ℓ)^{ν/(1-ν)}` (Suppl. eq. (127)). -/
theorem mo_power_threshold_entropy {α V ν δ ℓ : ℝ} (hα : 0 < α) (hV : 0 < V) (hν0 : 0 < ν)
    (hδ : 0 ≤ δ) (hℓ : 0 < ℓ) :
    moPowerEntropy α V ν (moPowerThreshold α V ν δ ℓ) =
      α * V * (α * ν * δ / ℓ) ^ (ν / (1 - ν)) := by
  have hy : 0 ≤ α * ν * δ / ℓ := by positivity
  unfold moPowerEntropy moPowerThreshold
  rw [Real.mul_rpow hV.le (Real.rpow_nonneg hy _), ← Real.rpow_mul hy,
    show 1 / (1 - ν) * ν = ν / (1 - ν) by ring]
  have hVV : V ^ (1 - ν) * V ^ ν = V := by rw [← Real.rpow_add hV]; simp
  calc α * V ^ (1 - ν) * (V ^ ν * (α * ν * δ / ℓ) ^ (ν / (1 - ν))) =
      α * (V ^ (1 - ν) * V ^ ν) * (α * ν * δ / ℓ) ^ (ν / (1 - ν)) := by ring
    _ = _ := by rw [hVV]

/-- A volume-indexed bath family for every `ν ∈ (0,1)`: with `n = ⌊e^{V²}⌋₊`, for every `V ≥ 1`
and shift `δ > 0` with `α (α ν δ/ℓ)^{ν/(1-ν)} ≤ V`, the bridge bounds at the round-3 threshold
`E₀` (with `κ = 2`) and `log Z_B ≤ (c₀ + log 3) V` hold together. -/
theorem mo_power_bath_family {α β ν V δ ℓ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν0 : 0 < ν)
    (hν1 : ν < 1) (hV : 1 ≤ V) (hδ : 0 < δ) (hℓ : 0 < ℓ)
    (hrange : α * (α * ν * δ / ℓ) ^ (ν / (1 - ν)) ≤ V) :
    Real.exp (moPowerEntropy α V ν (moPowerThreshold α V ν δ ℓ)) ≤
        moBathCount (moPowerBathEnergy α V ν (moBathCutoff V)) (moPowerThreshold α V ν δ ℓ) ∧
      (moBathCount (moPowerBathEnergy α V ν (moBathCutoff V))
          (moPowerThreshold α V ν δ ℓ + δ) : ℝ) ≤
        2 * Real.exp (moPowerEntropy α V ν (moPowerThreshold α V ν δ ℓ + δ)) ∧
      Real.log (moBathPartition β (moPowerBathEnergy α V ν (moBathCutoff V))) ≤
        (moPowerBathRate α β ν + Real.log 3) * V := by
  have hV0 : 0 < V := by linarith
  have hE₀ : 0 ≤ moPowerThreshold α V ν δ ℓ := by
    unfold moPowerThreshold
    have : 0 ≤ α * ν * δ / ℓ := by positivity
    positivity
  have hiff : ∀ E, 0 ≤ E → ∀ k : Fin (moBathCutoff V + 1),
      moPowerBathEnergy α V ν (moBathCutoff V) k ≤ E ↔
        ((k : ℕ) : ℝ) ≤ Real.exp (moPowerEntropy α V ν E) :=
    fun E hE k => mo_power_level_le_iff hα hV0 hν0 hE k
  have hS : ∀ E, 0 ≤ E → 0 ≤ moPowerEntropy α V ν E := fun E hE => by
    unfold moPowerEntropy; positivity
  refine ⟨mo_level_count_ge _ (Real.exp_pos _).le ?_ (hiff _ hE₀),
    mo_level_count_le _ (Real.one_le_exp (hS _ (by linarith))) (hiff _ (by linarith)), ?_⟩
  · rw [mo_power_threshold_entropy hα hV0 hν0 hδ.le hℓ]
    have hle : α * V * (α * ν * δ / ℓ) ^ (ν / (1 - ν)) ≤ V ^ 2 := by
      have := mul_le_mul_of_nonneg_left hrange hV0.le
      nlinarith
    exact (Real.exp_le_exp.2 hle).trans_lt (Nat.lt_floor_add_one _)
  · have h := mo_power_bath_log_partition_le hα hV0 hβ hν0 hν1 (moBathCutoff V)
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    nlinarith

/-- `ν/(1-ν) = D` for the radiation exponent `ν = D/(D+1)`. -/
theorem mo_radiation_exponent_ratio (D : ℕ) :
    ((D : ℝ) / (D + 1)) / (1 - (D : ℝ) / (D + 1)) = D := by
  have hD : (D : ℝ) + 1 ≠ 0 := by positivity
  rw [one_sub_div hD, add_sub_cancel_left, div_div_div_cancel_right₀ hD, div_one]

/-- Radiation case `ν = D/(D+1)` of the bath family: range `α (α ν δ/ℓ)^D ≤ V`,
`log Z_B ≤ (2α (2α/β)^D + log 3) V`. -/
theorem mo_radiation_bath_family {α β ν V δ ℓ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1)) (hα : 0 < α) (hβ : 0 < β) (hV : 1 ≤ V) (hδ : 0 < δ)
    (hℓ : 0 < ℓ) (hrange : α * (α * ν * δ / ℓ) ^ D ≤ V) :
    Real.exp (moPowerEntropy α V ν (moPowerThreshold α V ν δ ℓ)) ≤
        moBathCount (moPowerBathEnergy α V ν (moBathCutoff V)) (moPowerThreshold α V ν δ ℓ) ∧
      (moBathCount (moPowerBathEnergy α V ν (moBathCutoff V))
          (moPowerThreshold α V ν δ ℓ + δ) : ℝ) ≤
        2 * Real.exp (moPowerEntropy α V ν (moPowerThreshold α V ν δ ℓ + δ)) ∧
      Real.log (moBathPartition β (moPowerBathEnergy α V ν (moBathCutoff V))) ≤
        (2 * α * (2 * α / β) ^ D + Real.log 3) * V := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hν0 : 0 < ν := by rw [hνD]; exact div_pos (by linarith) (by linarith)
  have hν1 : ν < 1 := by rw [hνD, div_lt_one (by linarith)]; linarith
  have hratio : ν / (1 - ν) = D := by rw [hνD]; exact mo_radiation_exponent_ratio D
  obtain ⟨h1, h2, h3⟩ := mo_power_bath_family hα hβ hν0 hν1 hV hδ hℓ
    (by rw [hratio, Real.rpow_natCast]; exact hrange)
  rw [moPowerBathRate, hratio, Real.rpow_natCast] at h3
  exact ⟨h1, h2, h3⟩

end PowerBath

section Witness

/-- Witness system energies: six levels, ground `0` at energy `0`, five excited levels at `1`. -/
noncomputable def moWitnessEps : Fin 6 → ℝ := fun s => if s = 0 then 0 else 1

/-- Witness ground set `{0}`. -/
def moWitnessGround : Finset (Fin 6) := {0}

/-- Witness initial system populations: the Gibbs state of `moWitnessEps` at temperature `1`. -/
noncomputable def moWitnessLam : Fin 6 → ℝ :=
  fun s => Real.exp (-moWitnessEps s / 1) / ∑ r, Real.exp (-moWitnessEps r / 1)

/-- Witness smallest population `e^{-1}/Z_S`. -/
noncomputable def moWitnessLamMin : ℝ := Real.exp (-1) / ∑ r, Real.exp (-moWitnessEps r / 1)

/-- The identity protocol leaves the system populations unchanged. -/
theorem mo_final_excited_identity {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ]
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

/-- A fully non-vacuous instance of the eventual radiation time law (`ν = D/(D+1)`): for every
`D ≥ 1` there is `t₁ ≥ 1` such that for every `t ≥ t₁` the six-level witness system (Gibbs at
`T' = 1`), the power-law bath of volume `V = t^D` with `α = ℓ = log 2`, `κ = 2`, `β = 1`, and the
identity protocol with work cap `w = t - 1` satisfy every non-structural hypothesis of
`mo_radiation_eventual_time_bound` with `Δ = J = v = u = u₀ = V₀ = 1`. -/
theorem mo_radiation_witness_hypotheses (D : ℕ) (hD : 1 ≤ D) :
    ∃ t₁ : ℝ, 1 ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t →
      let ν : ℝ := (D : ℝ) / (D + 1)
      let ℓ : ℝ := Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2))
      let V : ℝ := t ^ D
      let E := moPowerBathEnergy ℓ V ν (moBathCutoff V)
      let E₀ := moPowerThreshold ℓ V ν (1 + (t - 1)) ℓ
      let c : ℝ := moPowerBathRate ℓ 1 ν + Real.log 3
      0 < moWitnessLamMin ∧ (∀ s, moWitnessLamMin ≤ moWitnessLam s) ∧
      (∀ s ∈ moWitnessGround, moWitnessEps s = 0) ∧ (∀ s ∉ moWitnessGround, 1 ≤ moWitnessEps s) ∧
      (∀ s, moWitnessEps s ≤ 1) ∧
      (∀ y x, (1 : Matrix (Fin 6 × Fin (moBathCutoff V + 1)) (Fin 6 × Fin (moBathCutoff V + 1)) ℝ)
          y x ≠ 0 → moJointEnergy moWitnessEps E y - moJointEnergy moWitnessEps E x ≤ t - 1) ∧
      moFinalExcited 1 moWitnessLam E moWitnessGround 1 =
        moGibbsExcited moWitnessEps moWitnessGround 1 ∧
      0 < ℓ ∧ 0 < 1 + (t - 1) ∧
      3 * (moWitnessGround.card : ℝ) * 2 < 2 * Fintype.card (Fin 6) ∧
      Real.exp (moPowerEntropy ℓ V ν E₀) ≤ moBathCount E E₀ ∧
      (moBathCount E (E₀ + (1 + (t - 1))) : ℝ) ≤
        2 * Real.exp (moPowerEntropy ℓ V ν (E₀ + (1 + (t - 1)))) ∧
      0 < t ∧ V ≤ (1 * t) ^ D ∧ t - 1 ≤ 1 * t ∧ (1 : ℝ) ≤ 1 * t ∧
      0 ≤ c ∧ Real.log (moBathPartition 1 E) ≤ c * V ∧ 1 ≤ V ∧ 1 * t ≤ 1 + (t - 1) ∧
      moDomTime ℓ ν 1 ℓ 1 (moDomRate c moWitnessGround.card moWitnessLamMin 1) ≤ t := by
  refine ⟨max 1 (moDomTime
      (Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2))) ((D : ℝ) / (D + 1)) 1
      (Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2))) 1
      (moDomRate (moPowerBathRate
        (Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2))) 1
          ((D : ℝ) / (D + 1)) + Real.log 3) moWitnessGround.card moWitnessLamMin 1)),
    le_max_left _ _, ?_⟩
  intro t ht ν ℓ V E E₀ c
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hℓ2 : ℓ = Real.log 2 := by
    show Real.log _ = _
    norm_num [moWitnessGround]
  have hℓ : 0 < ℓ := by rw [hℓ2]; exact Real.log_pos (by norm_num)
  have hℓ1 : ℓ ≤ 1 := by rw [hℓ2]; linarith [Real.log_two_lt_d9]
  have hν0 : 0 < ν := div_pos (by linarith) (by linarith)
  have hν1 : ν < 1 := by
    show (D : ℝ) / (D + 1) < 1
    rw [div_lt_one (by linarith)]; linarith
  have hV1 : 1 ≤ V := one_le_pow₀ ht1
  have hZS : 0 < ∑ r, Real.exp (-moWitnessEps r / 1) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hTop : ∀ s, moWitnessEps s ≤ 1 := fun s => by unfold moWitnessEps; split_ifs <;> norm_num
  have hrange : ℓ * (ℓ * ν * (1 + (t - 1)) / ℓ) ^ (ν / (1 - ν)) ≤ V := by
    have hratio : ν / (1 - ν) = D := mo_radiation_exponent_ratio D
    rw [hratio, Real.rpow_natCast, mul_assoc, mul_div_cancel_left₀ _ hℓ.ne',
      show 1 + (t - 1) = t by ring, mul_pow]
    show ℓ * (ν ^ D * t ^ D) ≤ t ^ D
    have hνD : ν ^ D ≤ 1 := pow_le_one₀ hν0.le hν1.le
    have htD : 0 ≤ t ^ D := by positivity
    have hν' : 0 ≤ ν ^ D := by positivity
    have : ℓ * ν ^ D ≤ 1 := by nlinarith
    nlinarith
  obtain ⟨hLow, hUp, hZ⟩ := mo_power_bath_family (β := 1) hℓ one_pos hν0 hν1 hV1
    (δ := 1 + (t - 1)) (by linarith) hℓ hrange
  refine ⟨div_pos (Real.exp_pos _) hZS, fun s => div_le_div_of_nonneg_right (Real.exp_le_exp.2
      (by have := hTop s; rw [div_one]; linarith)) hZS.le,
    fun s hs => by simp [moWitnessGround] at hs; simp [hs, moWitnessEps],
    fun s hs => by simp [moWitnessGround] at hs; simp [hs, moWitnessEps], hTop, ?_, ?_, hℓ,
    by linarith, by norm_num [moWitnessGround], hLow, hUp, by linarith, by rw [one_mul],
    by linarith, by linarith, ?_, hZ, hV1, by linarith, (le_max_right _ _).trans ht⟩
  · intro y x hyx
    rw [Matrix.one_apply] at hyx
    split_ifs at hyx with h
    · rw [h, sub_self]; linarith
    · exact absurd rfl hyx
  · rw [mo_final_excited_identity, moGibbsExcited, Finset.sum_div]
    rfl
  · have := mo_power_gain_le hℓ one_pos hν0 hν1 (le_refl 0)
    rw [Real.zero_rpow (one_div_pos.2 hν0).ne'] at this
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    show 0 ≤ moPowerBathRate ℓ 1 ν + Real.log 3
    linarith

end Witness

end Coelestis.Thermodynamics
