import Coelestis.Thermodynamics.CoolingPowerBathFamily

/-!
# TH-35 · A cooling permutation protocol that satisfies the eventual radiation time law

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4.
Locators use the continuous arXiv v4 numbering: energy conservation and the work cap
(arXiv v4 eqs. (4)–(5)), the time law (arXiv v4 eq. (14), Suppl. eq. (60)).

The round-6 instance `mo_radiation_witness_hypotheses` used the identity protocol, which does not
cool. This module replaces it by a protocol that does.

**Protocol.** On the six-level witness system (ground `{0}`, five excited levels at energy `1`,
initially Gibbs at temperature `1`) coupled to the round-6 power-law bath at `β = 1`, the protocol
`moCoolSwap` is the permutation matrix of one transposition `|1, b₀⟩ ↔ |0, b_K⟩`: an excited
system level with the bath in its lowest level `b₀` (energy `0`) is exchanged with the ground
level and the bath in the level `b_K`, `K = ⌈e^{S(1)}⌉₊ + 1` (`moCoolLevel`). The bath level
`b_K` has energy `1 < E_K ≤ t`, so the transition costs work `E_K - 1 ≤ t - 1 = w` in one
direction and releases work in the other: the round-2 work cap holds with `w = t - 1`.

**Results.**
* `mo_final_excited_swap`: for any transposition `a ↔ b` with `a` excited and `b` in the ground
  space, the final excited population is the initial one minus `p(a)` plus `p(b)`.
* `mo_witness_temp_spec`: if `0 < p` is below the initial Gibbs value `5e^{-1}/(1+5e^{-1})`, then
  `T' = 1/ln(5(1-p)/p)` (`moWitnessTemp`) lies in `(0,1)` and its Gibbs excited population is `p`.
* `mo_radiation_cooling_witness`: for every `D ≥ 1` there is `t₁ ≥ 4` such that for every
  `t ≥ t₁` the swap protocol is doubly stochastic, satisfies the work cap with `w = t - 1`, lowers
  the excited population strictly below its initial Gibbs value, so `0 < T' < 1` (strictly below
  the initial temperature `1`), and the round-4 eventual radiation time law applies to it:
  `1/(2 (2ℓ/ℓ)^{D+1}) · t^{-(2D+1)} ≤ T'`. The other hypotheses are those of round 6.

Proof sketch. `y = swap a b x ⟺ x = swap a b y`, so the final population at `y` is `p(swap y)`;
on the excited set only `y = a` changes. `p(b) < p(a)` because `λ₀/λ₁ = e` and `E_K > 1`.
The level `K` exists below the cutoff because `e^{S(1)} + 2 ≤ e^{S(t)} ≤ e^{V²}` for `t ≥ 4`
(`S(t) ≥ 2 S(1)`, `e^{S(1)} ≥ 2`).

Not shown: tightness. One transposition removes only `p(a) - p(b) ≤ λ₁/Z_B` of excited
population, so `T'` stays close to `1` while the lower bound decays like `t^{-(2D+1)}`.
Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset
namespace Coelestis.Thermodynamics

section SwapProtocol

/-- Permutation matrix of the transposition `a ↔ b`: `P y x = 1` iff `y = swap a b x`. -/
def moSwapMatrix {α : Type*} [DecidableEq α] (a b : α) : Matrix α α ℝ :=
  fun y x => if y = Equiv.swap a b x then 1 else 0

theorem mo_swap_eq_iff {α : Type*} [DecidableEq α] (a b x y : α) :
    y = Equiv.swap a b x ↔ x = Equiv.swap a b y := by
  constructor <;> rintro rfl <;> simp

/-- The transposition matrix is doubly stochastic. -/
theorem mo_swap_matrix_stochastic {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    (∀ y x, 0 ≤ moSwapMatrix a b y x) ∧ (∀ y, ∑ x, moSwapMatrix a b y x = 1) ∧
      (∀ x, ∑ y, moSwapMatrix a b y x = 1) := by
  refine ⟨fun y x => by unfold moSwapMatrix; split_ifs <;> norm_num, fun y => ?_, fun x => ?_⟩
  · unfold moSwapMatrix
    simp_rw [mo_swap_eq_iff a b _ y]
    simp
  · unfold moSwapMatrix
    simp

/-- Applying the transposition to a population vector: `∑ₓ f x P y x = f (swap a b y)`. -/
theorem mo_swap_matrix_apply {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) (a b y : α) :
    ∑ x, f x * moSwapMatrix a b y x = f (Equiv.swap a b y) := by
  unfold moSwapMatrix
  simp_rw [mo_swap_eq_iff a b _ y]
  simp

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- Final excited population under a transposition, as a sum of permuted initial populations. -/
theorem mo_final_excited_swap_eq_sum (β : ℝ) (lam : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    (a b : σ × ι) :
    moFinalExcited β lam E G (moSwapMatrix a b) =
      ∑ y ∈ univ.filter (fun y : σ × ι => y.1 ∉ G), moInitial β lam E (Equiv.swap a b y) := by
  unfold moFinalExcited
  exact sum_congr rfl fun y _ => mo_swap_matrix_apply _ a b y

/-- A transposition of an excited level `a` with a ground level `b` changes the excited
population by `p(b) - p(a)`. -/
theorem mo_final_excited_swap (β : ℝ) (lam : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    {a b : σ × ι} (ha : a.1 ∉ G) (hb : b.1 ∈ G) :
    moFinalExcited β lam E G (moSwapMatrix a b) =
      moFinalExcited β lam E G 1 - moInitial β lam E a + moInitial β lam E b := by
  have hid : moFinalExcited β lam E G 1 =
      ∑ y ∈ univ.filter (fun y : σ × ι => y.1 ∉ G), moInitial β lam E y := by
    unfold moFinalExcited
    exact sum_congr rfl fun y _ => by simp [Matrix.one_apply]
  have hpt : ∀ y ∈ univ.filter (fun y : σ × ι => y.1 ∉ G),
      moInitial β lam E (Equiv.swap a b y) =
        moInitial β lam E y + (if a = y then moInitial β lam E b - moInitial β lam E a else 0) := by
    intro y hy
    have hyb : y ≠ b := by rintro rfl; exact (mem_filter.1 hy).2 hb
    by_cases hya : a = y
    · subst hya; simp
    · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hya) hyb]
      simp [hya]
  have haS : a ∈ univ.filter (fun y : σ × ι => y.1 ∉ G) := mem_filter.2 ⟨mem_univ _, ha⟩
  rw [mo_final_excited_swap_eq_sum, hid, sum_congr rfl hpt, sum_add_distrib, sum_ite_eq]
  simp only [haS, ite_true]
  ring

/-- With positive populations and a nonempty excited set, the final excited population under a
transposition is positive. -/
theorem mo_final_excited_swap_pos [Nonempty ι] {β : ℝ} {lam : σ → ℝ} (E : ι → ℝ)
    {G : Finset σ} (a b : σ × ι) (hlam : ∀ s, 0 < lam s) {s₀ : σ} (hs₀ : s₀ ∉ G) (b₀ : ι) :
    0 < moFinalExcited β lam E G (moSwapMatrix a b) := by
  rw [mo_final_excited_swap_eq_sum]
  have hZ := moBathPartition_pos β E
  refine sum_pos (fun y _ => ?_) ⟨(s₀, b₀), mem_filter.2 ⟨mem_univ _, hs₀⟩⟩
  unfold moInitial
  have := hlam (Equiv.swap a b y).1
  positivity

end SwapProtocol

section CoolingWitness

/-- Bath level used by the cooling swap: `K = ⌈e^{S(1)}⌉₊ + 1`, clamped to the cutoff `n`. -/
noncomputable def moCoolLevel (α V ν : ℝ) (n : ℕ) : Fin (n + 1) :=
  ⟨min (⌈Real.exp (moPowerEntropy α V ν 1)⌉₊ + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Cooling protocol on the witness: the transposition `|1, b₀⟩ ↔ |0, b_K⟩`. -/
noncomputable def moCoolSwap (α V ν : ℝ) (n : ℕ) :
    Matrix (Fin 6 × Fin (n + 1)) (Fin 6 × Fin (n + 1)) ℝ :=
  moSwapMatrix ((1 : Fin 6), (0 : Fin (n + 1))) ((0 : Fin 6), moCoolLevel α V ν n)

/-- Temperature whose witness Gibbs excited population is `p`: `T' = 1/ln(5(1-p)/p)`. -/
noncomputable def moWitnessTemp (p : ℝ) : ℝ := 1 / Real.log (5 * (1 - p) / p)

/-- Gibbs excited population of the six-level witness: `5e^{-1/T}/(1 + 5e^{-1/T})`. -/
theorem mo_witness_gibbs_excited (T : ℝ) :
    moGibbsExcited moWitnessEps moWitnessGround T =
      5 * Real.exp (-1 / T) / (1 + 5 * Real.exp (-1 / T)) := by
  unfold moGibbsExcited
  simp [Fin.sum_univ_six, moWitnessEps, moWitnessGround, Finset.sum_filter]
  ring

/-- Below the initial Gibbs value, `moWitnessTemp p` lies in `(0,1)` and reproduces `p`. -/
theorem mo_witness_temp_spec {p : ℝ} (hp0 : 0 < p)
    (hp : p < moGibbsExcited moWitnessEps moWitnessGround 1) :
    0 < moWitnessTemp p ∧ moWitnessTemp p < 1 ∧
      moGibbsExcited moWitnessEps moWitnessGround (moWitnessTemp p) = p := by
  rw [mo_witness_gibbs_excited] at hp
  have hq0 : 0 < Real.exp (-1 / 1) := Real.exp_pos _
  have hden : (0 : ℝ) < 1 + 5 * Real.exp (-1 / 1) := by positivity
  have hp' : p * (1 + 5 * Real.exp (-1 / 1)) < 5 * Real.exp (-1 / 1) := by
    rwa [lt_div_iff₀ hden] at hp
  have hp1 : p < 1 := by nlinarith
  have hr0 : 0 < 5 * (1 - p) / p := div_pos (by linarith) hp0
  have hr : 1 / Real.exp (-1 / 1) < 5 * (1 - p) / p := by
    rw [div_lt_div_iff₀ hq0 hp0]
    nlinarith
  have hlog : 1 < Real.log (5 * (1 - p) / p) := by
    have h1 : Real.log (1 / Real.exp (-1 / 1)) = 1 := by
      rw [one_div, ← Real.exp_neg, Real.log_exp]; norm_num
    have h2 := Real.log_lt_log (by positivity) hr
    rwa [h1] at h2
  refine ⟨div_pos one_pos (by linarith), ?_, ?_⟩
  · unfold moWitnessTemp
    rw [div_lt_one (by linarith)]
    exact hlog
  · rw [mo_witness_gibbs_excited]
    have hx : Real.exp (-1 / moWitnessTemp p) = p / (5 * (1 - p)) := by
      unfold moWitnessTemp
      rw [div_div_eq_mul_div, div_one, neg_one_mul, Real.exp_neg, Real.exp_log hr0]
      field_simp
    have h1p : (1 - p) ≠ 0 := by linarith
    rw [hx]
    field_simp
    ring

/-- A cooling instance of the eventual radiation time law (`ν = D/(D+1)`): for every `D ≥ 1`
there is `t₁ ≥ 4` such that for every `t ≥ t₁` the transposition protocol `moCoolSwap` on the
round-6 witness (six-level system Gibbs at temperature `1`, power-law bath of volume `t^D` with
`α = ℓ = log 2` at `β = 1`) is doubly stochastic, obeys the work cap `w = t - 1`, lowers the
excited population strictly below its initial Gibbs value, reaches a final temperature
`0 < T' < 1`, and satisfies the round-4 lower bound on `T'`. -/
theorem mo_radiation_cooling_witness (D : ℕ) (hD : 1 ≤ D) :
    ∃ t₁ : ℝ, 4 ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t →
      let ν : ℝ := (D : ℝ) / (D + 1)
      let ℓ : ℝ := Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2))
      let V : ℝ := t ^ D
      let n : ℕ := moBathCutoff V
      let E := moPowerBathEnergy ℓ V ν n
      let P := moCoolSwap ℓ V ν n
      let p := moFinalExcited 1 moWitnessLam E moWitnessGround P
      (∀ y x, 0 ≤ P y x) ∧ (∀ y, ∑ x, P y x = 1) ∧ (∀ x, ∑ y, P y x = 1) ∧
      (∀ y x, P y x ≠ 0 →
        moJointEnergy moWitnessEps E y - moJointEnergy moWitnessEps E x ≤ t - 1) ∧
      p < moGibbsExcited moWitnessEps moWitnessGround 1 ∧
      0 < moWitnessTemp p ∧ moWitnessTemp p < 1 ∧
      p = moGibbsExcited moWitnessEps moWitnessGround (moWitnessTemp p) ∧
      1 / (2 * 1 * 1 ^ D * (2 * ℓ * 1 / ℓ) ^ ((D : ℝ) + 1)) * t ^ (-(2 * (D : ℝ) + 1)) ≤
        moWitnessTemp p := by
  obtain ⟨t₁, -, h6⟩ := mo_radiation_witness_hypotheses D hD
  refine ⟨max t₁ 4, le_max_right _ _, ?_⟩
  intro t ht ν ℓ V n E P p
  have h6t := h6 t ((le_max_left _ _).trans ht)
  dsimp only at h6t
  obtain ⟨hlamMin, hlam, hGround, hGap, hTop, -, -, hα, hJw, hdg, hLow, hUp, ht0, hVol,
    hWT, hJT, hc, hlogZ, hV₀V, hGrow, ht₀⟩ := h6t
  have ht4 : 4 ≤ t := (le_max_right _ _).trans ht
  have ht1 : 1 ≤ t := by linarith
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
  have hνh : 1 / 2 ≤ ν := by
    show 1 / 2 ≤ (D : ℝ) / (D + 1)
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hV1 : 1 ≤ V := one_le_pow₀ ht1
  have hV0 : 0 < V := by linarith
  have htV : t ≤ V := le_self_pow₀ ht1 (by omega)
  -- entropies at energies `1` and `t`
  obtain ⟨S1, hS1⟩ : ∃ S, S = moPowerEntropy ℓ V ν 1 := ⟨_, rfl⟩
  obtain ⟨St, hSt⟩ : ∃ S, S = moPowerEntropy ℓ V ν t := ⟨_, rfl⟩
  have hA1 : 1 ≤ V ^ (1 - ν) := Real.one_le_rpow hV1 (by linarith)
  have hAV : V ^ (1 - ν) ≤ V := by
    simpa using Real.rpow_le_rpow_of_exponent_le hV1 (show 1 - ν ≤ 1 by linarith)
  have hS1eq : S1 = ℓ * V ^ (1 - ν) := by rw [hS1, moPowerEntropy, Real.one_rpow, mul_one]
  have hS1ℓ : ℓ ≤ S1 := by rw [hS1eq]; nlinarith
  have htν2 : 2 ≤ t ^ ν := by
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (2 : ℝ) = 4 ^ ((1 : ℝ) / 2) := h4.symm
      _ ≤ t ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) ht4 (by norm_num)
      _ ≤ t ^ ν := Real.rpow_le_rpow_of_exponent_le ht1 hνh
  have htν : t ^ ν ≤ t := by
    simpa using Real.rpow_le_rpow_of_exponent_le ht1 hν1.le
  have hSteq : St = S1 * t ^ ν := by rw [hSt, hS1eq, moPowerEntropy]
  have hS1pos : 0 < S1 := lt_of_lt_of_le hℓ hS1ℓ
  have hSt2 : 2 * S1 ≤ St := by rw [hSteq]; nlinarith
  have hStV : St ≤ V ^ 2 := by
    rw [hSteq, hS1eq]
    have hA0 : 0 ≤ V ^ (1 - ν) := by linarith
    have h1 : ℓ * V ^ (1 - ν) ≤ V := by nlinarith
    have h2 : 0 ≤ t ^ ν := by linarith
    calc ℓ * V ^ (1 - ν) * t ^ ν ≤ V * t := mul_le_mul h1 htν h2 hV0.le
      _ ≤ V * V := mul_le_mul_of_nonneg_left htV hV0.le
      _ = V ^ 2 := by ring
  have hX2 : 2 ≤ Real.exp S1 := by
    have := Real.exp_le_exp.2 hS1ℓ
    rwa [hℓ2, Real.exp_log (by norm_num)] at this
  have hgap : Real.exp S1 + 2 ≤ Real.exp St := by
    have h := Real.exp_le_exp.2 hSt2
    rw [show 2 * S1 = S1 + S1 by ring, Real.exp_add] at h
    nlinarith
  -- the bath level `K`
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈Real.exp S1⌉₊ + 1 := ⟨_, rfl⟩
  have hKup : (K : ℝ) ≤ Real.exp St := by
    have := Nat.ceil_lt_add_one (Real.exp_pos S1).le
    rw [hK]; push_cast; linarith
  have hKlow : Real.exp S1 < K := by
    rw [hK]; push_cast; linarith [Nat.le_ceil (Real.exp S1)]
  have hKn : K ≤ n := by
    apply Nat.le_floor
    exact hKup.trans (Real.exp_le_exp.2 hStV)
  have hval : ((moCoolLevel ℓ V ν n : Fin (n + 1)) : ℕ) = K := by
    show min (⌈Real.exp (moPowerEntropy ℓ V ν 1)⌉₊ + 1) n = K
    rw [← hS1, ← hK]
    exact min_eq_left hKn
  obtain ⟨EK, hEK⟩ : ∃ X, X = E (moCoolLevel ℓ V ν n) := ⟨_, rfl⟩
  have hEKiff : ∀ X, 0 ≤ X → (EK ≤ X ↔ (K : ℝ) ≤ Real.exp (moPowerEntropy ℓ V ν X)) := by
    intro X hX
    rw [hEK, ← hval]
    exact mo_power_level_le_iff hℓ hV0 hν0 hX _
  have hEK1 : 1 < EK := by
    by_contra h
    rw [not_lt] at h
    have := (hEKiff 1 one_pos.le).1 h
    rw [← hS1] at this
    linarith
  have hEKt : EK ≤ t := (hEKiff t (by linarith)).2 (by rw [← hSt]; exact hKup)
  have hE0 : E 0 = 0 := by
    show moPowerBathEnergy ℓ V ν n 0 = 0
    simp [moPowerBathEnergy, Real.zero_rpow (inv_ne_zero hν0.ne')]
  -- the protocol
  have hstoch := mo_swap_matrix_stochastic ((1 : Fin 6), (0 : Fin (n + 1)))
    ((0 : Fin 6), moCoolLevel ℓ V ν n)
  have he1 : moWitnessEps 1 = 1 := by simp [moWitnessEps]
  have he0 : moWitnessEps 0 = 0 := by simp [moWitnessEps]
  have hWork : ∀ y x, P y x ≠ 0 →
      moJointEnergy moWitnessEps E y - moJointEnergy moWitnessEps E x ≤ t - 1 := by
    intro y x hyx
    have hy : y = Equiv.swap ((1 : Fin 6), (0 : Fin (n + 1)))
        ((0 : Fin 6), moCoolLevel ℓ V ν n) x := by
      by_contra h
      exact hyx (by simp [P, moCoolSwap, moSwapMatrix, h])
    rw [hy, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; simp only [moJointEnergy]; rw [he1, he0, hE0, ← hEK]; linarith
    · subst h2; simp only [moJointEnergy]; rw [he1, he0, hE0, ← hEK]; linarith
    · linarith
  -- populations
  have hZS : 0 < ∑ r, Real.exp (-moWitnessEps r / 1) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hlam1 : moWitnessLam 1 = Real.exp (-1) * moWitnessLam 0 := by
    simp only [moWitnessLam, he1, he0]
    rw [neg_zero, zero_div, Real.exp_zero, div_one, mul_one_div]
  have hlam0 : 0 < moWitnessLam 0 := by
    unfold moWitnessLam; positivity
  have hZB := moBathPartition_pos 1 E
  have hab : moInitial 1 moWitnessLam E ((0 : Fin 6), moCoolLevel ℓ V ν n) <
      moInitial 1 moWitnessLam E ((1 : Fin 6), (0 : Fin (n + 1))) := by
    simp only [moInitial]
    rw [hE0, ← hEK, hlam1, mul_zero, Real.exp_zero, div_eq_mul_inv, div_eq_mul_inv]
    have hq : Real.exp (-1 * EK) < Real.exp (-1) := Real.exp_lt_exp.2 (by linarith)
    have hpos : 0 < moWitnessLam 0 * (moBathPartition 1 E)⁻¹ :=
      mul_pos hlam0 (inv_pos.2 hZB)
    calc _ = (moWitnessLam 0 * (moBathPartition 1 E)⁻¹) * Real.exp (-1 * EK) := by ring
      _ < (moWitnessLam 0 * (moBathPartition 1 E)⁻¹) * Real.exp (-1) :=
        mul_lt_mul_of_pos_left hq hpos
      _ = _ := by ring
  have hpeq := mo_final_excited_swap 1 moWitnessLam E moWitnessGround
    (a := ((1 : Fin 6), (0 : Fin (n + 1)))) (b := ((0 : Fin 6), moCoolLevel ℓ V ν n))
    (by simp [moWitnessGround]) (by simp [moWitnessGround])
  have hid : moFinalExcited 1 moWitnessLam E moWitnessGround 1 =
      moGibbsExcited moWitnessEps moWitnessGround 1 := by
    rw [mo_final_excited_identity, moGibbsExcited, Finset.sum_div]
    rfl
  have hp : p < moGibbsExcited moWitnessEps moWitnessGround 1 := by
    show moFinalExcited 1 moWitnessLam E moWitnessGround (moCoolSwap ℓ V ν n) < _
    rw [moCoolSwap, hpeq, hid]
    linarith
  have hp0 : 0 < p :=
    mo_final_excited_swap_pos E _ _ (fun s => hlamMin.trans_le (hlam s))
      (s₀ := 1) (by simp [moWitnessGround]) 0
  obtain ⟨hT0, hT1, hTeq⟩ := mo_witness_temp_spec hp0 hp
  refine ⟨hstoch.1, hstoch.2.1, hstoch.2.2, hWork, hp, hT0, hT1, hTeq.symm, ?_⟩
  exact mo_radiation_eventual_time_bound moWitnessEps E moWitnessLam moWitnessGround P D hD rfl
    one_pos one_pos hT0 hlamMin hlam hstoch.1 hstoch.2.1 hstoch.2.2 ⟨0, by simp [moWitnessGround]⟩
    hGround hGap hTop hWork hTeq.symm hα hJw two_pos hdg rfl hLow hUp ht0 one_pos one_pos hVol
    hWT hJT hc hlogZ one_pos hV₀V one_pos hGrow ht₀

end CoolingWitness

end Coelestis.Thermodynamics
