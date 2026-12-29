import Coelestis.Thermodynamics.CoolingEventualTimeLaw

/-!
# TH-35 · Probability-ranked counting step and a volume-indexed bath family

Two additions to the Masanes–Oppenheim finite-bath route (Nat. Commun. 8, 14538 (2017),
doi 10.1038/ncomms14538; arXiv:1412.3828v4).

**1. Probability ranking (their Supplementary `Q_X`, the shift `ξ` of Suppl. eq. (47)).**
The joint levels are ranked by initial probability, not by bath energy:
`Q_X = {(s, b) : λ_min e^{-βX}/Z_B ≤ λ_s e^{-β E_b}/Z_B}` (`moRankedSet`). Here `λ_s = lam s` are the
diagonal initial system populations, `λ_min ≤ λ_s ≤ λ_max` with `λ_min > 0` (explicit hypotheses),
and `T = 1/β` with `β > 0` is the initial bath temperature. A level of `Q_X` has bath energy at most
`X + T ln(λ_max/λ_min)`, hence joint energy at most `X + J + T ln(λ_max/λ_min)`, and by the work cap
it can enter the ground space only at bath energy `≤ X + ξ`, `ξ = J + T ln(λ_max/λ_min) + w`.
* `mo_ranked_excited_population_floor`: the final excited population is at least
  `λ_min e^{-βX}/Z_B · (|Q_X| - g N(X + ξ))`.
* `mo_ranked_card_ge` (helper): `|Q_X| ≥ d N(X)`.
* `mo_ranked_excited_floor`: hence the round-2 counting floor `moExcitedFloor` holds with the paper's
  shift, i.e. with `J` replaced by `J + T ln(λ_max/λ_min)`.
Since `ξ ≥ J + w`, the `d N(X)` form is also implied by the round-2 floor; the new content is the
exact `|Q_X|` count of the paper's route, which can exceed `d N(X)`.

**2. A bath family across volumes (non-vacuity of the round-3/4 bridge hypotheses).**
For `ν = 1/2` (radiation with `D = 1`) and `α > 0`, the bath `moSqrtBathEnergy α V n` has the
`n + 1` levels `k = 0, …, n` at energies `(ln k)²/(α² V)`, so that `S(E_k) = ln k` for
`S(E) = α V^{1/2} E^{1/2}`.
* `mo_sqrt_bath_count_le`: `N(E) ≤ 2 e^{S(E)}` for every `E ≥ 0` (the bridge `hUp`, `κ = 2`).
* `mo_sqrt_bath_count_ge`: `e^{S(E)} ≤ N(E)` whenever `e^{S(E)} < n + 1` (the bridge `hLow`).
* `mo_sqrt_bath_log_partition_le`: `log Z_B ≤ (α²/β) V + log 3` for every `n`, `V > 0`, `β > 0`.
* `mo_sqrt_bath_family`: with `n = ⌊e^{V²}⌋₊`, for every `V ≥ 1` and every shift `δ > 0` with
  `α² δ/(2ℓ) ≤ V`, the bridge bounds `hLow` at `E₀` and `hUp` at `E₀ + δ` (threshold `E₀` of round 3)
  and `log Z_B ≤ (α²/β + log 3) V` hold together.
What does not hold: for a fixed finite bath, `hLow` at `E₀(δ)` fails once `S(E₀(δ)) > log |bath|`,
so along the time law the bath must grow at least like `α² δ/(2ℓ) ≤ V`.

Proof sketch. (1) is the round-2 capacity argument (TH-39.2 `cooling_support_population_floor`)
with the ranked set. (2) `(ln k)²/(α²V) ≤ E ⟺ k ≤ e^{S(E)}`; the count of `k ≤ x` is `⌊x⌋₊ + 1`;
and `e^{-β (ln k)²/(α²V)} ≤ e^{α² V/β}/k²` (a completed square), with `∑ 1/k² ≤ 2`.
Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset
namespace Coelestis.Thermodynamics

section Ranked

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- Probability-ranked set `Q_X`: joint levels of initial weight at least `λ_min e^{-βX}/Z_B`. -/
noncomputable def moRankedSet (β : ℝ) (lam : σ → ℝ) (E : ι → ℝ) (lamMin X : ℝ) :
    Finset (σ × ι) :=
  univ.filter fun x => lamMin * Real.exp (-β * X) / moBathPartition β E ≤ moInitial β lam E x

omit [DecidableEq σ] [DecidableEq ι] in
/-- A level of `Q_X` has bath energy at most `X + T ln(λ_max/λ_min)`. -/
theorem mo_ranked_bath_energy_le [Nonempty ι] {β : ℝ} {lam : σ → ℝ} {E : ι → ℝ}
    {lamMin lamMax X : ℝ} (hβ : 0 < β) (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hlamMax : ∀ s, lam s ≤ lamMax) {x : σ × ι} (hx : x ∈ moRankedSet β lam E lamMin X) :
    E x.2 ≤ X + Real.log (lamMax / lamMin) / β := by
  have hZ := moBathPartition_pos β E
  have hmem := (mem_filter.1 hx).2
  unfold moInitial at hmem
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hZ] at hmem
  have hMax : 0 < lamMax := hlamMin.trans_le ((hlam x.1).trans (hlamMax x.1))
  have h1 : lamMin * Real.exp (-β * X) ≤ lamMax * Real.exp (-β * E x.2) :=
    hmem.trans (mul_le_mul_of_nonneg_right (hlamMax _) (Real.exp_pos _).le)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul hlamMin.ne' (Real.exp_pos _).ne', Real.log_mul hMax.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at h2
  rw [Real.log_div hMax.ne' hlamMin.ne']
  have h3 : (E x.2 - X) * β ≤ Real.log lamMax - Real.log lamMin := by linarith
  have h4 := (le_div_iff₀ hβ).2 h3
  linarith

omit [DecidableEq σ] [DecidableEq ι] in
/-- `|Q_X| ≥ d N(X)`: every joint level with bath energy at most `X` is in `Q_X`. -/
theorem mo_ranked_card_ge {β : ℝ} {lam : σ → ℝ} {E : ι → ℝ} {lamMin X : ℝ} (hβ : 0 ≤ β)
    (hlamMin : 0 ≤ lamMin) (hlam : ∀ s, lamMin ≤ lam s) :
    (Fintype.card σ : ℝ) * moBathCount E X ≤ (moRankedSet β lam E lamMin X).card := by
  have hsub : (univ : Finset σ) ×ˢ univ.filter (fun b => E b ≤ X) ⊆ moRankedSet β lam E lamMin X := by
    intro x hx
    have hEx : E x.2 ≤ X := by simpa using hx
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    unfold moInitial
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    have hexp : Real.exp (-β * X) ≤ Real.exp (-β * E x.2) := Real.exp_le_exp.2 (by nlinarith)
    exact mul_le_mul (hlam _) hexp (Real.exp_pos _).le (hlamMin.trans (hlam _))
  have := card_le_card hsub
  rw [card_product, card_univ] at this
  unfold moBathCount
  exact_mod_cast this

/-- Probability-ranked counting floor (the paper's route): the final excited population is at
least `λ_min e^{-βX}/Z_B · (|Q_X| - g N(X + ξ))` with `ξ = J + T ln(λ_max/λ_min) + w`, `T = 1/β`. -/
theorem mo_ranked_excited_population_floor [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) (P : Matrix (σ × ι) (σ × ι) ℝ)
    {β J w X lamMin lamMax : ℝ}
    (hβ : 0 < β) (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hlamMax : ∀ s, lam s ≤ lamMax)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, ∑ x, P y x = 1) (hcol : ∀ x, ∑ y, P y x = 1)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, P y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w) :
    lamMin * Real.exp (-β * X) / moBathPartition β E *
        (((moRankedSet β lam E lamMin X).card : ℝ) -
          (G.card : ℝ) * moBathCount E (X + (J + Real.log (lamMax / lamMin) / β) + w)) ≤
      moFinalExcited β lam E G P := by
  have hZ := moBathPartition_pos β E
  set Q := moRankedSet β lam E lamMin X with hQ
  set ξX := X + (J + Real.log (lamMax / lamMin) / β) + w with hξX
  let Gs : Finset (σ × ι) := G ×ˢ univ.filter (fun b => E b ≤ ξX)
  have hinit : ∀ x, 0 ≤ moInitial β lam E x := fun x =>
    mul_nonneg (hlamMin.le.trans (hlam _)) (div_nonneg (Real.exp_pos _).le hZ.le)
  let p' : σ × ι → ℝ := fun x => if x ∈ Q then moInitial β lam E x else 0
  have hp' : ∀ x, 0 ≤ p' x := by
    intro x
    simp only [p']
    split_ifs
    exacts [hinit x, le_rfl]
  have hp'le : ∀ x, p' x ≤ moInitial β lam E x := by
    intro x
    simp only [p']
    split_ifs
    exacts [le_rfl, hinit x]
  have hm : 0 ≤ lamMin * Real.exp (-β * X) / moBathPartition β E := by positivity
  have hc : ∀ i ∈ Q, ∑ j, P j i = 1 := fun i _ => hcol i
  have hr : ∀ j ∈ Gs, ∑ i ∈ Q, P j i ≤ 1 := fun j _ =>
    (hrow j) ▸ Finset.sum_le_sum_of_subset_of_nonneg (subset_univ Q) (fun i _ _ => hn j i)
  have hs : ∀ i ∈ Q, lamMin * Real.exp (-β * X) / moBathPartition β E ≤ p' i := by
    intro i hi
    simp only [p', hi, ite_true]
    exact (mem_filter.1 hi).2
  have hfloor := cooling_support_population_floor Q Gs P p' hn hp' hc hr hm hs
  have hcardG : (Gs.card : ℝ) = G.card * moBathCount E ξX := by
    simp [Gs, Finset.card_product, moBathCount]
  rw [hcardG] at hfloor
  refine hfloor.trans ?_
  have hvanish : ∀ j ∈ Gsᶜ, j.1 ∈ G → ∑ i, p' i * P j i = 0 := by
    intro j hj hjG
    apply Finset.sum_eq_zero
    intro i _
    by_cases hiQ : i ∈ Q
    · have hzero : P j i = 0 := by
        by_contra hne
        have hW := hWork j i hne
        have hEi := mo_ranked_bath_energy_le hβ hlamMin hlam hlamMax hiQ
        have hjE : ¬ E j.2 ≤ ξX := by
          intro h
          exact (mem_compl.1 hj) (mem_product.2 ⟨hjG, by simp [h]⟩)
        unfold moJointEnergy at hW
        rw [hGround _ hjG] at hW
        have := hTop i.1
        exact hjE (by rw [hξX]; linarith)
      simp [hzero]
    · simp [p', hiQ]
  calc ∑ j ∈ Gsᶜ, ∑ i, p' i * P j i
      = ∑ j ∈ Gsᶜ.filter (fun j : σ × ι => j.1 ∉ G), ∑ i, p' i * P j i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        split_ifs with h
        · exact hvanish j hj h
        · rfl
    _ ≤ ∑ j ∈ univ.filter (fun j : σ × ι => j.1 ∉ G), ∑ i, p' i * P j i :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
          (fun j _ _ => Finset.sum_nonneg fun i _ => mul_nonneg (hp' i) (hn j i))
    _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hp'le i) (hn j i)

/-- The round-2 counting floor with the paper's shift: `moExcitedFloor` with `J` replaced by
`J + T ln(λ_max/λ_min)`, i.e. `λ_min e^{-βX}/Z_B · (d N(X) - g N(X + ξ))`. -/
theorem mo_ranked_excited_floor [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) (P : Matrix (σ × ι) (σ × ι) ℝ)
    {β J w X lamMin lamMax : ℝ}
    (hβ : 0 < β) (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hlamMax : ∀ s, lam s ≤ lamMax)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, ∑ x, P y x = 1) (hcol : ∀ x, ∑ y, P y x = 1)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, P y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w) :
    moExcitedFloor β E G lamMin (J + Real.log (lamMax / lamMin) / β) w X ≤
      moFinalExcited β lam E G P := by
  have hZ := moBathPartition_pos β E
  refine le_trans ?_ (mo_ranked_excited_population_floor ε E lam G P hβ hlamMin hlam hlamMax
    hn hrow hcol hGround hTop hWork (X := X))
  unfold moExcitedFloor
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (mo_ranked_card_ge hβ.le hlamMin.le hlam) _)
    (by positivity)

end Ranked

section SqrtBath

/-- Square-root-entropy bath: levels `k = 0, …, n` at energies `(ln k)²/(α² V)`. -/
noncomputable def moSqrtBathEnergy (α V : ℝ) (n : ℕ) : Fin (n + 1) → ℝ :=
  fun k => Real.log ((k : ℕ) : ℝ) ^ 2 / (α ^ 2 * V)

/-- For `ν = 1/2`: `S(E) = α √V √E`. -/
theorem mo_sqrt_entropy_eq (α V E : ℝ) :
    moPowerEntropy α V (1 / 2) E = α * Real.sqrt V * Real.sqrt E := by
  unfold moPowerEntropy
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- `(ln k)²/(α² V) ≤ E ⟺ k ≤ e^{S(E)}` for `E ≥ 0`. -/
theorem mo_sqrt_level_le_iff {α V E : ℝ} (hα : 0 < α) (hV : 0 < V) (hE : 0 ≤ E) (k : ℕ) :
    Real.log (k : ℝ) ^ 2 / (α ^ 2 * V) ≤ E ↔ (k : ℝ) ≤ Real.exp (moPowerEntropy α V (1 / 2) E) := by
  rw [div_le_iff₀ (by positivity)]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, Real.log_zero]
    exact iff_of_true (by rw [zero_pow two_ne_zero]; positivity) (Real.exp_pos _).le
  · have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    rw [← Real.log_le_iff_le_exp hkpos]
    have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
    have hS : 0 ≤ moPowerEntropy α V (1 / 2) E := by rw [mo_sqrt_entropy_eq]; positivity
    have hS2 : moPowerEntropy α V (1 / 2) E ^ 2 = E * (α ^ 2 * V) := by
      rw [mo_sqrt_entropy_eq, mul_pow, mul_pow, Real.sq_sqrt hV.le, Real.sq_sqrt hE]
      ring
    rw [← hS2]
    exact sq_le_sq₀ hlog hS

/-- The bridge `hUp` with `κ = 2`: `N(E) ≤ 2 e^{S(E)}` for every `E ≥ 0`. -/
theorem mo_sqrt_bath_count_le {α V E : ℝ} (hα : 0 < α) (hV : 0 < V) (hE : 0 ≤ E) (n : ℕ) :
    (moBathCount (moSqrtBathEnergy α V n) E : ℝ) ≤
      2 * Real.exp (moPowerEntropy α V (1 / 2) E) := by
  set x := Real.exp (moPowerEntropy α V (1 / 2) E) with hx
  have hx1 : 1 ≤ x := by
    rw [hx]; exact Real.one_le_exp (by rw [mo_sqrt_entropy_eq]; positivity)
  have hcard : moBathCount (moSqrtBathEnergy α V n) E ≤ ⌊x⌋₊ + 1 := by
    unfold moBathCount
    have := card_le_card_of_injOn (s := univ.filter fun k : Fin (n + 1) =>
        moSqrtBathEnergy α V n k ≤ E) (t := range (⌊x⌋₊ + 1)) (fun k => (k : ℕ))
      (by
        intro k hk
        have hk' := (mo_sqrt_level_le_iff hα hV hE (k : ℕ)).1 (mem_filter.1 hk).2
        simp only [coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Nat.le_floor hk'))
      (Fin.val_injective.injOn)
    simpa using this
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have : (moBathCount (moSqrtBathEnergy α V n) E : ℝ) ≤ ⌊x⌋₊ + 1 := by exact_mod_cast hcard
  linarith

/-- The bridge `hLow`: `e^{S(E)} ≤ N(E)` whenever `e^{S(E)} < n + 1`. -/
theorem mo_sqrt_bath_count_ge {α V E : ℝ} (hα : 0 < α) (hV : 0 < V) (hE : 0 ≤ E) {n : ℕ}
    (hn : Real.exp (moPowerEntropy α V (1 / 2) E) < n + 1) :
    Real.exp (moPowerEntropy α V (1 / 2) E) ≤ moBathCount (moSqrtBathEnergy α V n) E := by
  set x := Real.exp (moPowerEntropy α V (1 / 2) E) with hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hfn : ⌊x⌋₊ ≤ n := Nat.lt_succ_iff.1 ((Nat.floor_lt hx0).2 (by exact_mod_cast hn))
  have hcard : ⌊x⌋₊ + 1 ≤ moBathCount (moSqrtBathEnergy α V n) E := by
    unfold moBathCount
    have := card_le_card_of_injOn (s := range (⌊x⌋₊ + 1)) (t := univ.filter fun k : Fin (n + 1) =>
        moSqrtBathEnergy α V n k ≤ E) (fun m => (⟨min m n, by omega⟩ : Fin (n + 1)))
      (by
        intro m hm
        have hm' : m ≤ ⌊x⌋₊ := Nat.lt_succ_iff.1 (by simpa using hm)
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        show Real.log ((min m n : ℕ) : ℝ) ^ 2 / (α ^ 2 * V) ≤ E
        rw [min_eq_left (hm'.trans hfn), mo_sqrt_level_le_iff hα hV hE]
        exact (Nat.cast_le.2 hm').trans (Nat.floor_le hx0))
      (by
        intro a ha b hb hab
        have ha' : a ≤ n := (Nat.lt_succ_iff.1 (by simpa using ha)).trans hfn
        have hb' : b ≤ n := (Nat.lt_succ_iff.1 (by simpa using hb)).trans hfn
        have := congrArg Fin.val hab
        simp only [min_eq_left ha', min_eq_left hb'] at this
        exact this)
    simpa using this
  have : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ moBathCount (moSqrtBathEnergy α V n) E := by exact_mod_cast hcard
  push_cast at this
  linarith [Nat.lt_floor_add_one x]

/-- `∑_{i<n} 1/(i+1)² ≤ 2 - 1/n` (with `1/0 = 0`). -/
theorem mo_inv_sq_sum_le (n : ℕ) :
    ∑ i ∈ range n, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
        rw [div_sub_div _ _ hn'.ne' (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      push_cast
      linarith

/-- `log Z_B ≤ (α²/β) V + log 3` for the square-root bath, for any number of levels. -/
theorem mo_sqrt_bath_log_partition_le {α V β : ℝ} (hα : 0 < α) (hV : 0 < V) (hβ : 0 < β)
    (n : ℕ) :
    Real.log (moBathPartition β (moSqrtBathEnergy α V n)) ≤ α ^ 2 / β * V + Real.log 3 := by
  set c := α ^ 2 / β * V with hc
  have hc0 : 0 ≤ c := by positivity
  let f : ℕ → ℝ := fun m => Real.exp (-β * (Real.log (m : ℝ) ^ 2 / (α ^ 2 * V)))
  have hterm : ∀ i : ℕ, f (i + 1) ≤ Real.exp c * (1 / ((i : ℝ) + 1) ^ 2) := by
    intro i
    have hk : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    set s := Real.log ((i : ℝ) + 1)
    have hsq : c - 2 * s - (-β * (s ^ 2 / (α ^ 2 * V))) =
        (α ^ 2 * V - s * β) ^ 2 / (α ^ 2 * V * β) := by
      rw [hc]; field_simp; ring
    have hle : -β * (s ^ 2 / (α ^ 2 * V)) ≤ c - 2 * s := by
      have : 0 ≤ (α ^ 2 * V - s * β) ^ 2 / (α ^ 2 * V * β) := by positivity
      linarith
    have h2s : Real.exp (2 * s) = ((i : ℝ) + 1) ^ 2 := by
      rw [show 2 * s = Real.log (((i : ℝ) + 1) ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    show Real.exp (-β * (Real.log ((i + 1 : ℕ) : ℝ) ^ 2 / (α ^ 2 * V))) ≤ _
    push_cast
    calc _ ≤ Real.exp (c - 2 * s) := Real.exp_le_exp.2 hle
      _ = _ := by rw [Real.exp_sub, h2s, div_eq_mul_one_div]
  have hZ : moBathPartition β (moSqrtBathEnergy α V n) ≤ 3 * Real.exp c := by
    unfold moBathPartition moSqrtBathEnergy
    rw [Fin.sum_univ_eq_sum_range f (n + 1), sum_range_succ']
    have h0 : f 0 = 1 := by simp [f]
    have hsum : ∑ i ∈ range n, f (i + 1) ≤ Real.exp c * 2 := by
      calc _ ≤ ∑ i ∈ range n, Real.exp c * (1 / ((i : ℝ) + 1) ^ 2) := sum_le_sum fun i _ => hterm i
        _ = Real.exp c * ∑ i ∈ range n, 1 / ((i : ℝ) + 1) ^ 2 := by rw [mul_sum]
        _ ≤ Real.exp c * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have := mo_inv_sq_sum_le n
          have : 0 ≤ 1 / (n : ℝ) := by positivity
          linarith
    have h1 : 1 ≤ Real.exp c := Real.one_le_exp hc0
    rw [h0]
    linarith
  have hZpos : 0 < moBathPartition β (moSqrtBathEnergy α V n) := moBathPartition_pos β _
  calc _ ≤ Real.log (3 * Real.exp c) := Real.log_le_log hZpos hZ
    _ = c + Real.log 3 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring

/-- At the round-3 threshold, `S(E₀) = α² δ V/(2ℓ)` for `ν = 1/2`. -/
theorem mo_sqrt_threshold_entropy {α V δ ℓ : ℝ} (hα : 0 < α) (hV : 0 < V) (hδ : 0 < δ)
    (hℓ : 0 < ℓ) :
    moPowerEntropy α V (1 / 2) (moPowerThreshold α V (1 / 2) δ ℓ) = α * V * (α * (1 / 2) * δ / ℓ) := by
  have hy : 0 < α * (1 / 2) * δ / ℓ := by positivity
  unfold moPowerThreshold
  rw [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num, Real.rpow_two, mo_sqrt_entropy_eq,
    Real.sqrt_mul hV.le, Real.sqrt_sq hy.le, mul_assoc α, ← mul_assoc (Real.sqrt V),
    Real.mul_self_sqrt hV.le]
  ring

/-- A volume-indexed family meeting all three bath hypotheses of rounds 3–4: with
`n = ⌊e^{V²}⌋₊`, for every `V ≥ 1` and shift `δ > 0` with `α² δ/(2ℓ) ≤ V`, the bridge bounds at the
threshold `E₀ = moPowerThreshold α V (1/2) δ ℓ` (`κ = 2`) and `log Z_B ≤ (α²/β + log 3) V` hold. -/
theorem mo_sqrt_bath_family {α β V δ ℓ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hV : 1 ≤ V)
    (hδ : 0 < δ) (hℓ : 0 < ℓ) (hδV : α ^ 2 * δ / (2 * ℓ) ≤ V) :
    Real.exp (moPowerEntropy α V (1 / 2) (moPowerThreshold α V (1 / 2) δ ℓ)) ≤
        moBathCount (moSqrtBathEnergy α V ⌊Real.exp (V ^ 2)⌋₊) (moPowerThreshold α V (1 / 2) δ ℓ) ∧
      (moBathCount (moSqrtBathEnergy α V ⌊Real.exp (V ^ 2)⌋₊)
          (moPowerThreshold α V (1 / 2) δ ℓ + δ) : ℝ) ≤
        2 * Real.exp (moPowerEntropy α V (1 / 2) (moPowerThreshold α V (1 / 2) δ ℓ + δ)) ∧
      Real.log (moBathPartition β (moSqrtBathEnergy α V ⌊Real.exp (V ^ 2)⌋₊)) ≤
        (α ^ 2 / β + Real.log 3) * V := by
  have hV0 : 0 < V := by linarith
  have hE₀ : 0 ≤ moPowerThreshold α V (1 / 2) δ ℓ := by
    unfold moPowerThreshold
    have : 0 < α * (1 / 2) * δ / ℓ := by positivity
    positivity
  refine ⟨mo_sqrt_bath_count_ge hα hV0 hE₀ ?_, mo_sqrt_bath_count_le hα hV0 (by linarith) _, ?_⟩
  · rw [mo_sqrt_threshold_entropy hα hV0 hδ hℓ]
    have hle : α * V * (α * (1 / 2) * δ / ℓ) ≤ V ^ 2 := by
      have : α * (1 / 2) * δ / ℓ * α = α ^ 2 * δ / (2 * ℓ) := by field_simp
      nlinarith
    exact (Real.exp_le_exp.2 hle).trans_lt (Nat.lt_floor_add_one _)
  · have h := mo_sqrt_bath_log_partition_le hα hV0 hβ ⌊Real.exp (V ^ 2)⌋₊
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    nlinarith

end SqrtBath

end Coelestis.Thermodynamics
