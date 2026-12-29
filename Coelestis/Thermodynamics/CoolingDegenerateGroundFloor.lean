import Coelestis.Thermodynamics.CoolingSupportCapacity

/-!
# TH-35 · Final-temperature floor for a d-level target with a degenerate ground space

A finite-bath counting version of the Masanes–Oppenheim bound on the final temperature
(Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; the error floor of their Result 2 and
the conversion of their Result 4).

Setting.
* System: a finite type `σ` of `d = card σ` energy levels `ε s`, with ground set `G`
  (`g = card G ≥ 1`, `ε = 0` on `G`), gap `Δ` (`ε s ≥ Δ` off `G`) and top energy `J` (`ε ≤ J`).
* Bath: a finite type `ι` of levels with energies `E b`, initially Gibbs at inverse temperature
  `β ≥ 0`; `N(X)` (`moBathCount`) is the number of bath levels with energy at most `X`.
* Initial state: product of system populations `lam` (each at least `lamMin ≥ 0`) and the bath
  Gibbs state, diagonal in the energy basis.
* Protocol: a doubly stochastic matrix `P` on system × bath levels (this contains the diagonal
  action `|U_{yx}|²` of every unitary); along every allowed transition the system–bath energy
  rises by at most `w` (the energy drawn from the work reservoir, at most `w_max`).

Results.
* `mo_excited_population_floor`: the final system population outside `G` is at least
  `lamMin · e^{-βX} / Z_B · (d · N(X) - g · N(X + J + w))`, for every threshold `X`.
* `mo_gibbs_excited_le`: a Gibbs state of the system at `T > 0` has population outside `G` at most
  `(d/g) e^{-Δ/T}`.
* `mo_temperature_of_excited_floor`: a positive floor `L` on that Gibbs population gives
  `T ≥ Δ / log(d/(g L))`.
* `mo_final_temperature_lower_bound`: the two combined, the final-temperature floor.
* `mo_uniform_temperature_floor`: with a fixed finite bath and `lamMin > 0`, a target with an
  excited level, there is one `T₀ > 0` below which no protocol can bring the system to a Gibbs
  state, whatever the work cap `w`.

Proof sketch. The bath-energy-ranked set `Q = σ × {E ≤ X}` carries `d N(X)` joint levels, each of
initial weight at least `lamMin e^{-βX}/Z_B`. By the work cap, a level of `Q` can enter the
ground space only at bath energy `≤ X + J + w`, i.e. into at most `g N(X + J + w)` slots, each of
capacity one (row sums). The TH-39 capacity lemma `cooling_support_population_floor` then gives
the floor.

Differences from the paper: we rank by bath energy, not by joint probability, so the shift is
`J + w` rather than `ξ = J + T ln(λ_max/λ_min) + w_max`; the bath is finite and its counting
function is used directly. Not covered: the thermodynamic-limit form with `f_mic`, `f_can` and
the entropy family `S(E) = α V^{1-ν} E^ν` (Eqs. (7)–(10)), the time law of Eq. (14), coherent
initial states, and general CPTP protocols. Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset
namespace Coelestis.Thermodynamics

section MasanesOppenheim

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- Joint system–bath energy `ε s + E b`. -/
def moJointEnergy (ε : σ → ℝ) (E : ι → ℝ) (x : σ × ι) : ℝ := ε x.1 + E x.2

/-- Number of bath levels with energy at most `X`. -/
noncomputable def moBathCount (E : ι → ℝ) (X : ℝ) : ℕ := (univ.filter fun b => E b ≤ X).card

/-- Bath partition function at inverse temperature `β`. -/
noncomputable def moBathPartition (β : ℝ) (E : ι → ℝ) : ℝ := ∑ b, Real.exp (-β * E b)

/-- Initial product populations: system populations `lam` times the bath Gibbs weights. -/
noncomputable def moInitial (β : ℝ) (lam : σ → ℝ) (E : ι → ℝ) (x : σ × ι) : ℝ :=
  lam x.1 * (Real.exp (-β * E x.2) / moBathPartition β E)

/-- Final system population outside the ground set `G` after the transition `P`. -/
noncomputable def moFinalExcited (β : ℝ) (lam : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    (P : Matrix (σ × ι) (σ × ι) ℝ) : ℝ :=
  ∑ y ∈ univ.filter (fun y : σ × ι => y.1 ∉ G), ∑ x, moInitial β lam E x * P y x

/-- The counting floor `lamMin · e^{-βX} / Z_B · (d N(X) - g N(X + J + w))`. -/
noncomputable def moExcitedFloor (β : ℝ) (E : ι → ℝ) (G : Finset σ) (lamMin J w X : ℝ) : ℝ :=
  lamMin * Real.exp (-β * X) / moBathPartition β E *
    ((Fintype.card σ : ℝ) * moBathCount E X - (G.card : ℝ) * moBathCount E (X + J + w))

/-- Population outside `G` of the system Gibbs state at temperature `T`. -/
noncomputable def moGibbsExcited (ε : σ → ℝ) (G : Finset σ) (T : ℝ) : ℝ :=
  (∑ s ∈ univ.filter (fun s => s ∉ G), Real.exp (-ε s / T)) / ∑ s, Real.exp (-ε s / T)

omit [DecidableEq ι] in
theorem moBathPartition_pos [Nonempty ι] (β : ℝ) (E : ι → ℝ) : 0 < moBathPartition β E :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- Counting floor on the final excited population (finite version of Result 2). -/
theorem mo_excited_population_floor [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) (P : Matrix (σ × ι) (σ × ι) ℝ)
    {β J w X lamMin : ℝ}
    (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, ∑ x, P y x = 1) (hcol : ∀ x, ∑ y, P y x = 1)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, P y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w) :
    moExcitedFloor β E G lamMin J w X ≤ moFinalExcited β lam E G P := by
  have hZ := moBathPartition_pos β E
  let S : Finset (σ × ι) := univ ×ˢ univ.filter (fun b => E b ≤ X)
  let Gs : Finset (σ × ι) := G ×ˢ univ.filter (fun b => E b ≤ X + J + w)
  have hmemS : ∀ i, i ∈ S ↔ E i.2 ≤ X := fun i => by simp [S]
  have hinit : ∀ x, 0 ≤ moInitial β lam E x := fun x =>
    mul_nonneg (hlamMin.trans (hlam _)) (div_nonneg (Real.exp_pos _).le hZ.le)
  let p' : σ × ι → ℝ := fun x => if x ∈ S then moInitial β lam E x else 0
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
  have hm : 0 ≤ lamMin * Real.exp (-β * X) / moBathPartition β E :=
    div_nonneg (mul_nonneg hlamMin (Real.exp_pos _).le) hZ.le
  have hc : ∀ i ∈ S, ∑ j, P j i = 1 := fun i _ => hcol i
  have hr : ∀ j ∈ Gs, ∑ i ∈ S, P j i ≤ 1 := fun j _ =>
    (hrow j) ▸ Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hn j i)
  have hs : ∀ i ∈ S, lamMin * Real.exp (-β * X) / moBathPartition β E ≤ p' i := by
    intro i hi
    simp only [p', hi, ite_true, moInitial]
    have hEi : E i.2 ≤ X := (hmemS i).1 hi
    have hexp : Real.exp (-β * X) ≤ Real.exp (-β * E i.2) :=
      Real.exp_le_exp.2 (by nlinarith)
    rw [mul_div_assoc]
    exact mul_le_mul (hlam _) (div_le_div_of_nonneg_right hexp hZ.le)
      (div_nonneg (Real.exp_pos _).le hZ.le) (hlamMin.trans (hlam _))
  have hfloor := cooling_support_population_floor S Gs P p' hn hp' hc hr hm hs
  have hcardS : (S.card : ℝ) = Fintype.card σ * moBathCount E X := by
    simp [S, Finset.card_product, moBathCount]
  have hcardG : (Gs.card : ℝ) = G.card * moBathCount E (X + J + w) := by
    simp [Gs, Finset.card_product, moBathCount]
  rw [hcardS, hcardG] at hfloor
  refine hfloor.trans ?_
  have hvanish : ∀ j ∈ Gsᶜ, j.1 ∈ G → ∑ i, p' i * P j i = 0 := by
    intro j hj hjG
    apply Finset.sum_eq_zero
    intro i _
    by_cases hiS : i ∈ S
    · have hzero : P j i = 0 := by
        by_contra hne
        have hW := hWork j i hne
        have hEi : E i.2 ≤ X := (hmemS i).1 hiS
        have hjE : ¬ E j.2 ≤ X + J + w := by
          intro h
          exact (mem_compl.1 hj) (mem_product.2 ⟨hjG, by simp [h]⟩)
        unfold moJointEnergy at hW
        rw [hGround _ hjG] at hW
        have := hTop i.1
        exact hjE (by linarith)
      simp [hzero]
    · simp [p', hiS]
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

/-- A Gibbs state at `T > 0` has population at most `(d/g) e^{-Δ/T}` outside its ground set. -/
theorem mo_gibbs_excited_le (ε : σ → ℝ) (G : Finset σ) {Δ T : ℝ} (hT : 0 < T)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s) :
    moGibbsExcited ε G T ≤ (Fintype.card σ : ℝ) / G.card * Real.exp (-Δ / T) := by
  have hg : (0 : ℝ) < G.card := by exact_mod_cast hGne.card_pos
  have hnum : ∑ s ∈ univ.filter (fun s => s ∉ G), Real.exp (-ε s / T) ≤
      (Fintype.card σ : ℝ) * Real.exp (-Δ / T) := by
    calc
      _ ≤ ∑ _s ∈ univ.filter (fun s => s ∉ G), Real.exp (-Δ / T) := by
        refine Finset.sum_le_sum fun s hs => Real.exp_le_exp.2 ?_
        have hsG : s ∉ G := (mem_filter.1 hs).2
        rw [neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right (hGap s hsG) hT.le)
      _ = ((univ.filter (fun s => s ∉ G)).card : ℝ) * Real.exp (-Δ / T) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _)
        (Real.exp_pos _).le
  have hden : (G.card : ℝ) ≤ ∑ s, Real.exp (-ε s / T) := by
    calc
      (G.card : ℝ) = ∑ s ∈ G, Real.exp (-ε s / T) := by
        rw [Finset.sum_congr rfl fun s hs => by rw [hGround s hs, neg_zero, zero_div,
          Real.exp_zero]]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ G)
        (fun s _ _ => (Real.exp_pos _).le)
  unfold moGibbsExcited
  calc
    _ ≤ (Fintype.card σ : ℝ) * Real.exp (-Δ / T) / ∑ s, Real.exp (-ε s / T) :=
      div_le_div_of_nonneg_right hnum (hg.trans_le hden).le
    _ ≤ (Fintype.card σ : ℝ) * Real.exp (-Δ / T) / G.card :=
      div_le_div_of_nonneg_left (by positivity) hg hden
    _ = _ := by rw [div_mul_eq_mul_div]

/-- Result 4 form: a positive floor `L` on the Gibbs excited population at `T` gives
`T ≥ Δ / log(d/(g L))`, with a positive logarithm. -/
theorem mo_temperature_of_excited_floor (ε : σ → ℝ) (G : Finset σ) {Δ T L : ℝ}
    (hΔ : 0 < Δ) (hT : 0 < T) (hGne : G.Nonempty)
    (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hL : 0 < L) (hLe : L ≤ moGibbsExcited ε G T) :
    0 < Real.log ((Fintype.card σ : ℝ) / (G.card * L)) ∧
      Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * L)) ≤ T := by
  have hg : (0 : ℝ) < G.card := by exact_mod_cast hGne.card_pos
  have hup := hLe.trans (mo_gibbs_excited_le ε G hT hGne hGround hGap)
  have hexp : Real.exp (Δ / T) ≤ (Fintype.card σ : ℝ) / (G.card * L) := by
    rw [le_div_iff₀ (mul_pos hg hL)]
    have h1 : L * Real.exp (Δ / T) ≤ (Fintype.card σ : ℝ) / G.card := by
      calc
        L * Real.exp (Δ / T)
            ≤ (Fintype.card σ : ℝ) / G.card * Real.exp (-Δ / T) * Real.exp (Δ / T) :=
          mul_le_mul_of_nonneg_right hup (Real.exp_pos _).le
        _ = (Fintype.card σ : ℝ) / G.card := by
          rw [mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, mul_one]
    rw [le_div_iff₀ hg] at h1
    linarith
  have hDT : 0 < Δ / T := div_pos hΔ hT
  have hlog : Δ / T ≤ Real.log ((Fintype.card σ : ℝ) / (G.card * L)) := by
    have := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  have hlogpos := hDT.trans_le hlog
  refine ⟨hlogpos, ?_⟩
  rw [div_le_iff₀ hlogpos]
  rw [div_le_iff₀ hT] at hlog
  linarith

/-- Final-temperature floor: if the protocol leaves the system with the Gibbs ground-space
population at `T'`, then `T' ≥ Δ / log(d/(g L))` for the counting floor `L` of
`mo_excited_population_floor`, whenever `L > 0`. -/
theorem mo_final_temperature_lower_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) (P : Matrix (σ × ι) (σ × ι) ℝ)
    {β Δ J w X lamMin T' : ℝ}
    (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 ≤ lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, ∑ x, P y x = 1) (hcol : ∀ x, ∑ y, P y x = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, P y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w)
    (hFinal : moFinalExcited β lam E G P = moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloor β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloor β E G lamMin J w X)) ≤ T' :=
  (mo_temperature_of_excited_floor ε G hΔ hT' hGne hGround hGap hL
    ((mo_excited_population_floor ε E lam G P hβ hlamMin hlam hn hrow hcol hGround hTop
      hWork).trans hFinal.le)).2

/-- With a fixed finite bath and initial populations bounded below by `lamMin > 0`, a target
with an excited level has a positive temperature floor `T₀` that holds for every doubly
stochastic protocol and every work cap `w`. -/
theorem mo_uniform_temperature_floor [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) {β Δ J lamMin : ℝ}
    (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hGne : G.Nonempty) (hExc : ∃ s, s ∉ G) (hGround : ∀ s ∈ G, ε s = 0)
    (hGap : ∀ s ∉ G, Δ ≤ ε s) (hTop : ∀ s, ε s ≤ J) :
    ∃ T₀ > 0, ∀ (P : Matrix (σ × ι) (σ × ι) ℝ) (w T' : ℝ), 0 < T' →
      (∀ y x, 0 ≤ P y x) → (∀ y, ∑ x, P y x = 1) → (∀ x, ∑ y, P y x = 1) →
      (∀ y x, P y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w) →
      moFinalExcited β lam E G P = moGibbsExcited ε G T' → T₀ ≤ T' := by
  have hZ := moBathPartition_pos β E
  let X₀ : ℝ := univ.sup' univ_nonempty E
  have hX₀ : ∀ b, E b ≤ X₀ := fun b => le_sup' E (mem_univ b)
  let L₀ : ℝ := lamMin * Real.exp (-β * X₀) / moBathPartition β E *
    (((Fintype.card σ : ℝ) - G.card) * Fintype.card ι)
  have hgd : (G.card : ℝ) < Fintype.card σ := by
    obtain ⟨s, hs⟩ := hExc
    have hlt := Finset.card_lt_card ((Finset.ssubset_univ_iff (s := G)).2 fun h => hs (by rw [h]; exact mem_univ s))
    rw [Finset.card_univ] at hlt
    exact_mod_cast hlt
  have hL₀ : 0 < L₀ := by
    have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have : 0 < (Fintype.card σ : ℝ) - G.card := by linarith
    positivity
  have hfloor : ∀ w, L₀ ≤ moExcitedFloor β E G lamMin J w X₀ := by
    intro w
    have hN : (moBathCount E X₀ : ℝ) = Fintype.card ι := by
      simp [moBathCount, Finset.filter_true_of_mem fun b _ => hX₀ b]
    have hN' : (moBathCount E (X₀ + J + w) : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast card_filter_le _ _
    unfold moExcitedFloor
    refine mul_le_mul_of_nonneg_left ?_
      (div_nonneg (mul_nonneg hlamMin.le (Real.exp_pos _).le) hZ.le)
    rw [hN]
    have hg0 : (0 : ℝ) ≤ G.card := Nat.cast_nonneg _
    nlinarith
  by_cases hpos : 0 < Real.log ((Fintype.card σ : ℝ) / (G.card * L₀))
  · refine ⟨Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * L₀)), div_pos hΔ hpos, ?_⟩
    intro P w T' hT' hn hrow hcol hWork hFinal
    exact (mo_temperature_of_excited_floor ε G hΔ hT' hGne hGround hGap hL₀
      ((hfloor w).trans ((mo_excited_population_floor ε E lam G P hβ hlamMin.le hlam hn hrow
        hcol hGround hTop hWork).trans hFinal.le))).2
  · refine ⟨1, one_pos, ?_⟩
    intro P w T' hT' hn hrow hcol hWork hFinal
    exact absurd (mo_temperature_of_excited_floor ε G hΔ hT' hGne hGround hGap hL₀
      ((hfloor w).trans ((mo_excited_population_floor ε E lam G P hβ hlamMin.le hlam hn hrow
        hcol hGround hTop hWork).trans hFinal.le))).1 hpos

end MasanesOppenheim

end Coelestis.Thermodynamics
