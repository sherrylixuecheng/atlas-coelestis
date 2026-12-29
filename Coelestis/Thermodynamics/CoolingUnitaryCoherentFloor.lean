import Coelestis.Thermodynamics.CoolingSwapWitness

/-!
# TH-35 · Unitary protocols on coherent system states: reduction to the doubly stochastic floor

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4.
Locators use the continuous arXiv v4 numbering: the initial product state with the bath Gibbs
state, energy conservation and the work cap (arXiv v4 eqs. (4)–(5)), the counting floor
(Suppl. eq. (48)), the temperature conversion (Suppl. eq. (54)) and the time law
(arXiv v4 eq. (14), Suppl. eq. (60)).

Rounds 2–4 assumed a diagonal initial system state and a doubly stochastic transition matrix.
This module removes that restriction for unitary protocols.

**Setting.** System `σ` and bath `ι` are finite; states are complex matrices on `σ × ι`.
* Initial state `ρ_S ⊗ γ_B` (`ρS ⊗ₖ moBathGibbs β E`), `γ_B` the bath Gibbs state at `β` in the
  energy basis, `ρ_S` any system matrix (coherences allowed) with `λ_min • 1 ≤ ρ_S` in the
  Loewner order (`MatrixOrder`: `ρ_S - λ_min • 1` is positive semidefinite).
* Protocol: any `U ∈ unitaryGroup (σ × ι) ℂ` whose matrix elements connect only joint basis
  states whose system–bath energy rises by at most `w`: `U y x ≠ 0 → E(y) - E(x) ≤ w`
  (the round-2 work cap, one direction of arXiv v4 eq. (5)).
* Final excited population `Tr(P_exc U ρ U†)` (`moQuantumExcited`), `P_exc` the projector on
  system levels outside the ground set `G`.

**Results.**
* `mo_unitary_coherent_excited_ge`: `Tr(P_exc U ρ U†) ≥ λ_min · Tr(P_exc U (1 ⊗ γ_B) U†)`.
* `mo_unitary_identity_bath_eq`: `λ_min · Tr(P_exc U (1 ⊗ γ_B) U†)` is the round-2 expression
  `moFinalExcited` with constant populations `λ_min` and the matrix `|U_yx|²`.
* `mo_unitary_transition_stochastic`: `|U_yx|²` is doubly stochastic.
* `mo_unitary_excited_population_floor`: the round-2 counting floor holds for every unitary
  protocol and every coherent initial system state.
* `mo_unitary_final_temperature_lower_bound`: the round-2 temperature floor.
* `mo_unitary_reduction`: a final Gibbs population at `T'` gives a `T'' ∈ (0, T']` at which the
  diagonal problem (populations `λ_min`, matrix `|U_yx|²`) ends exactly Gibbs.
* `mo_unitary_power_entropy_eventual_time_bound`, `mo_unitary_radiation_eventual_time_bound`:
  the round-4 eventual time laws (general `ν`, and radiation `ν = D/(D+1)`) for unitary
  protocols on coherent initial states.

Proof sketch. `ρ_S ⊗ γ_B - λ_min (1 ⊗ γ_B) = (ρ_S - λ_min 1) ⊗ γ_B` is positive semidefinite
(Kronecker product), so is its unitary conjugate, whose diagonal is nonnegative. For the
diagonal `1 ⊗ γ_B`, `(U D U†)_yy = Σ_x |U_yx|² D_x`. The time laws need an exact Gibbs
population, so the intermediate value theorem on `T ↦ moGibbsExcited ε G T` yields `T'' ≤ T'`.

Not covered: CPTP maps whose Stinespring ancilla is not thermal. A pure ancilla state has
`λ_min = 0`; a zero-energy pure ancilla swapped with the system resets it to its ground state,
so no positive floor can hold for such maps. CPTP maps with an ancilla initially Gibbs at the
bath temperature are covered by enlarging the bath. Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix
namespace Coelestis.Thermodynamics

section UnitaryProtocol

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- Bath Gibbs state at inverse temperature `β`, diagonal in the energy basis. -/
noncomputable def moBathGibbs (β : ℝ) (E : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun b => ((Real.exp (-β * E b) / moBathPartition β E : ℝ) : ℂ)

/-- Projector `P_exc` onto system levels outside `G`, on the joint space. -/
def moExcitedProj (G : Finset σ) : Matrix (σ × ι) (σ × ι) ℂ :=
  Matrix.diagonal fun y => if y.1 ∈ G then 0 else 1

/-- Excited population `Tr(P_exc M)` of a joint state `M`. -/
noncomputable def moQuantumExcited (G : Finset σ) (M : Matrix (σ × ι) (σ × ι) ℂ) : ℝ :=
  (Matrix.trace (moExcitedProj G * M)).re

/-- Transition probabilities `|U_yx|²` of a joint matrix `U`. -/
noncomputable def moUnitaryTransition (U : Matrix (σ × ι) (σ × ι) ℂ) :
    Matrix (σ × ι) (σ × ι) ℝ :=
  fun y x => Complex.normSq (U y x)

theorem mo_quantum_excited_eq_sum (G : Finset σ) (M : Matrix (σ × ι) (σ × ι) ℂ) :
    moQuantumExcited G M = ∑ y ∈ univ.filter (fun y : σ × ι => y.1 ∉ G), (M y y).re := by
  unfold moQuantumExcited moExcitedProj
  rw [Matrix.trace, Complex.re_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul]
  by_cases h : y.1 ∈ G <;> simp [h]

theorem mo_quantum_excited_add (G : Finset σ) (M N : Matrix (σ × ι) (σ × ι) ℂ) :
    moQuantumExcited G (M + N) = moQuantumExcited G M + moQuantumExcited G N := by
  simp only [mo_quantum_excited_eq_sum, Matrix.add_apply, Complex.add_re, Finset.sum_add_distrib]

theorem mo_quantum_excited_smul (G : Finset σ) (r : ℝ) (M : Matrix (σ × ι) (σ × ι) ℂ) :
    moQuantumExcited G ((r : ℂ) • M) = r * moQuantumExcited G M := by
  simp only [mo_quantum_excited_eq_sum, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul,
    Finset.mul_sum]

/-- The excited population of a unitarily conjugated positive semidefinite matrix is `≥ 0`. -/
theorem mo_quantum_excited_conj_nonneg (G : Finset σ) {A : Matrix (σ × ι) (σ × ι) ℂ}
    (hA : A.PosSemidef) (U : Matrix (σ × ι) (σ × ι) ℂ) :
    0 ≤ moQuantumExcited G (U * A * Uᴴ) := by
  rw [mo_quantum_excited_eq_sum]
  refine Finset.sum_nonneg fun y _ => ?_
  have h := (hA.mul_mul_conjTranspose_same U).diag_nonneg (i := y)
  simpa using (Complex.le_def.1 h).1

theorem mo_bath_gibbs_posSemidef (β : ℝ) (E : ι → ℝ) : (moBathGibbs β E).PosSemidef := by
  unfold moBathGibbs
  refine Matrix.PosSemidef.diagonal fun b => ?_
  have : 0 ≤ Real.exp (-β * E b) / moBathPartition β E :=
    div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  exact Complex.zero_le_real.2 this

/-- Coherent initial states: `Tr(P_exc U ρ U†) ≥ λ_min · Tr(P_exc U (1 ⊗ γ_B) U†)` for every
joint matrix `U` whenever `λ_min • 1 ≤ ρ_S`. -/
theorem mo_unitary_coherent_excited_ge (β : ℝ) (E : ι → ℝ) (G : Finset σ)
    (ρS : Matrix σ σ ℂ) (U : Matrix (σ × ι) (σ × ι) ℂ) {lamMin : ℝ}
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS) :
    lamMin * moQuantumExcited G (U * ((1 : Matrix σ σ ℂ) ⊗ₖ moBathGibbs β E) * Uᴴ) ≤
      moQuantumExcited G (U * (ρS ⊗ₖ moBathGibbs β E) * Uᴴ) := by
  have hA : (ρS - (lamMin : ℂ) • (1 : Matrix σ σ ℂ)).PosSemidef := Matrix.le_iff.1 hLoewner
  have hsplit : U * (ρS ⊗ₖ moBathGibbs β E) * Uᴴ =
      U * ((ρS - (lamMin : ℂ) • (1 : Matrix σ σ ℂ)) ⊗ₖ moBathGibbs β E) * Uᴴ +
        (lamMin : ℂ) • (U * ((1 : Matrix σ σ ℂ) ⊗ₖ moBathGibbs β E) * Uᴴ) := by
    conv_lhs => rw [← sub_add_cancel ρS ((lamMin : ℂ) • (1 : Matrix σ σ ℂ))]
    rw [Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hsplit, mo_quantum_excited_add, mo_quantum_excited_smul]
  have := mo_quantum_excited_conj_nonneg G (hA.kronecker (mo_bath_gibbs_posSemidef β E)) U
  linarith

/-- Diagonal input: `λ_min · Tr(P_exc U (1 ⊗ γ_B) U†)` is the round-2 population with constant
system populations `λ_min` and the transition matrix `|U_yx|²`. -/
theorem mo_unitary_identity_bath_eq (β : ℝ) (E : ι → ℝ) (G : Finset σ)
    (U : Matrix (σ × ι) (σ × ι) ℂ) (lamMin : ℝ) :
    lamMin * moQuantumExcited G (U * ((1 : Matrix σ σ ℂ) ⊗ₖ moBathGibbs β E) * Uᴴ) =
      moFinalExcited β (fun _ => lamMin) E G (moUnitaryTransition U) := by
  have hdiag : (1 : Matrix σ σ ℂ) ⊗ₖ moBathGibbs β E = Matrix.diagonal fun x : σ × ι =>
      ((Real.exp (-β * E x.2) / moBathPartition β E : ℝ) : ℂ) := by
    rw [← Matrix.diagonal_one, moBathGibbs, Matrix.diagonal_kronecker_diagonal]
    simp
  rw [hdiag, mo_quantum_excited_eq_sum, Finset.mul_sum]
  unfold moFinalExcited
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have key : U y x * ((Real.exp (-β * E x.2) / moBathPartition β E : ℝ) : ℂ) * star (U y x) =
      ((Complex.normSq (U y x) * (Real.exp (-β * E x.2) / moBathPartition β E) : ℝ) : ℂ) := by
    rw [mul_right_comm, show U y x * star (U y x) = (Complex.normSq (U y x) : ℂ) from
      Complex.mul_conj _]
    push_cast
    ring
  rw [key, Complex.ofReal_re]
  simp only [moInitial, moUnitaryTransition]
  ring

/-- `|U_yx|²` of a unitary is doubly stochastic. -/
theorem mo_unitary_transition_stochastic {U : Matrix (σ × ι) (σ × ι) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (σ × ι) ℂ) :
    (∀ y x, 0 ≤ moUnitaryTransition U y x) ∧ (∀ y, ∑ x, moUnitaryTransition U y x = 1) ∧
      (∀ x, ∑ y, moUnitaryTransition U y x = 1) := by
  refine ⟨fun y x => Complex.normSq_nonneg _, fun y => ?_, fun x => ?_⟩
  · have h := congrArg Complex.re
      (congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hU) y) y)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at h
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [moUnitaryTransition]
    rw [Matrix.star_apply, show U y x * star (U y x) = (Complex.normSq (U y x) : ℂ) from
      Complex.mul_conj _, Complex.ofReal_re]
  · have h := congrArg Complex.re
      (congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 hU) x) x)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at h
    rw [← h]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [moUnitaryTransition]
    rw [Matrix.star_apply, show star (U y x) * U y x = (Complex.normSq (U y x) : ℂ) from
      Complex.normSq_eq_conj_mul_self.symm, Complex.ofReal_re]

omit [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] in
/-- The work cap on matrix elements of `U` is the round-2 work cap on `|U_yx|²`. -/
theorem mo_unitary_transition_work {ε : σ → ℝ} {E : ι → ℝ} {w : ℝ}
    {U : Matrix (σ × ι) (σ × ι) ℂ}
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w) :
    ∀ y x, moUnitaryTransition U y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w :=
  fun y x h => hWork y x fun h0 => h (by simp [moUnitaryTransition, h0])

/-- Round-2 counting floor for every unitary protocol and every coherent initial system state
`ρ_S ≥ λ_min • 1`. -/
theorem mo_unitary_excited_population_floor [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ) (U : Matrix (σ × ι) (σ × ι) ℂ)
    {β J w X lamMin : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hU : U ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w) :
    moExcitedFloor β E G lamMin J w X ≤
      moQuantumExcited G (U * (ρS ⊗ₖ moBathGibbs β E) * Uᴴ) := by
  obtain ⟨hn, hrow, hcol⟩ := mo_unitary_transition_stochastic hU
  have hfl := mo_excited_population_floor ε E (fun _ => lamMin) G (moUnitaryTransition U) (X := X)
    hβ hlamMin (fun _ => le_rfl) hn hrow hcol hGround hTop (mo_unitary_transition_work hWork)
  rw [← mo_unitary_identity_bath_eq] at hfl
  exact hfl.trans (mo_unitary_coherent_excited_ge β E G ρS U hLoewner)

/-- Round-2 final-temperature floor for unitary protocols on coherent initial states. -/
theorem mo_unitary_final_temperature_lower_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ) (U : Matrix (σ × ι) (σ × ι) ℂ)
    {β Δ J w X lamMin T' : ℝ} (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hU : U ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w)
    (hFinal : moQuantumExcited G (U * (ρS ⊗ₖ moBathGibbs β E) * Uᴴ) = moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloor β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloor β E G lamMin J w X)) ≤ T' :=
  (mo_temperature_of_excited_floor ε G hΔ hT' hGne hGround hGap hL
    ((mo_unitary_excited_population_floor ε E G ρS U hβ hlamMin hLoewner hU hGround hTop
      hWork).trans hFinal.le)).2

/-- The Gibbs excited population takes every value in `(0, moGibbsExcited ε G T']` at some
temperature in `(0, T']` (intermediate value theorem). -/
theorem mo_gibbs_excited_attains (ε : σ → ℝ) (G : Finset σ) {Δ T' c : ℝ} (hΔ : 0 < Δ)
    (hT' : 0 < T') (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0)
    (hGap : ∀ s ∉ G, Δ ≤ ε s) (hc : 0 < c) (hcle : c ≤ moGibbsExcited ε G T') :
    ∃ T'', 0 < T'' ∧ T'' ≤ T' ∧ moGibbsExcited ε G T'' = c := by
  have hg : (0 : ℝ) < G.card := by exact_mod_cast hGne.card_pos
  have hd : (0 : ℝ) < Fintype.card σ := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨hGne.choose⟩
  set K : ℝ := (Fintype.card σ : ℝ) / G.card / c with hKdef
  have hK : 0 < K := by positivity
  set a : ℝ := min (Δ / (|Real.log K| + 1)) T' with hadef
  have ha : 0 < a := lt_min (by positivity) hT'
  have haT : a ≤ T' := min_le_right _ _
  have hlow : moGibbsExcited ε G a ≤ c := by
    refine (mo_gibbs_excited_le ε G ha hGne hGround hGap).trans ?_
    have h1 : |Real.log K| + 1 ≤ Δ / a := by
      have : a ≤ Δ / (|Real.log K| + 1) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at this
      rw [le_div_iff₀ ha]
      linarith
    have h3 : K ≤ Real.exp (Δ / a) :=
      calc K = Real.exp (Real.log K) := (Real.exp_log hK).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith [le_abs_self (Real.log K)])
    rw [neg_div, Real.exp_neg]
    calc (Fintype.card σ : ℝ) / G.card * (Real.exp (Δ / a))⁻¹
        ≤ (Fintype.card σ : ℝ) / G.card * K⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hK h3) (by positivity)
      _ = c := by rw [hKdef]; field_simp
  have hne : (univ : Finset σ).Nonempty := ⟨hGne.choose, mem_univ _⟩
  have hcont : ContinuousOn (moGibbsExcited ε G) (Set.Icc a T') := by
    have hT0 : ∀ T ∈ Set.Icc a T', T ≠ 0 := fun T hT => (ha.trans_le hT.1).ne'
    have hexp : ∀ s, ContinuousOn (fun T : ℝ => Real.exp (-ε s / T)) (Set.Icc a T') := fun s =>
      Real.continuous_exp.comp_continuousOn (continuousOn_const.div continuousOn_id hT0)
    show ContinuousOn (fun T : ℝ => (∑ s ∈ univ.filter (fun s => s ∉ G), Real.exp (-ε s / T)) /
      ∑ s, Real.exp (-ε s / T)) _
    exact ContinuousOn.div (continuousOn_finsetSum _ fun s _ => hexp s)
      (continuousOn_finsetSum _ fun s _ => hexp s)
      fun T _ => (Finset.sum_pos (fun s _ => Real.exp_pos _) hne).ne'
  obtain ⟨T'', hmem, hval⟩ := intermediate_value_Icc haT hcont ⟨hlow, hcle⟩
  exact ⟨T'', ha.trans_le hmem.1, hmem.2, hval⟩

theorem mo_unitary_identity_bath_pos [Nonempty ι] (β : ℝ) (E : ι → ℝ) (G : Finset σ)
    {U : Matrix (σ × ι) (σ × ι) ℂ} (hU : U ∈ Matrix.unitaryGroup (σ × ι) ℂ) {lamMin : ℝ}
    (hlamMin : 0 < lamMin) (hExc : ∃ s, s ∉ G) :
    0 < moFinalExcited β (fun _ => lamMin) E G (moUnitaryTransition U) := by
  obtain ⟨hn, hrow, -⟩ := mo_unitary_transition_stochastic hU
  obtain ⟨s, hs⟩ := hExc
  let b : ι := Classical.arbitrary ι
  have hZ := moBathPartition_pos β E
  have hinit : ∀ x, 0 < moInitial β (fun _ : σ => lamMin) E x := fun x =>
    mul_pos hlamMin (div_pos (Real.exp_pos _) hZ)
  have hrowpos :
      0 < ∑ x, moInitial β (fun _ : σ => lamMin) E x * moUnitaryTransition U (s, b) x := by
    obtain ⟨x, hx⟩ : ∃ x, moUnitaryTransition U (s, b) x ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      have := hrow (s, b)
      simp [h] at this
    exact Finset.sum_pos' (fun x _ => mul_nonneg (hinit x).le (hn _ _))
      ⟨x, mem_univ _, mul_pos (hinit x) (lt_of_le_of_ne (hn _ _) (Ne.symm hx))⟩
  unfold moFinalExcited
  exact Finset.sum_pos' (fun y _ => Finset.sum_nonneg fun x _ => mul_nonneg (hinit x).le (hn _ _))
    ⟨(s, b), by simp [hs], hrowpos⟩

/-- Reduction to the diagonal problem: if a unitary protocol leaves a coherent initial state with
the Gibbs excited population at `T'`, then the diagonal problem with populations `λ_min` and the
doubly stochastic matrix `|U_yx|²` ends exactly Gibbs at some `T'' ∈ (0, T']`. -/
theorem mo_unitary_reduction [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    (ρS : Matrix σ σ ℂ) (U : Matrix (σ × ι) (σ × ι) ℂ) {β Δ lamMin T' : ℝ}
    (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hU : U ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hFinal : moQuantumExcited G (U * (ρS ⊗ₖ moBathGibbs β E) * Uᴴ) = moGibbsExcited ε G T') :
    ∃ T'', 0 < T'' ∧ T'' ≤ T' ∧
      moFinalExcited β (fun _ => lamMin) E G (moUnitaryTransition U) = moGibbsExcited ε G T'' := by
  have hle : moFinalExcited β (fun _ => lamMin) E G (moUnitaryTransition U) ≤
      moGibbsExcited ε G T' := by
    rw [← hFinal, ← mo_unitary_identity_bath_eq]
    exact mo_unitary_coherent_excited_ge β E G ρS U hLoewner
  by_cases hExc : ∃ s, s ∉ G
  · obtain ⟨T'', h0, h1, h2⟩ := mo_gibbs_excited_attains ε G hΔ hT' hGne hGround hGap
      (mo_unitary_identity_bath_pos β E G hU hlamMin hExc) hle
    exact ⟨T'', h0, h1, h2.symm⟩
  · refine ⟨T', hT', le_rfl, ?_⟩
    simp only [not_exists, not_not] at hExc
    have hempty : univ.filter (fun y : σ × ι => y.1 ∉ G) = ∅ := by
      ext y
      simp [hExc y.1]
    have hempty' : univ.filter (fun s : σ => s ∉ G) = ∅ := by
      ext s
      simp [hExc s]
    simp only [moFinalExcited, moGibbsExcited, hempty, hempty', Finset.sum_empty, zero_div]

/-- Eventual inverse-power time law (round 4, general `ν`) for unitary protocols on coherent
initial states `ρ_S ≥ λ_min • 1`. -/
theorem mo_unitary_power_entropy_eventual_time_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ) (U : Matrix (σ × ι) (σ × ι) ℂ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hU : U ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w)
    (hFinal : moQuantumExcited G (U * (ρS ⊗ₖ moBathGibbs β E) * Uᴴ) = moGibbsExcited ε G T')
    (hα : 0 < α) (hν0 : 0 < ν) (hν1 : ν < 1) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCount E E₀)
    (hUp : (moBathCount E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u)
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u * t) (hJTime : J ≤ u * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartition β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ (1 / (1 - ν))) *
      t ^ (-((D : ℝ) + 1 / (1 - ν))) ≤ T' := by
  obtain ⟨hn, hrow, hcol⟩ := mo_unitary_transition_stochastic hU
  obtain ⟨T'', hT'', hle, hEq⟩ :=
    mo_unitary_reduction ε E G ρS U hΔ hT' hlamMin hLoewner hU hGne hGround hGap hFinal
  exact (mo_power_entropy_eventual_time_bound ε E (fun _ => lamMin) G (moUnitaryTransition U) D
    hβ hΔ hT'' hlamMin (fun _ => le_rfl) hn hrow hcol hGne hGround hGap hTop
    (mo_unitary_transition_work hWork) hEq hα hν0 hν1 hJw hκ hdg hE₀ hLow hUp ht hv hu hVol
    hWorkTime hJTime hc hlogZ hV₀ hV₀V hu₀ hGrow ht₀).trans hle

/-- Eventual radiation time law (round 4, `ν = D/(D+1)`, arXiv v4 eq. (14) form) for unitary
protocols on coherent initial states `ρ_S ≥ λ_min • 1`. -/
theorem mo_unitary_radiation_eventual_time_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ) (U : Matrix (σ × ι) (σ × ι) ℂ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hU : U ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w)
    (hFinal : moQuantumExcited G (U * (ρS ⊗ₖ moBathGibbs β E) * Uᴴ) = moGibbsExcited ε G T')
    (hα : 0 < α) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCount E E₀)
    (hUp : (moBathCount E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u)
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u * t) (hJTime : J ≤ u * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartition β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ ((D : ℝ) + 1)) *
      t ^ (-(2 * (D : ℝ) + 1)) ≤ T' := by
  obtain ⟨hn, hrow, hcol⟩ := mo_unitary_transition_stochastic hU
  obtain ⟨T'', hT'', hle, hEq⟩ :=
    mo_unitary_reduction ε E G ρS U hΔ hT' hlamMin hLoewner hU hGne hGround hGap hFinal
  exact (mo_radiation_eventual_time_bound ε E (fun _ => lamMin) G (moUnitaryTransition U) D hD
    hνD hβ hΔ hT'' hlamMin (fun _ => le_rfl) hn hrow hcol hGne hGround hGap hTop
    (mo_unitary_transition_work hWork) hEq hα hJw hκ hdg hE₀ hLow hUp ht hv hu hVol hWorkTime
    hJTime hc hlogZ hV₀ hV₀V hu₀ hGrow ht₀).trans hle

end UnitaryProtocol

section PureAncilla

/-- Permutation unitary of a bijection `e` of a basis: `U y x = 1` iff `y = e x`. -/
def moPermUnitary {α : Type*} [DecidableEq α] (e : α ≃ α) : Matrix α α ℂ :=
  Matrix.of fun y x => if y = e x then 1 else 0

theorem mo_perm_unitary_mem {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ α) :
    moPermUnitary e ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y y'
  simp only [moPermUnitary, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
  have hc : ∀ x, (y = e x) ↔ (e.symm y = x) := fun x => (Equiv.symm_apply_eq e).symm
  simp only [hc, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : y = y'
  · simp [h]
  · simp [h, Ne.symm h]

theorem mo_perm_conj_diag {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ α)
    (M : Matrix α α ℂ) (y : α) :
    (moPermUnitary e * M * (moPermUnitary e)ᴴ) y y = M (e.symm y) (e.symm y) := by
  have hc : ∀ x, (y = e x) ↔ (e.symm y = x) := fun x => (Equiv.symm_apply_eq e).symm
  simp only [moPermUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, hc,
    apply_ite star, star_one, star_zero, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- Exchange of the system and a copy `a` of it (the ancilla): `((s, a), b) ↦ ((a, s), b)`. -/
def moAncillaSwap (σ ι : Type*) : (σ × σ) × ι ≃ (σ × σ) × ι :=
  Equiv.prodCongr (Equiv.prodComm σ σ) (Equiv.refl ι)

/-- Why non-thermal Stinespring ancillas are excluded. A zero-energy ancilla (a copy of the
system) in the pure ground state `|g₀⟩⟨g₀|` and the swap of system and ancilla give a unitary
that obeys the work cap `w = J` and leaves no excited system population, for every system state
`ρ_S`, bath and `β`: the composite initial state `ρ_S ⊗ |g₀⟩⟨g₀|` has `λ_min = 0`. -/
theorem mo_pure_ancilla_reset (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ) {g₀ : σ} (hg₀ : g₀ ∈ G)
    (ρS : Matrix σ σ ℂ) (β : ℝ) {J : ℝ} (hnn : ∀ s, 0 ≤ ε s) (hTop : ∀ s, ε s ≤ J) :
    moPermUnitary (moAncillaSwap σ ι) ∈ Matrix.unitaryGroup ((σ × σ) × ι) ℂ ∧
      (∀ y x, moPermUnitary (moAncillaSwap σ ι) y x ≠ 0 →
        moJointEnergy (fun p : σ × σ => ε p.1) E y -
          moJointEnergy (fun p : σ × σ => ε p.1) E x ≤ J) ∧
      moQuantumExcited (G ×ˢ (univ : Finset σ))
        (moPermUnitary (moAncillaSwap σ ι) *
          ((ρS ⊗ₖ Matrix.diagonal fun a => if a = g₀ then (1 : ℂ) else 0) ⊗ₖ moBathGibbs β E) *
          (moPermUnitary (moAncillaSwap σ ι))ᴴ) = 0 := by
  refine ⟨mo_perm_unitary_mem _, fun y x hyx => ?_, ?_⟩
  · have hy : y = moAncillaSwap σ ι x := by
      by_contra h
      exact hyx (by simp [moPermUnitary, h])
    subst hy
    simp only [moJointEnergy, moAncillaSwap, Equiv.prodCongr_apply, Equiv.prodComm_apply,
      Prod.map_fst, Prod.map_snd, Prod.fst_swap, Equiv.coe_refl, id_eq]
    linarith [hTop x.1.2, hnn x.1.1]
  · rw [mo_quantum_excited_eq_sum]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hyG : y.1.1 ∉ G := by simpa using (mem_filter.1 hy).2
    have hne : y.1.1 ≠ g₀ := fun h => hyG (h ▸ hg₀)
    rw [mo_perm_conj_diag]
    simp [moAncillaSwap, Matrix.kroneckerMap_apply, hne]

end PureAncilla

end Coelestis.Thermodynamics
