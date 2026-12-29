import CoelestisStatements.Thermodynamics.CoolingSwapWitness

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
  sorry

theorem mo_quantum_excited_add (G : Finset σ) (M N : Matrix (σ × ι) (σ × ι) ℂ) :
    moQuantumExcited G (M + N) = moQuantumExcited G M + moQuantumExcited G N := by
  sorry

theorem mo_quantum_excited_smul (G : Finset σ) (r : ℝ) (M : Matrix (σ × ι) (σ × ι) ℂ) :
    moQuantumExcited G ((r : ℂ) • M) = r * moQuantumExcited G M := by
  sorry

/-- The excited population of a unitarily conjugated positive semidefinite matrix is `≥ 0`. -/
theorem mo_quantum_excited_conj_nonneg (G : Finset σ) {A : Matrix (σ × ι) (σ × ι) ℂ}
    (hA : A.PosSemidef) (U : Matrix (σ × ι) (σ × ι) ℂ) :
    0 ≤ moQuantumExcited G (U * A * Uᴴ) := by
  sorry

theorem mo_bath_gibbs_posSemidef (β : ℝ) (E : ι → ℝ) : (moBathGibbs β E).PosSemidef := by
  sorry

/-- Coherent initial states: `Tr(P_exc U ρ U†) ≥ λ_min · Tr(P_exc U (1 ⊗ γ_B) U†)` for every
joint matrix `U` whenever `λ_min • 1 ≤ ρ_S`. -/
theorem mo_unitary_coherent_excited_ge (β : ℝ) (E : ι → ℝ) (G : Finset σ)
    (ρS : Matrix σ σ ℂ) (U : Matrix (σ × ι) (σ × ι) ℂ) {lamMin : ℝ}
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS) :
    lamMin * moQuantumExcited G (U * ((1 : Matrix σ σ ℂ) ⊗ₖ moBathGibbs β E) * Uᴴ) ≤
      moQuantumExcited G (U * (ρS ⊗ₖ moBathGibbs β E) * Uᴴ) := by
  sorry

/-- Diagonal input: `λ_min · Tr(P_exc U (1 ⊗ γ_B) U†)` is the round-2 population with constant
system populations `λ_min` and the transition matrix `|U_yx|²`. -/
theorem mo_unitary_identity_bath_eq (β : ℝ) (E : ι → ℝ) (G : Finset σ)
    (U : Matrix (σ × ι) (σ × ι) ℂ) (lamMin : ℝ) :
    lamMin * moQuantumExcited G (U * ((1 : Matrix σ σ ℂ) ⊗ₖ moBathGibbs β E) * Uᴴ) =
      moFinalExcited β (fun _ => lamMin) E G (moUnitaryTransition U) := by
  sorry

/-- `|U_yx|²` of a unitary is doubly stochastic. -/
theorem mo_unitary_transition_stochastic {U : Matrix (σ × ι) (σ × ι) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (σ × ι) ℂ) :
    (∀ y x, 0 ≤ moUnitaryTransition U y x) ∧ (∀ y, ∑ x, moUnitaryTransition U y x = 1) ∧
      (∀ x, ∑ y, moUnitaryTransition U y x = 1) := by
  sorry

omit [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] in
/-- The work cap on matrix elements of `U` is the round-2 work cap on `|U_yx|²`. -/
theorem mo_unitary_transition_work {ε : σ → ℝ} {E : ι → ℝ} {w : ℝ}
    {U : Matrix (σ × ι) (σ × ι) ℂ}
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w) :
    ∀ y x, moUnitaryTransition U y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w := by
  sorry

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
  sorry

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
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloor β E G lamMin J w X)) ≤ T' := by
  sorry

/-- The Gibbs excited population takes every value in `(0, moGibbsExcited ε G T']` at some
temperature in `(0, T']` (intermediate value theorem). -/
theorem mo_gibbs_excited_attains (ε : σ → ℝ) (G : Finset σ) {Δ T' c : ℝ} (hΔ : 0 < Δ)
    (hT' : 0 < T') (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0)
    (hGap : ∀ s ∉ G, Δ ≤ ε s) (hc : 0 < c) (hcle : c ≤ moGibbsExcited ε G T') :
    ∃ T'', 0 < T'' ∧ T'' ≤ T' ∧ moGibbsExcited ε G T'' = c := by
  sorry

theorem mo_unitary_identity_bath_pos [Nonempty ι] (β : ℝ) (E : ι → ℝ) (G : Finset σ)
    {U : Matrix (σ × ι) (σ × ι) ℂ} (hU : U ∈ Matrix.unitaryGroup (σ × ι) ℂ) {lamMin : ℝ}
    (hlamMin : 0 < lamMin) (hExc : ∃ s, s ∉ G) :
    0 < moFinalExcited β (fun _ => lamMin) E G (moUnitaryTransition U) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end UnitaryProtocol

section PureAncilla

/-- Permutation unitary of a bijection `e` of a basis: `U y x = 1` iff `y = e x`. -/
def moPermUnitary {α : Type*} [DecidableEq α] (e : α ≃ α) : Matrix α α ℂ :=
  Matrix.of fun y x => if y = e x then 1 else 0

theorem mo_perm_unitary_mem {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ α) :
    moPermUnitary e ∈ Matrix.unitaryGroup α ℂ := by
  sorry

theorem mo_perm_conj_diag {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ α)
    (M : Matrix α α ℂ) (y : α) :
    (moPermUnitary e * M * (moPermUnitary e)ᴴ) y y = M (e.symm y) (e.symm y) := by
  sorry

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
  sorry

end PureAncilla

end Coelestis.Thermodynamics
