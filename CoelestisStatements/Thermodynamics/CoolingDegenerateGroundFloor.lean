import CoelestisStatements.Thermodynamics.CoolingSupportCapacity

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
theorem moBathPartition_pos [Nonempty ι] (β : ℝ) (E : ι → ℝ) : 0 < moBathPartition β E := by
  sorry

/-- Counting floor on the final excited population (finite version of Result 2). -/
theorem mo_excited_population_floor [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) (P : Matrix (σ × ι) (σ × ι) ℝ)
    {β J w X lamMin : ℝ}
    (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, ∑ x, P y x = 1) (hcol : ∀ x, ∑ y, P y x = 1)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, P y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w) :
    moExcitedFloor β E G lamMin J w X ≤ moFinalExcited β lam E G P := by
  sorry

/-- A Gibbs state at `T > 0` has population at most `(d/g) e^{-Δ/T}` outside its ground set. -/
theorem mo_gibbs_excited_le (ε : σ → ℝ) (G : Finset σ) {Δ T : ℝ} (hT : 0 < T)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s) :
    moGibbsExcited ε G T ≤ (Fintype.card σ : ℝ) / G.card * Real.exp (-Δ / T) := by
  sorry

/-- Result 4 form: a positive floor `L` on the Gibbs excited population at `T` gives
`T ≥ Δ / log(d/(g L))`, with a positive logarithm. -/
theorem mo_temperature_of_excited_floor (ε : σ → ℝ) (G : Finset σ) {Δ T L : ℝ}
    (hΔ : 0 < Δ) (hT : 0 < T) (hGne : G.Nonempty)
    (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hL : 0 < L) (hLe : L ≤ moGibbsExcited ε G T) :
    0 < Real.log ((Fintype.card σ : ℝ) / (G.card * L)) ∧
      Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * L)) ≤ T := by
  sorry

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
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloor β E G lamMin J w X)) ≤ T' := by
  sorry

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
  sorry

end MasanesOppenheim

end Coelestis.Thermodynamics
