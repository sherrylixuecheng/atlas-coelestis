import CoelestisStatements.Thermodynamics.CoolingEventualTimeLaw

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
  sorry

omit [DecidableEq σ] [DecidableEq ι] in
/-- `|Q_X| ≥ d N(X)`: every joint level with bath energy at most `X` is in `Q_X`. -/
theorem mo_ranked_card_ge {β : ℝ} {lam : σ → ℝ} {E : ι → ℝ} {lamMin X : ℝ} (hβ : 0 ≤ β)
    (hlamMin : 0 ≤ lamMin) (hlam : ∀ s, lamMin ≤ lam s) :
    (Fintype.card σ : ℝ) * moBathCount E X ≤ (moRankedSet β lam E lamMin X).card := by
  sorry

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
  sorry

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
  sorry

end Ranked

section SqrtBath

/-- Square-root-entropy bath: levels `k = 0, …, n` at energies `(ln k)²/(α² V)`. -/
noncomputable def moSqrtBathEnergy (α V : ℝ) (n : ℕ) : Fin (n + 1) → ℝ :=
  fun k => Real.log ((k : ℕ) : ℝ) ^ 2 / (α ^ 2 * V)

/-- For `ν = 1/2`: `S(E) = α √V √E`. -/
theorem mo_sqrt_entropy_eq (α V E : ℝ) :
    moPowerEntropy α V (1 / 2) E = α * Real.sqrt V * Real.sqrt E := by
  sorry

/-- `(ln k)²/(α² V) ≤ E ⟺ k ≤ e^{S(E)}` for `E ≥ 0`. -/
theorem mo_sqrt_level_le_iff {α V E : ℝ} (hα : 0 < α) (hV : 0 < V) (hE : 0 ≤ E) (k : ℕ) :
    Real.log (k : ℝ) ^ 2 / (α ^ 2 * V) ≤ E ↔ (k : ℝ) ≤ Real.exp (moPowerEntropy α V (1 / 2) E) := by
  sorry

/-- The bridge `hUp` with `κ = 2`: `N(E) ≤ 2 e^{S(E)}` for every `E ≥ 0`. -/
theorem mo_sqrt_bath_count_le {α V E : ℝ} (hα : 0 < α) (hV : 0 < V) (hE : 0 ≤ E) (n : ℕ) :
    (moBathCount (moSqrtBathEnergy α V n) E : ℝ) ≤
      2 * Real.exp (moPowerEntropy α V (1 / 2) E) := by
  sorry

/-- The bridge `hLow`: `e^{S(E)} ≤ N(E)` whenever `e^{S(E)} < n + 1`. -/
theorem mo_sqrt_bath_count_ge {α V E : ℝ} (hα : 0 < α) (hV : 0 < V) (hE : 0 ≤ E) {n : ℕ}
    (hn : Real.exp (moPowerEntropy α V (1 / 2) E) < n + 1) :
    Real.exp (moPowerEntropy α V (1 / 2) E) ≤ moBathCount (moSqrtBathEnergy α V n) E := by
  sorry

/-- `∑_{i<n} 1/(i+1)² ≤ 2 - 1/n` (with `1/0 = 0`). -/
theorem mo_inv_sq_sum_le (n : ℕ) :
    ∑ i ∈ range n, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  sorry

/-- `log Z_B ≤ (α²/β) V + log 3` for the square-root bath, for any number of levels. -/
theorem mo_sqrt_bath_log_partition_le {α V β : ℝ} (hα : 0 < α) (hV : 0 < V) (hβ : 0 < β)
    (n : ℕ) :
    Real.log (moBathPartition β (moSqrtBathEnergy α V n)) ≤ α ^ 2 / β * V + Real.log 3 := by
  sorry

/-- At the round-3 threshold, `S(E₀) = α² δ V/(2ℓ)` for `ν = 1/2`. -/
theorem mo_sqrt_threshold_entropy {α V δ ℓ : ℝ} (hα : 0 < α) (hV : 0 < V) (hδ : 0 < δ)
    (hℓ : 0 < ℓ) :
    moPowerEntropy α V (1 / 2) (moPowerThreshold α V (1 / 2) δ ℓ) = α * V * (α * (1 / 2) * δ / ℓ) := by
  sorry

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
  sorry

end SqrtBath

end Coelestis.Thermodynamics
