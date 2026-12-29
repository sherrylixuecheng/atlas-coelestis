import CoelestisStatements.Thermodynamics.CoolingRankedCountingFamily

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
  sorry

/-- Generic upper count: if `f k ≤ E ⟺ k ≤ x` and `x ≥ 1`, then `N(E) ≤ 2x`. -/
theorem mo_level_count_le {n : ℕ} (f : Fin (n + 1) → ℝ) {E x : ℝ} (hx : 1 ≤ x)
    (hiff : ∀ k : Fin (n + 1), f k ≤ E ↔ ((k : ℕ) : ℝ) ≤ x) :
    (moBathCount f E : ℝ) ≤ 2 * x := by
  sorry

/-- Generic lower count: if `f k ≤ E ⟺ k ≤ x` and `0 ≤ x < n + 1`, then `x ≤ N(E)`. -/
theorem mo_level_count_ge {n : ℕ} (f : Fin (n + 1) → ℝ) {E x : ℝ} (hx0 : 0 ≤ x)
    (hn : x < n + 1) (hiff : ∀ k : Fin (n + 1), f k ≤ E ↔ ((k : ℕ) : ℝ) ≤ x) :
    x ≤ moBathCount f E := by
  sorry

/-- `2αy - β y^{1/ν} ≤ 2α (2α/β)^{ν/(1-ν)}` for `y ≥ 0`. -/
theorem mo_power_gain_le {α β ν y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hy : 0 ≤ y) : 2 * α * y - β * y ^ (1 / ν) ≤ moPowerBathRate α β ν := by
  sorry

/-- `log Z_B ≤ c₀ V + log 3` for the power-law bath, for any number of levels. -/
theorem mo_power_bath_log_partition_le {α V β ν : ℝ} (hα : 0 < α) (hV : 0 < V) (hβ : 0 < β)
    (hν0 : 0 < ν) (hν1 : ν < 1) (n : ℕ) :
    Real.log (moBathPartition β (moPowerBathEnergy α V ν n)) ≤
      moPowerBathRate α β ν * V + Real.log 3 := by
  sorry

/-- At the round-3 threshold, `S(E₀) = α V (α ν δ/ℓ)^{ν/(1-ν)}` (Suppl. eq. (127)). -/
theorem mo_power_threshold_entropy {α V ν δ ℓ : ℝ} (hα : 0 < α) (hV : 0 < V) (hν0 : 0 < ν)
    (hδ : 0 ≤ δ) (hℓ : 0 < ℓ) :
    moPowerEntropy α V ν (moPowerThreshold α V ν δ ℓ) =
      α * V * (α * ν * δ / ℓ) ^ (ν / (1 - ν)) := by
  sorry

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
  sorry

/-- `ν/(1-ν) = D` for the radiation exponent `ν = D/(D+1)`. -/
theorem mo_radiation_exponent_ratio (D : ℕ) :
    ((D : ℝ) / (D + 1)) / (1 - (D : ℝ) / (D + 1)) = D := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end Witness

end Coelestis.Thermodynamics
