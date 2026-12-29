import CoelestisStatements.Thermodynamics.CoolingRealLineTimeLaw
import Mathlib.Analysis.InnerProductSpace.l2Space
/-!
# TH-35 · The Masanes–Oppenheim floor and time law for a bath with countably many levels

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4.
The paper allows a bath whose Hilbert space is infinite-dimensional, provided only finitely many
levels lie below any finite energy (arXiv v4 Suppl. §I.2; `I(E) = #{b : E_b ≤ E}`, Suppl.
eq. (26); the proof works on the finite subspaces of states below an energy, Suppl. eqs. (75)–(81)).
Every earlier TH-35 module assumes a finite bath type.

**Setting.** Finite system `σ` with ground set `G` (energy 0), gap `Δ`, top energy `J`. Bath: any
type `ι` with energies `E` and summable Gibbs weights at `β ≥ 0` (`hSum`, i.e. `Z_B < ∞`), initially
Gibbs at `β`; this already forces finitely many levels below each energy
(`mo_levels_finite_of_summable`), the paper's condition on `I(E)`. The counting function is `I(X) = ncard {b | E b ≤ X}`
(`moBathCountI`), the partition function a `tsum` (`moBathPartitionI`). Protocol: a doubly
stochastic transition `P` on system × bath levels (rows and columns sum to one as infinite sums)
with work cap `w`; `|⟨y|U|x⟩|²` of a unitary `U` on `ℓ²(σ × ι)` is one
(`mo_l2_transition_doubly_stochastic`). Initial state `lam ⊗ γ_B`, diagonal.

**Results.** The counting floor (`mo_countable_excited_population_floor`) and the final-temperature
bound for a countable bath; the eventual time law for general `ν` and the radiation form
`T' ≥ const · t^{-(2D+1)}` (arXiv v4 eq. (14)), for a doubly stochastic `P` and for a unitary on
`ℓ²(σ × ι)`; and a countable power-law bath family `E_k = V (ln k/(αV))^{1/ν}`, `k ∈ ℕ`, with no
volume-dependent cutoff, for which `e^{S(X)} ≤ I(X) ≤ 2 e^{S(X)}` at every `X ≥ 0` and
`log Z_B ≤ (c₀ + log 3) V`.

**Proof sketch.** The floor is re-derived with counting functions (no truncation of `P` is
needed): restrict the initial mass to the finite set `σ × {E ≤ X}`; by the work cap its mass can
enter the ground space only inside the finite set `G × {E ≤ X + J + w}`; column sums (infinite)
and row sums (finite partial sums `≤ 1`) give the capacity bound. Summability of the final
distribution follows from bounded partial sums. The time law uses the bath only through
`I(E₀)`, `I(E₀ + J + w)` and `Z_B`, so the round-3/4 chain is restated for arbitrary reals
(`mo_abstract_power_entropy_eventual_time_bound`) and applied.

Retained hypotheses: the access laws (arXiv v4 eqs. (12)–(13)) as premises, as in the paper; the
bridges `hLow`/`hUp` (slack `κ`) and `log Z_B ≤ cV`; diagonal initial system state. Not covered:
the combination with the weight register of rounds 10–19 and coherent initial states for a
countable bath. Catalogue: TH-35 (proposals TH-35.41–TH-35.45 in `B-TH35/catalog-draft.toml`).
The proofs are our own.
-/

set_option autoImplicit false
open Finset Filter Topology
namespace Coelestis.Thermodynamics

section CountableBath

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ]

/-- `I(X)`: number of bath levels with energy at most `X` (arXiv v4 Suppl. eq. (26)); the bath
type may be infinite (the set is finite under the hypotheses used below). -/
noncomputable def moBathCountI (E : ι → ℝ) (X : ℝ) : ℕ := {b | E b ≤ X}.ncard

/-- Bath partition function `Z_B = Σ_b e^{-β E_b}` of a bath with countably many levels. -/
noncomputable def moBathPartitionI (β : ℝ) (E : ι → ℝ) : ℝ := ∑' b, Real.exp (-β * E b)

/-- Initial product populations: system populations `lam` times the bath Gibbs weights. -/
noncomputable def moInitialI (β : ℝ) (lam : σ → ℝ) (E : ι → ℝ) (x : σ × ι) : ℝ :=
  lam x.1 * (Real.exp (-β * E x.2) / moBathPartitionI β E)

/-- Final system population outside `G`: `Σ_{y, y.1 ∉ G} Σ_x p_x P_{yx}`. -/
noncomputable def moFinalExcitedI (β : ℝ) (lam : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    (P : σ × ι → σ × ι → ℝ) : ℝ :=
  ∑' y : σ × ι, if y.1 ∉ G then ∑' x, moInitialI β lam E x * P y x else 0

/-- The counting floor `lamMin · e^{-βX} / Z_B · (d I(X) - g I(X + J + w))`. -/
noncomputable def moExcitedFloorI (β : ℝ) (E : ι → ℝ) (G : Finset σ) (lamMin J w X : ℝ) : ℝ :=
  lamMin * Real.exp (-β * X) / moBathPartitionI β E *
    ((Fintype.card σ : ℝ) * moBathCountI E X - (G.card : ℝ) * moBathCountI E (X + J + w))

/-- Transition probabilities `|⟨y|U|x⟩|²` of a unitary on `ℓ²(σ × ι)`. -/
noncomputable def moL2Transition [DecidableEq ι]
    (U : lp (fun _ : σ × ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => ℂ) 2) (y x : σ × ι) : ℝ :=
  ‖(U (lp.single 2 x (1 : ℂ))) y‖ ^ 2

/-- Countable power-law bath without cutoff: levels `k ∈ ℕ` at `V (ln k/(α V))^{1/ν}`. -/
noncomputable def moPowerBathEnergyN (α V ν : ℝ) : ℕ → ℝ :=
  fun k => V * (Real.log (k : ℝ) / (α * V)) ^ (1 / ν)

/-- `Z_B > 0` for a nonempty bath with summable Gibbs weights. -/
theorem moBathPartitionI_pos [Nonempty ι] {β : ℝ} {E : ι → ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b)) : 0 < moBathPartitionI β E := by
  sorry

/-- **Finitely many levels below each energy follow from summable Gibbs weights** (`β ≥ 0`):
`e^{-β E_b} ≥ e^{-β X}` on `{E ≤ X}`, and a summable family has only finitely many terms above a
positive bound. So the paper's condition "`I(E)` finite" is implied by a finite `Z_B`. -/
theorem mo_levels_finite_of_summable {β : ℝ} {E : ι → ℝ} (hβ : 0 ≤ β)
    (hSum : Summable fun b => Real.exp (-β * E b)) (X : ℝ) : {b | E b ≤ X}.Finite := by
  sorry

/-- For a finite bath the countable definitions reduce to the finite ones of round 2. -/
theorem moBathCountI_partitionI_of_fintype [Fintype ι] (β : ℝ) (E : ι → ℝ) (X : ℝ) :
    moBathCountI E X = moBathCount E X ∧ moBathPartitionI β E = moBathPartition β E := by
  sorry

/-- **Counting floor for a bath with countably many levels** (Gibbs weights summable, hence `I(X)`
finite for every `X`): for every doubly stochastic transition `P` on system × bath levels
(rows and columns sum to one) whose allowed transitions raise the joint energy by at most `w`,
the final excited population is at least `lamMin e^{-βX}/Z_B (d I(X) - g I(X + J + w))`. -/
theorem mo_countable_excited_population_floor [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) (P : σ × ι → σ × ι → ℝ)
    {β J w X lamMin : ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b))
    (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, HasSum (fun x => P y x) 1)
    (hcol : ∀ x, HasSum (fun y => P y x) 1)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, P y x ≠ 0 → ε y.1 + E y.2 - (ε x.1 + E x.2) ≤ w) :
    moExcitedFloorI β E G lamMin J w X ≤ moFinalExcitedI β lam E G P := by
  sorry

/-- Final-temperature floor for a countable bath: if the final excited population is that of the
Gibbs state at `T'`, then `T' ≥ Δ / log(d/(g L))` for the countable counting floor `L > 0`. -/
theorem mo_countable_final_temperature_lower_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) (P : σ × ι → σ × ι → ℝ)
    {β Δ J w X lamMin T' : ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b))
    (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 ≤ lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, HasSum (fun x => P y x) 1)
    (hcol : ∀ x, HasSum (fun y => P y x) 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, P y x ≠ 0 → ε y.1 + E y.2 - (ε x.1 + E x.2) ≤ w)
    (hFinal : moFinalExcitedI β lam E G P = moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloorI β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloorI β E G lamMin J w X)) ≤ T' := by
  sorry

/-- The round-3/4 chain with the bath entering only through three real numbers: the level counts
`N₀ = I(E₀)`, `N₁ = I(E₀ + J + w)` and the partition function `Z`. -/
theorem mo_abstract_power_entropy_eventual_time_bound (ε : σ → ℝ) (G : Finset σ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u c V₀ u₀ N₀ N₁ Z : ℝ} (D : ℕ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hZ : 0 < Z)
    (hFloor : lamMin * Real.exp (-β * E₀) / Z *
      ((Fintype.card σ : ℝ) * N₀ - (G.card : ℝ) * N₁) ≤ moGibbsExcited ε G T')
    (hα : 0 < α) (hν0 : 0 < ν) (hν1 : ν < 1) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ N₀)
    (hUp : N₁ ≤ κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u)
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u * t) (hJTime : J ≤ u * t)
    (hc : 0 ≤ c) (hlogZ : Real.log Z ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ (1 / (1 - ν))) *
      t ^ (-((D : ℝ) + 1 / (1 - ν))) ≤ T' := by
  sorry

/-- **Eventual time law for a countable bath** (general `ν`): bath with countably many levels,
`I(E)` finite for every `E`, Gibbs weights summable; doubly stochastic `P` with work cap `w`;
`T' ≥ Δ/(2 β v^D (2 α u/ℓ)^p) · t^{-(D+p)}`, `p = 1/(1-ν)`, for `t ≥ t₀`. -/
theorem mo_countable_power_entropy_eventual_time_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) (P : σ × ι → σ × ι → ℝ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ)
    (hSum : Summable fun b => Real.exp (-β * E b))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, HasSum (fun x => P y x) 1)
    (hcol : ∀ x, HasSum (fun y => P y x) 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, P y x ≠ 0 → ε y.1 + E y.2 - (ε x.1 + E x.2) ≤ w)
    (hFinal : moFinalExcitedI β lam E G P = moGibbsExcited ε G T')
    (hα : 0 < α) (hν0 : 0 < ν) (hν1 : ν < 1) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCountI E E₀)
    (hUp : (moBathCountI E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u)
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u * t) (hJTime : J ≤ u * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartitionI β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ (1 / (1 - ν))) *
      t ^ (-((D : ℝ) + 1 / (1 - ν))) ≤ T' := by
  sorry

/-- **Masanes–Oppenheim time law for a countable bath** (radiation `ν = D/(D+1)`, arXiv v4
eq. (14) form): `T' ≥ Δ/(2 β v^D (2 α u/ℓ)^{D+1}) · t^{-(2D+1)}` for `t ≥ t₀`, for a bath with
countably many levels and finite `I(E)`. -/
theorem mo_countable_radiation_eventual_time_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) (P : σ × ι → σ × ι → ℝ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hSum : Summable fun b => Real.exp (-β * E b))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, HasSum (fun x => P y x) 1)
    (hcol : ∀ x, HasSum (fun y => P y x) 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, P y x ≠ 0 → ε y.1 + E y.2 - (ε x.1 + E x.2) ≤ w)
    (hFinal : moFinalExcitedI β lam E G P = moGibbsExcited ε G T')
    (hα : 0 < α) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCountI E E₀)
    (hUp : (moBathCountI E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u)
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u * t) (hJTime : J ≤ u * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartitionI β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ ((D : ℝ) + 1)) *
      t ^ (-(2 * (D : ℝ) + 1)) ≤ T' := by
  sorry

omit [Fintype σ] in
/-- `|⟨y|U|x⟩| = |⟨x|U⁻¹|y⟩|` for a unitary on `ℓ²`. -/
theorem mo_l2_entry_norm_symm [DecidableEq ι]
    (U : lp (fun _ : σ × ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => ℂ) 2) (y x : σ × ι) :
    ‖(U (lp.single 2 x (1 : ℂ))) y‖ = ‖(U.symm (lp.single 2 y (1 : ℂ))) x‖ := by
  sorry

omit [Fintype σ] in
/-- **A unitary on `ℓ²(σ × ι)` gives a doubly stochastic transition**: `P_{yx} = |⟨y|U|x⟩|²`
has every row and every column summing to one. -/
theorem mo_l2_transition_doubly_stochastic [DecidableEq ι]
    (U : lp (fun _ : σ × ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => ℂ) 2) :
    (∀ y x, 0 ≤ moL2Transition U y x) ∧
      (∀ y, HasSum (fun x => moL2Transition U y x) 1) ∧
      (∀ x, HasSum (fun y => moL2Transition U y x) 1) := by
  sorry

/-- **Time law for a unitary on system ⊗ countable bath** (radiation form, arXiv v4 eq. (14)):
`U` unitary on `ℓ²(σ × ι)` with `⟨y|U|x⟩ = 0` whenever the joint energy would rise by more than
`w`, diagonal initial state `lam ⊗ γ_B`, final excited population Gibbs at `T'`. -/
theorem mo_l2_unitary_radiation_eventual_time_bound [Nonempty ι] [DecidableEq ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ)
    (U : lp (fun _ : σ × ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => ℂ) 2)
    {β Δ J w lamMin T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hSum : Summable fun b => Real.exp (-β * E b))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → (U (lp.single 2 x (1 : ℂ))) y = 0)
    (hFinal : moFinalExcitedI β lam E G (moL2Transition U) = moGibbsExcited ε G T')
    (hα : 0 < α) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCountI E E₀)
    (hUp : (moBathCountI E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u)
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u * t) (hJTime : J ≤ u * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartitionI β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ ((D : ℝ) + 1)) *
      t ^ (-(2 * (D : ℝ) + 1)) ≤ T' := by
  sorry

/-- **Countable power-law bath family without cutoff** (every `ν ∈ (0,1)`): the levels
`E_k = V (ln k/(α V))^{1/ν}`, `k ∈ ℕ`, have finitely many levels below every energy, summable
Gibbs weights, `e^{S(X)} ≤ I(X) ≤ 2 e^{S(X)}` at every `X ≥ 0`, and `log Z_B ≤ (c₀ + log 3) V`. -/
theorem mo_countable_power_bath_family {α β ν V : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν0 : 0 < ν)
    (hν1 : ν < 1) (hV : 1 ≤ V) :
    (∀ X, {k | moPowerBathEnergyN α V ν k ≤ X}.Finite) ∧
      Summable (fun k => Real.exp (-β * moPowerBathEnergyN α V ν k)) ∧
      (∀ X, 0 ≤ X → Real.exp (moPowerEntropy α V ν X) ≤ moBathCountI (moPowerBathEnergyN α V ν) X ∧
        (moBathCountI (moPowerBathEnergyN α V ν) X : ℝ) ≤ 2 * Real.exp (moPowerEntropy α V ν X)) ∧
      Real.log (moBathPartitionI β (moPowerBathEnergyN α V ν)) ≤
        (moPowerBathRate α β ν + Real.log 3) * V := by
  sorry

end CountableBath

end Coelestis.Thermodynamics
