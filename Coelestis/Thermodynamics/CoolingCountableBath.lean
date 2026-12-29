import Coelestis.Thermodynamics.CoolingRealLineTimeLaw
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
    (hSum : Summable fun b => Real.exp (-β * E b)) : 0 < moBathPartitionI β E :=
  hSum.tsum_pos (fun _ => (Real.exp_pos _).le) (Classical.arbitrary ι) (Real.exp_pos _)

/-- **Finitely many levels below each energy follow from summable Gibbs weights** (`β ≥ 0`):
`e^{-β E_b} ≥ e^{-β X}` on `{E ≤ X}`, and a summable family has only finitely many terms above a
positive bound. So the paper's condition "`I(E)` finite" is implied by a finite `Z_B`. -/
theorem mo_levels_finite_of_summable {β : ℝ} {E : ι → ℝ} (hβ : 0 ≤ β)
    (hSum : Summable fun b => Real.exp (-β * E b)) (X : ℝ) : {b | E b ≤ X}.Finite := by
  have h := hSum.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-β * X)))
  rw [Filter.eventually_cofinite] at h
  refine h.subset fun b hb => ?_
  have hb' : E b ≤ X := hb
  show ¬ (Real.exp (-β * E b) < Real.exp (-β * X))
  exact not_lt.2 (Real.exp_le_exp.2 (by nlinarith))

/-- For a finite bath the countable definitions reduce to the finite ones of round 2. -/
theorem moBathCountI_partitionI_of_fintype [Fintype ι] (β : ℝ) (E : ι → ℝ) (X : ℝ) :
    moBathCountI E X = moBathCount E X ∧ moBathPartitionI β E = moBathPartition β E := by
  classical
  refine ⟨?_, tsum_fintype _⟩
  unfold moBathCountI moBathCount
  rw [Set.ncard_eq_toFinset_card' {b | E b ≤ X}, Set.toFinset_ofPred]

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
  classical
  have hFin := mo_levels_finite_of_summable hβ hSum
  have hZ := moBathPartitionI_pos hSum
  set Z := moBathPartitionI β E with hZdef
  set BX := (hFin X).toFinset with hBX
  set BY := (hFin (X + J + w)).toFinset with hBY
  set S : Finset (σ × ι) := univ ×ˢ BX with hS
  set Gs : Finset (σ × ι) := G ×ˢ BY with hGs
  set p : σ × ι → ℝ := moInitialI β lam E with hpdef
  set m : ℝ := lamMin * Real.exp (-β * X) / Z with hm
  have hm0 : 0 ≤ m := div_nonneg (mul_nonneg hlamMin (Real.exp_pos _).le) hZ.le
  have hp : ∀ x, 0 ≤ p x := fun x =>
    mul_nonneg (hlamMin.trans (hlam _)) (div_nonneg (Real.exp_pos _).le hZ.le)
  have hpSum : Summable p :=
    (Summable.of_finite (f := lam)).mul_of_nonneg (hSum.div_const Z)
      (fun s => hlamMin.trans (hlam s)) (fun b => div_nonneg (Real.exp_pos _).le hZ.le)
  have hP1 : ∀ y x, P y x ≤ 1 := fun y x => le_hasSum (hrow y) x (fun x' _ => hn y x')
  have hinner : ∀ y, Summable fun x => p x * P y x := fun y =>
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hp x) (hn y x))
      (fun x => by simpa using mul_le_mul_of_nonneg_left (hP1 y x) (hp x)) hpSum
  -- the final distribution is summable
  have hqSum : Summable fun y => ∑' x, p x * P y x := by
    refine summable_of_sum_le (c := ∑' x, p x)
      (fun y => tsum_nonneg fun x => mul_nonneg (hp x) (hn y x)) fun u => ?_
    rw [← Summable.tsum_finsetSum (fun y _ => hinner y)]
    refine Summable.tsum_le_tsum (fun x => ?_) (summable_sum fun y _ => hinner y) hpSum
    rw [← Finset.mul_sum]
    calc p x * ∑ y ∈ u, P y x ≤ p x * 1 :=
          mul_le_mul_of_nonneg_left (sum_le_hasSum u (fun y _ => hn y x) (hcol x)) (hp x)
      _ = p x := mul_one _
  -- restrict the initial levels to `S`
  let r : σ × ι → ℝ := fun y => if y.1 ∉ G then ∑ x ∈ S, p x * P y x else 0
  have hr0 : ∀ y, 0 ≤ r y := fun y => by
    simp only [r]
    split_ifs
    · exact le_rfl
    · exact sum_nonneg fun x _ => mul_nonneg (hp x) (hn y x)
  have hrle : ∀ y, r y ≤ if y.1 ∉ G then ∑' x, p x * P y x else 0 := fun y => by
    simp only [r]
    split_ifs
    · exact le_rfl
    · exact Summable.sum_le_tsum S (fun x _ => mul_nonneg (hp x) (hn y x)) (hinner y)
  have hexcSum : Summable fun y : σ × ι => if y.1 ∉ G then ∑' x, p x * P y x else 0 :=
    Summable.of_nonneg_of_le (fun y => by
        split_ifs
        · exact le_rfl
        · exact tsum_nonneg fun x => mul_nonneg (hp x) (hn y x))
      (fun y => by split_ifs <;> simp [tsum_nonneg fun x => mul_nonneg (hp x) (hn y x)]) hqSum
  have hrSum : Summable r := Summable.of_nonneg_of_le hr0 hrle hexcSum
  have hstep1 : ∑' y, r y ≤ moFinalExcitedI β lam E G P :=
    Summable.tsum_le_tsum hrle hrSum hexcSum
  -- column sums restricted to excited levels
  have hcolExc : ∀ x ∈ S, HasSum (fun y : σ × ι => if y.1 ∉ G then P y x else 0)
      (1 - ∑ y ∈ Gs, P y x) := by
    intro x hx
    have hxS : E x.2 ≤ X := by
      have := (mem_product.1 hx).2
      simpa [BX] using this
    have hGsum : HasSum (fun y : σ × ι => if y ∈ Gs then P y x else 0) (∑ y ∈ Gs, P y x) := by
      have : HasSum (fun y : σ × ι => if y ∈ Gs then P y x else 0)
          (∑ y ∈ Gs, if y ∈ Gs then P y x else 0) :=
        hasSum_sum_of_ne_finset_zero fun y hy => by simp [hy]
      rwa [Finset.sum_ite_of_true (fun y hy => hy)] at this
    convert (hcol x).sub hGsum using 1
    funext y
    by_cases hyG : y.1 ∈ G
    · simp only [hyG, not_true_eq_false, ite_false]
      by_cases hyGs : y ∈ Gs
      · simp [hyGs]
      · simp only [hyGs, ite_false, sub_zero]
        by_contra hne
        apply hyGs
        have hW := hWork y x (Ne.symm hne)
        rw [hGround _ hyG] at hW
        have := hTop x.1
        refine mem_product.2 ⟨hyG, ?_⟩
        simp only [BY, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        linarith
    · have hyGs : y ∉ Gs := fun h => hyG (mem_product.1 h).1
      simp [hyG, hyGs]
  have hstep2 : ∑' y, r y = ∑ x ∈ S, p x * (1 - ∑ y ∈ Gs, P y x) := by
    have hswap : ∑' y, r y = ∑' y, ∑ x ∈ S, (if y.1 ∉ G then p x * P y x else 0) := by
      refine tsum_congr fun y => ?_
      simp only [r]
      split_ifs <;> simp
    rw [hswap, Summable.tsum_finsetSum]
    · refine sum_congr rfl fun x hx => ?_
      have := (hcolExc x hx).mul_left (p x)
      rw [← this.tsum_eq]
      refine tsum_congr fun y => ?_
      split_ifs <;> simp
    · intro x hx
      refine ((hcolExc x hx).mul_left (p x)).summable.congr fun y => ?_
      split_ifs <;> simp
  -- capacity estimate
  have hms : ∀ x ∈ S, m ≤ p x := by
    intro x hx
    have hxS : E x.2 ≤ X := by
      have := (mem_product.1 hx).2
      simpa [BX] using this
    simp only [hpdef, moInitialI, hm]
    have hexp : Real.exp (-β * X) ≤ Real.exp (-β * E x.2) :=
      Real.exp_le_exp.2 (by nlinarith)
    rw [mul_div_assoc]
    exact mul_le_mul (hlam _) (div_le_div_of_nonneg_right hexp hZ.le)
      (div_nonneg (Real.exp_pos _).le hZ.le) (hlamMin.trans (hlam _))
  have hcap : ∀ x ∈ S, 0 ≤ 1 - ∑ y ∈ Gs, P y x := fun x _ => by
    have := sum_le_hasSum Gs (fun y _ => hn y x) (hcol x)
    linarith
  have hstep3 : m * ((S.card : ℝ) - Gs.card) ≤ ∑ x ∈ S, p x * (1 - ∑ y ∈ Gs, P y x) := by
    have hrows : ∑ x ∈ S, ∑ y ∈ Gs, P y x ≤ Gs.card := by
      rw [Finset.sum_comm]
      calc ∑ y ∈ Gs, ∑ x ∈ S, P y x ≤ ∑ _y ∈ Gs, (1 : ℝ) :=
            sum_le_sum fun y _ => sum_le_hasSum S (fun x _ => hn y x) (hrow y)
        _ = Gs.card := by simp
    calc m * ((S.card : ℝ) - Gs.card) ≤ m * ((S.card : ℝ) - ∑ x ∈ S, ∑ y ∈ Gs, P y x) :=
          mul_le_mul_of_nonneg_left (by linarith) hm0
      _ = ∑ x ∈ S, m * (1 - ∑ y ∈ Gs, P y x) := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.mul_sum]
          ring
      _ ≤ _ := sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hms x hx) (hcap x hx)
  have hcardS : (S.card : ℝ) = Fintype.card σ * moBathCountI E X := by
    simp only [S, Finset.card_product, Finset.card_univ, moBathCountI,
      Set.ncard_eq_toFinset_card _ (hFin X), BX]
    push_cast; ring
  have hcardG : (Gs.card : ℝ) = G.card * moBathCountI E (X + J + w) := by
    simp only [Gs, Finset.card_product, moBathCountI,
      Set.ncard_eq_toFinset_card _ (hFin (X + J + w)), BY]
    push_cast; ring
  unfold moExcitedFloorI
  rw [← hZdef, ← hm, ← hcardS, ← hcardG]
  calc m * ((S.card : ℝ) - Gs.card) ≤ _ := hstep3
    _ = ∑' y, r y := hstep2.symm
    _ ≤ _ := hstep1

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
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloorI β E G lamMin J w X)) ≤ T' :=
  (mo_temperature_of_excited_floor ε G hΔ hT' hGne hGround hGap hL
    ((mo_countable_excited_population_floor ε E lam G P hSum hβ hlamMin hlam hn hrow hcol
      hGround hTop hWork).trans hFinal.le)).2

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
  have hg : (0 : ℝ) < G.card := by exact_mod_cast hGne.card_pos
  have hd : (0 : ℝ) < Fintype.card σ := by nlinarith
  have hV : 0 < V := lt_of_lt_of_le hV₀ hV₀V
  have hgk : 0 < 3 * (G.card : ℝ) * κ := by positivity
  have hratio : 0 < 2 * (Fintype.card σ : ℝ) / (3 * G.card * κ) := by positivity
  have hℓ : 0 < Real.log (2 * Fintype.card σ / (3 * G.card * κ)) :=
    Real.log_pos ((one_lt_div hgk).2 hdg)
  have hDom := mo_dominance_of_extensive_free_energy hα hV₀ hV₀V hν0 hν1 hℓ hβ hc hg hlamMin
    hZ hlogZ hu₀ hGrow ht₀
  rw [← hE₀] at hDom
  set ℓ := Real.log (2 * Fintype.card σ / (3 * G.card * κ)) with hℓdef
  have hE0pos : 0 < E₀ := by
    rw [hE₀]
    unfold moPowerThreshold
    have : 0 < α * ν * (J + w) / ℓ := by positivity
    positivity
  -- counting gap `d N₀ - g N₁ ≥ d e^{S(E₀)}/3`
  have hTan := mo_power_entropy_tangent hα.le hV.le hν0.le hν1.le hE0pos hJw.le
  have hslope := mo_power_threshold_slope hα hV hν0 hν1 hJw hℓ
  rw [← hE₀] at hslope
  have hThr : (G.card : ℝ) * κ * Real.exp (α * ν * V ^ (1 - ν) * E₀ ^ (ν - 1) * (J + w)) ≤
      2 * Fintype.card σ / 3 := by
    apply le_of_eq
    rw [hslope, hℓdef, Real.exp_log hratio]
    field_simp
  have hgap : (Fintype.card σ : ℝ) * Real.exp (moPowerEntropy α V ν E₀) / 3 ≤
      (Fintype.card σ : ℝ) * N₀ - (G.card : ℝ) * N₁ := by
    have h1 : (G.card : ℝ) * N₁ ≤ G.card * κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hUp hg.le
    have h2 : (G.card : ℝ) * κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))) ≤
        G.card * κ * Real.exp (α * ν * V ^ (1 - ν) * E₀ ^ (ν - 1) * (J + w)) *
          Real.exp (moPowerEntropy α V ν E₀) := by
      rw [mul_assoc ((G.card : ℝ) * κ), ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    have h3 : (G.card : ℝ) * κ * Real.exp (α * ν * V ^ (1 - ν) * E₀ ^ (ν - 1) * (J + w)) *
          Real.exp (moPowerEntropy α V ν E₀) ≤
        2 * Fintype.card σ / 3 * Real.exp (moPowerEntropy α V ν E₀) :=
      mul_le_mul_of_nonneg_right hThr (Real.exp_pos _).le
    have h4 : (Fintype.card σ : ℝ) * Real.exp (moPowerEntropy α V ν E₀) ≤
        Fintype.card σ * N₀ := mul_le_mul_of_nonneg_left hLow hd.le
    linarith
  -- temperature bound `T' ≥ Δ/(β E₀ - S(E₀) + log(3Z/(g λ_min)))`
  let L : ℝ := lamMin * Fintype.card σ / (3 * Z) *
    Real.exp (moPowerEntropy α V ν E₀ - β * E₀)
  have hLpos : 0 < L := by positivity
  have hLle : L ≤ lamMin * Real.exp (-β * E₀) / Z *
      ((Fintype.card σ : ℝ) * N₀ - (G.card : ℝ) * N₁) := by
    calc L = lamMin * Real.exp (-β * E₀) / Z *
          (Fintype.card σ * Real.exp (moPowerEntropy α V ν E₀) / 3) := by
          simp only [L]
          rw [show moPowerEntropy α V ν E₀ - β * E₀ = moPowerEntropy α V ν E₀ + -β * E₀ by ring,
            Real.exp_add]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap
          (div_nonneg (mul_nonneg hlamMin.le (Real.exp_pos _).le) hZ.le)
  have hres := mo_temperature_of_excited_floor ε G hΔ hT' hGne hGround hGap hLpos
    (hLle.trans hFloor)
  have hlog : Real.log ((Fintype.card σ : ℝ) / (G.card * L)) =
      β * E₀ - moPowerEntropy α V ν E₀ + Real.log (3 * Z / (G.card * lamMin)) := by
    have heq : (Fintype.card σ : ℝ) / (G.card * L) =
        3 * Z / (G.card * lamMin) * Real.exp (β * E₀ - moPowerEntropy α V ν E₀) := by
      simp only [L]
      rw [show β * E₀ - moPowerEntropy α V ν E₀ = -(moPowerEntropy α V ν E₀ - β * E₀) by ring,
        Real.exp_neg]
      have := (Real.exp_pos (moPowerEntropy α V ν E₀ - β * E₀)).ne'
      field_simp
    rw [heq, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hlog] at hres
  obtain ⟨hDpos, hT⟩ := hres
  -- time law
  set p : ℝ := 1 / (1 - ν) with hpdef
  have hp : 0 ≤ p := by rw [hpdef]; exact div_nonneg zero_le_one (by linarith)
  have h1 : Δ / (2 * β * E₀) ≤ Δ / (β * E₀ - moPowerEntropy α V ν E₀ +
      Real.log (3 * Z / (G.card * lamMin))) :=
    div_le_div_of_nonneg_left hΔ.le hDpos (by linarith)
  have hinner : α * ν * (J + w) / ℓ ≤ 2 * α * u * t / ℓ := by
    refine div_le_div_of_nonneg_right ?_ hℓ.le
    have : α * ν * (J + w) ≤ α * (J + w) := by
      have := mul_le_mul_of_nonneg_left hν1.le hα.le
      nlinarith
    nlinarith
  have hE0le : E₀ ≤ (v * t) ^ D * (2 * α * u * t / ℓ) ^ p := by
    rw [hE₀]
    unfold moPowerThreshold
    rw [← hpdef]
    have hc' : 0 ≤ α * ν * (J + w) / ℓ := by positivity
    exact mul_le_mul hVol (Real.rpow_le_rpow hc' hinner hp) (Real.rpow_nonneg hc' _)
      (pow_nonneg (by positivity) _)
  have h2 : Δ / (2 * β * ((v * t) ^ D * (2 * α * u * t / ℓ) ^ p)) ≤ Δ / (2 * β * E₀) :=
    div_le_div_of_nonneg_left hΔ.le (by positivity)
      (mul_le_mul_of_nonneg_left hE0le (by positivity))
  have hbase : 0 ≤ 2 * α * u / ℓ := by positivity
  have h3 : Δ / (2 * β * v ^ D * (2 * α * u / ℓ) ^ p) * t ^ (-((D : ℝ) + p)) =
      Δ / (2 * β * ((v * t) ^ D * (2 * α * u * t / ℓ) ^ p)) := by
    rw [mul_pow, show 2 * α * u * t / ℓ = 2 * α * u / ℓ * t by ring,
      Real.mul_rpow hbase ht.le, Real.rpow_neg ht.le, Real.rpow_add ht, Real.rpow_natCast]
    have : 0 < t ^ p := Real.rpow_pos_of_pos ht p
    have : 0 < (2 * α * u / ℓ) ^ p := Real.rpow_pos_of_pos (by positivity) p
    field_simp
  rw [h3]
  exact h2.trans (h1.trans hT)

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
  have hFloor := (mo_countable_excited_population_floor ε E lam G P (X := E₀) hSum hβ.le
    hlamMin.le hlam hn hrow hcol hGround hTop hWork).trans hFinal.le
  unfold moExcitedFloorI at hFloor
  exact mo_abstract_power_entropy_eventual_time_bound ε G D hβ hΔ hT' hlamMin hGne hGround hGap
    (moBathPartitionI_pos hSum) hFloor hα hν0 hν1 hJw hκ hdg hE₀ hLow
    (by rw [add_assoc]; exact hUp) ht hv hu hVol hWorkTime hJTime hc hlogZ hV₀ hV₀V hu₀ hGrow ht₀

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
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hν0 : 0 < ν := by rw [hνD]; positivity
  have hν1 : ν < 1 := by
    rw [hνD, div_lt_one (by positivity)]
    linarith
  have hp : 1 / (1 - ν) = (D : ℝ) + 1 := by
    rw [hνD]
    field_simp
    ring
  have key := mo_countable_power_entropy_eventual_time_bound ε E lam G P D hSum hβ hΔ hT'
    hlamMin hlam hn hrow hcol hGne hGround hGap hTop hWork hFinal hα hν0 hν1 hJw hκ hdg hE₀ hLow
    hUp ht hv hu hVol hWorkTime hJTime hc hlogZ hV₀ hV₀V hu₀ hGrow ht₀
  rw [hp, show (D : ℝ) + ((D : ℝ) + 1) = 2 * D + 1 by ring] at key
  exact key

omit [Fintype σ] in
/-- `|⟨y|U|x⟩| = |⟨x|U⁻¹|y⟩|` for a unitary on `ℓ²`. -/
theorem mo_l2_entry_norm_symm [DecidableEq ι]
    (U : lp (fun _ : σ × ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => ℂ) 2) (y x : σ × ι) :
    ‖(U (lp.single 2 x (1 : ℂ))) y‖ = ‖(U.symm (lp.single 2 y (1 : ℂ))) x‖ := by
  have h1 : (U (lp.single 2 x (1 : ℂ))) y =
      inner ℂ (lp.single 2 y (1 : ℂ)) (U (lp.single 2 x (1 : ℂ))) := by
    rw [lp.inner_single_left]; simp
  have h2 : (U.symm (lp.single 2 y (1 : ℂ))) x =
      inner ℂ (lp.single 2 x (1 : ℂ)) (U.symm (lp.single 2 y (1 : ℂ))) := by
    rw [lp.inner_single_left]; simp
  rw [h1, h2, ← U.inner_map_eq_flip, ← inner_conj_symm, RCLike.norm_conj]

omit [Fintype σ] in
/-- **A unitary on `ℓ²(σ × ι)` gives a doubly stochastic transition**: `P_{yx} = |⟨y|U|x⟩|²`
has every row and every column summing to one. -/
theorem mo_l2_transition_doubly_stochastic [DecidableEq ι]
    (U : lp (fun _ : σ × ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => ℂ) 2) :
    (∀ y x, 0 ≤ moL2Transition U y x) ∧
      (∀ y, HasSum (fun x => moL2Transition U y x) 1) ∧
      (∀ x, HasSum (fun y => moL2Transition U y x) 1) := by
  have hcolumn : ∀ (W : lp (fun _ : σ × ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => ℂ) 2) (x : σ × ι),
      HasSum (fun y => ‖(W (lp.single 2 x (1 : ℂ))) y‖ ^ 2) 1 := by
    intro W x
    have h := lp.hasSum_norm (p := 2) (by norm_num) (W (lp.single 2 x (1 : ℂ)))
    rw [W.norm_map, lp.norm_single (by norm_num)] at h
    simpa [Real.rpow_two] using h
  refine ⟨fun y x => by unfold moL2Transition; positivity, fun y => ?_, fun x => hcolumn U x⟩
  have := hcolumn U.symm y
  unfold moL2Transition
  simpa only [mo_l2_entry_norm_symm U] using this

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
  obtain ⟨hn, hrow, hcol⟩ := mo_l2_transition_doubly_stochastic U
  refine mo_countable_radiation_eventual_time_bound ε E lam G (moL2Transition U) D hD hνD
    hSum hβ hΔ hT' hlamMin hlam hn hrow hcol hGne hGround hGap hTop ?_ hFinal hα hJw hκ hdg hE₀
    hLow hUp ht hv hu hVol hWorkTime hJTime hc hlogZ hV₀ hV₀V hu₀ hGrow ht₀
  intro y x hne
  by_contra hlt
  apply hne
  unfold moL2Transition
  rw [hCap y x (lt_of_not_ge hlt)]
  simp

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
  have hV0 : 0 < V := by linarith
  have hS : ∀ X, 0 ≤ X → 0 ≤ moPowerEntropy α V ν X := fun X hX => by
    unfold moPowerEntropy; positivity
  -- the level set below `X ≥ 0` is `{0, …, ⌊e^{S(X)}⌋₊}`
  have hset : ∀ X, 0 ≤ X → {k | moPowerBathEnergyN α V ν k ≤ X} =
      ↑(range (⌊Real.exp (moPowerEntropy α V ν X)⌋₊ + 1)) := by
    intro X hX
    ext k
    simp only [Set.mem_ofPred_eq, coe_range, Set.mem_Iio, moPowerBathEnergyN]
    rw [mo_power_level_le_iff hα hV0 hν0 hX k, Nat.lt_succ_iff,
      Nat.le_floor_iff (Real.exp_pos _).le]
  have hnn : ∀ k, 0 ≤ moPowerBathEnergyN α V ν k := fun k => by
    unfold moPowerBathEnergyN
    have : 0 ≤ Real.log (k : ℝ) / (α * V) :=
      div_nonneg (Real.log_natCast_nonneg k) (by positivity)
    positivity
  have hFin : ∀ X, {k | moPowerBathEnergyN α V ν k ≤ X}.Finite := by
    intro X
    refine (Set.Finite.subset (s := {k | moPowerBathEnergyN α V ν k ≤ max X 0}) ?_ ?_)
    · rw [hset _ (le_max_right _ _)]; exact Finset.finite_toSet _
    · intro k hk
      exact (show moPowerBathEnergyN α V ν k ≤ X from hk).trans (le_max_left _ _)
  -- partition function
  set c := moPowerBathRate α β ν * V with hc
  have hc0 : 0 ≤ c := by
    have := mo_power_gain_le hα hβ hν0 hν1 (le_refl 0)
    rw [Real.zero_rpow (one_div_pos.2 hν0).ne'] at this
    rw [hc]
    nlinarith
  let f : ℕ → ℝ := fun m => Real.exp (-β * moPowerBathEnergyN α V ν m)
  have hterm : ∀ i : ℕ, f (i + 1) ≤ Real.exp c * (1 / ((i : ℝ) + 1) ^ 2) := by
    intro i
    have hk : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    set s := Real.log ((i : ℝ) + 1) with hs
    have hs0 : 0 ≤ s := Real.log_nonneg (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hy : 0 ≤ s / (α * V) := div_nonneg hs0 (by positivity)
    have hg := mul_le_mul_of_nonneg_right (mo_power_gain_le hα hβ hν0 hν1 hy) hV0.le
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
  have hpart : ∀ n, ∑ i ∈ range n, f (i + 1) ≤ Real.exp c * 2 := by
    intro n
    calc _ ≤ ∑ i ∈ range n, Real.exp c * (1 / ((i : ℝ) + 1) ^ 2) :=
          sum_le_sum fun i _ => hterm i
      _ = Real.exp c * ∑ i ∈ range n, 1 / ((i : ℝ) + 1) ^ 2 := by rw [mul_sum]
      _ ≤ Real.exp c * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have := mo_inv_sq_sum_le n
          have : 0 ≤ 1 / (n : ℝ) := by positivity
          linarith
  have hf0 : ∀ n, 0 ≤ f (n + 1) := fun n => (Real.exp_pos _).le
  have hshift : Summable fun i => f (i + 1) := summable_of_sum_range_le hf0 hpart
  have hSum : Summable f := (summable_nat_add_iff 1).1 hshift
  refine ⟨hFin, hSum, fun X hX => ?_, ?_⟩
  · have hcount : (moBathCountI (moPowerBathEnergyN α V ν) X : ℝ) =
        ⌊Real.exp (moPowerEntropy α V ν X)⌋₊ + 1 := by
      unfold moBathCountI
      rw [hset X hX, Set.ncard_coe_finset, card_range]
      push_cast; ring
    rw [hcount]
    have hx1 : 1 ≤ Real.exp (moPowerEntropy α V ν X) := Real.one_le_exp (hS X hX)
    refine ⟨(Nat.lt_floor_add_one _).le, ?_⟩
    have := Nat.floor_le (Real.exp_pos (moPowerEntropy α V ν X)).le
    linarith
  · have hZ : moBathPartitionI β (moPowerBathEnergyN α V ν) ≤ 3 * Real.exp c := by
      have heq : moBathPartitionI β (moPowerBathEnergyN α V ν) = f 0 + ∑' i, f (i + 1) :=
        hSum.tsum_eq_zero_add
      have h0 : f 0 = 1 := by
        simp [f, moPowerBathEnergyN, Real.zero_rpow (inv_ne_zero hν0.ne')]
      have htail : ∑' i, f (i + 1) ≤ Real.exp c * 2 := Real.tsum_le_of_sum_range_le hf0 hpart
      have h1 : 1 ≤ Real.exp c := Real.one_le_exp hc0
      rw [heq, h0]
      linarith
    have hZpos : 0 < moBathPartitionI β (moPowerBathEnergyN α V ν) :=
      moBathPartitionI_pos (ι := ℕ) hSum
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    calc _ ≤ Real.log (3 * Real.exp c) := Real.log_le_log hZpos hZ
      _ = c + Real.log 3 := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring
      _ ≤ _ := by rw [hc]; nlinarith

end CountableBath

end Coelestis.Thermodynamics
