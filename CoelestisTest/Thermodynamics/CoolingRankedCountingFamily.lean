import Coelestis.Thermodynamics.CoolingRankedCountingFamily

/-! Tests for `CoolingRankedCountingFamily` (TH-35, round 5). -/

set_option autoImplicit false
open Finset
namespace Coelestis.Thermodynamics

/-! Joint witness for `mo_ranked_excited_population_floor`: qubit (ground `false`, excited energy
`1 = J`), one bath level at energy `0`, `β = 1`, populations `1/2` (`λ_min = λ_max = 1/2`),
identity protocol, `w = 0`, `X = 0`. Known answer: `|Q_0| = 2`, so the floor is
`1/2 · (2 - 1·1) = 1/2`, equal to the exact final excited population. -/

private noncomputable def rkε : Bool → ℝ := fun b => if b then 1 else 0
private def rkE : Fin 1 → ℝ := fun _ => 0
private noncomputable def rkLam : Bool → ℝ := fun _ => 1 / 2
private def rkG : Finset Bool := {false}

private lemma rk_Z : moBathPartition 1 rkE = 1 := by simp [moBathPartition, rkE]

private lemma rk_card : (moRankedSet 1 rkLam rkE (1 / 2) 0).card = 2 := by
  have : moRankedSet 1 rkLam rkE (1 / 2) 0 = univ := by
    refine filter_true_of_mem fun x _ => ?_
    simp [moInitial, rk_Z, rkLam, rkE]
  rw [this]
  simp

private lemma rk_floor :
    (1 / 2 : ℝ) * Real.exp (-1 * 0) / moBathPartition 1 rkE *
        (((moRankedSet 1 rkLam rkE (1 / 2) 0).card : ℝ) -
          (rkG.card : ℝ) * moBathCount rkE (0 + (1 + Real.log ((1 / 2) / (1 / 2)) / 1) + 0)) ≤
      moFinalExcited 1 rkLam rkE rkG (1 : Matrix (Bool × Fin 1) (Bool × Fin 1) ℝ) :=
  mo_ranked_excited_population_floor rkε rkE rkLam rkG 1 one_pos (by norm_num)
    (fun _ => le_rfl) (fun _ => le_rfl)
    (fun y x => by rw [Matrix.one_apply]; split_ifs <;> norm_num)
    (fun y => by simp [Matrix.one_apply])
    (fun x => by simp [Matrix.one_apply])
    (fun s hs => by simp [rkG] at hs; simp [rkε, hs])
    (fun s => by unfold rkε; split_ifs <;> norm_num)
    (fun y x hne => by
      rw [Matrix.one_apply] at hne
      split_ifs at hne with h
      · rw [h]; simp
      · exact absurd rfl hne)

/-- Known answer: the ranked floor of the witness equals `1/2`. -/
example :
    (1 / 2 : ℝ) * Real.exp (-1 * 0) / moBathPartition 1 rkE *
        (((moRankedSet 1 rkLam rkE (1 / 2) 0).card : ℝ) -
          (rkG.card : ℝ) * moBathCount rkE (0 + (1 + Real.log ((1 / 2) / (1 / 2)) / 1) + 0)) =
      1 / 2 := by
  rw [rk_card, rk_Z]
  simp [rkG, moBathCount, rkE]
  norm_num

/-- Known answer for the square-root bath (`α = V = 1`, levels `0, 1, 2`): energies
`0, 0, (ln 2)²`, so `N(0) = 2`. -/
example : moBathCount (moSqrtBathEnergy 1 1 2) 0 = 2 := by
  have : univ.filter (fun k : Fin 3 => moSqrtBathEnergy 1 1 2 k ≤ 0) = {0, 1} := by
    ext k
    fin_cases k
    · simp [moSqrtBathEnergy]
    · simp [moSqrtBathEnergy]
    · simp [moSqrtBathEnergy]
      norm_num
  rw [moBathCount, this]
  rfl

/-- Family witness: `α = β = V = δ = ℓ = 1` satisfies `α² δ/(2ℓ) = 1/2 ≤ V`, so all three bath
hypotheses hold for the bath with `⌊e⌋₊ + 1 = 3` levels. -/
example :
    Real.exp (moPowerEntropy 1 1 (1 / 2) (moPowerThreshold 1 1 (1 / 2) 1 1)) ≤
        moBathCount (moSqrtBathEnergy 1 1 ⌊Real.exp (1 ^ 2)⌋₊) (moPowerThreshold 1 1 (1 / 2) 1 1) ∧
      (moBathCount (moSqrtBathEnergy 1 1 ⌊Real.exp (1 ^ 2)⌋₊)
          (moPowerThreshold 1 1 (1 / 2) 1 1 + 1) : ℝ) ≤
        2 * Real.exp (moPowerEntropy 1 1 (1 / 2) (moPowerThreshold 1 1 (1 / 2) 1 1 + 1)) ∧
      Real.log (moBathPartition 1 (moSqrtBathEnergy 1 1 ⌊Real.exp (1 ^ 2)⌋₊)) ≤
        (1 ^ 2 / 1 + Real.log 3) * 1 :=
  mo_sqrt_bath_family one_pos one_pos le_rfl one_pos one_pos (by norm_num)

/-- Known answer: the threshold entropy for `α = V = δ = ℓ = 1` is `1/2`. -/
example : moPowerEntropy 1 1 (1 / 2) (moPowerThreshold 1 1 (1 / 2) 1 1) = 1 / 2 := by
  rw [mo_sqrt_threshold_entropy one_pos one_pos one_pos one_pos]
  norm_num

/-- The round-4 eventual time law goes through with the paper's shift
`ξ = J + T ln(λ_max/λ_min) + w`: instantiate `J ↦ J + T ln(λ_max/λ_min)`. The top-energy bound
still holds because `λ_min ≤ λ_max`; only `J ≤ u t` becomes `J + T ln(λ_max/λ_min) ≤ u t`, and
`E₀`, `hLow`, `hUp`, `hGrow` are taken at `ξ`. The conclusion's constants are unchanged. -/
example {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) (P : Matrix (σ × ι) (σ × ι) ℝ)
    {β Δ J w lamMin lamMax T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hMinMax : lamMin ≤ lamMax)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, ∑ x, P y x = 1) (hcol : ∀ x, ∑ y, P y x = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, P y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w)
    (hFinal : moFinalExcited β lam E G P = moGibbsExcited ε G T')
    (hα : 0 < α) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hJw : 0 < J + Real.log (lamMax / lamMin) / β + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + Real.log (lamMax / lamMin) / β + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCount E E₀)
    (hUp : (moBathCount E (E₀ + (J + Real.log (lamMax / lamMin) / β + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + Real.log (lamMax / lamMin) / β + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u)
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u * t)
    (hJTime : J + Real.log (lamMax / lamMin) / β ≤ u * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartition β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀)
    (hGrow : u₀ * t ≤ J + Real.log (lamMax / lamMin) / β + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ (1 / (1 - ν))) *
      t ^ (-((D : ℝ) + 1 / (1 - ν))) ≤ T' := by
  have hL : 0 ≤ Real.log (lamMax / lamMin) / β :=
    div_nonneg (Real.log_nonneg ((one_le_div hlamMin).2 hMinMax)) hβ.le
  exact mo_power_entropy_eventual_time_bound ε E lam G P (J := J + Real.log (lamMax / lamMin) / β)
    D hβ hΔ hT' hlamMin hlam hn hrow hcol hGne hGround hGap (fun s => (hTop s).trans
      (le_add_of_nonneg_right hL)) hWork hFinal hα hν0 hν1 hJw hκ hdg hE₀ hLow hUp ht hv hu hVol
    hWorkTime hJTime hc hlogZ hV₀ hV₀V hu₀ hGrow ht₀

end Coelestis.Thermodynamics
