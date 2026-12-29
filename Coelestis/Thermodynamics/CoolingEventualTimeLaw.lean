import Coelestis.Thermodynamics.CoolingPowerEntropyTimeLaw

/-!
# TH-35 · Eventual inverse-power cooling-time law without the dominance premise

The time law of `CoolingPowerEntropyTimeLaw` (Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017),
doi 10.1038/ncomms14538; arXiv:1412.3828v4, Eq. (14)) assumed the large-time premise
`hDom : log(3 Z_B/(g λ_min)) - S(E₀) ≤ β E₀`. This module derives that premise for all
`t ≥ t₀`, with an explicit `t₀`, and restates the time law without it.

Setting. Everything of `mo_power_entropy_time_bound` except `hDom`, plus:
* Extensive canonical free energy: `log Z_B ≤ c V` with a constant `c ≥ 0`. In the paper's notation
  `f_can = -(T/V) log Z_B` (main-text assumption (v), Supplementary eq. (24)), so this says
  `f_can ≥ -c T`, a lower bound on the canonical free-energy density that does not depend on `V`.
  The paper recalls that `f_can` is independent of `V` for large baths; this is the one-sided form
  of that statement that the large-`t` step uses.
* A minimal bath volume `0 < V₀ ≤ V` (the bath does not shrink below its initial size).
* Growing transition range: `u₀ t ≤ J + w` with `u₀ > 0`. Since the work-cap condition `hWork`
  stays true when `w` is enlarged, the choice `w = u t` (the maximal work available in time `t`,
  Eq. (13)) always gives this with `u₀ = u`; the bridge bounds `hLow`, `hUp` are then required at
  the corresponding threshold `E₀`.

With `A = c + max(log(3/(g λ_min)), 0)/V₀` and `ℓ = log(2d/(3gκ))`, the onset time is
`t₀ = ℓ/(α ν u₀) · (A/β)^{1-ν}`, which is independent of `t`, `V`, `w` and `J`. For `t ≥ t₀`:
`β E₀ ≥ A V ≥ log Z_B + log(3/(g λ_min))`, and `S(E₀) ≥ 0`, which gives `hDom`.

Results.
* `mo_dominance_of_extensive_free_energy`: the inequality `hDom` for `t ≥ t₀`, for any partition
  value `Z > 0` with `log Z ≤ c V`.
* `mo_power_entropy_eventual_time_bound`: `T' ≥ Δ/(2 β v^D (2 α u/ℓ)^p) · t^{-(D+p)}`,
  `p = 1/(1-ν)`, for `t ≥ t₀`, with no dominance premise.
* `mo_radiation_eventual_time_bound`: for `ν = D/(D+1)`, `T' ≥ c' t^{-(2D+1)}` for `t ≥ t₀`
  (the Eq. (14) form).

Proof sketch. `t ≥ t₀` gives `α ν (J+w)/ℓ ≥ α ν u₀ t/ℓ ≥ (A/β)^{1-ν}`; raising to `p = 1/(1-ν)`
gives `E₀ = V (α ν (J+w)/ℓ)^p ≥ V A/β`. Then `β E₀ ≥ c V + (V/V₀) max(K, 0) ≥ log Z_B + K` with
`K = log(3/(g λ_min))`, and `log(3 Z_B/(g λ_min)) = log Z_B + K`.

Differences from the paper: the paper writes "in the large t limit" and keeps only leading terms;
here the onset time is explicit and the constants `2` and `2^p` of the round-3 time law remain.
The bound `log Z_B ≤ c V` is our explicit form of the paper's V-independent `f_can`. Catalogue
id: TH-35.
-/

set_option autoImplicit false
open Finset
namespace Coelestis.Thermodynamics

/-- Dominance rate `A = c + max(log(3/(g λ_min)), 0)/V₀`. -/
noncomputable def moDomRate (c g lamMin V₀ : ℝ) : ℝ :=
  c + max (Real.log (3 / (g * lamMin))) 0 / V₀

/-- Explicit onset time `t₀ = ℓ/(α ν u₀) · (A/β)^{1-ν}`. -/
noncomputable def moDomTime (α ν u₀ ℓ β A : ℝ) : ℝ :=
  ℓ / (α * ν * u₀) * (A / β) ^ (1 - ν)

/-- For `t ≥ t₀`, the leading term `β E₀` dominates `log(3 Z/(g λ_min)) - S(E₀)`, given an
extensive bound `log Z ≤ c V` and `u₀ t ≤ ξ`. -/
theorem mo_dominance_of_extensive_free_energy {α V V₀ ν ξ ℓ β c g lamMin Z u₀ t : ℝ}
    (hα : 0 < α) (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hν0 : 0 < ν) (hν1 : ν < 1) (hℓ : 0 < ℓ)
    (hβ : 0 < β) (hc : 0 ≤ c) (hg : 0 < g) (hlamMin : 0 < lamMin) (hZ : 0 < Z)
    (hlogZ : Real.log Z ≤ c * V) (hu₀ : 0 < u₀) (hξ : u₀ * t ≤ ξ)
    (ht₀ : moDomTime α ν u₀ ℓ β (moDomRate c g lamMin V₀) ≤ t) :
    Real.log (3 * Z / (g * lamMin)) -
        moPowerEntropy α V ν (moPowerThreshold α V ν ξ ℓ) ≤
      β * moPowerThreshold α V ν ξ ℓ := by
  set A := moDomRate c g lamMin V₀ with hAdef
  set K := Real.log (3 / (g * lamMin)) with hKdef
  have hV : 0 < V := lt_of_lt_of_le hV₀ hV₀V
  have hA : 0 ≤ A := by
    rw [hAdef, moDomRate]
    have : 0 ≤ max K 0 / V₀ := div_nonneg (le_max_right _ _) hV₀.le
    linarith
  have hανu : 0 < α * ν * u₀ := by positivity
  have hk : 0 < ℓ / (α * ν * u₀) := div_pos hℓ hανu
  set p : ℝ := 1 / (1 - ν) with hpdef
  have hp : 0 ≤ p := div_nonneg zero_le_one (by linarith)
  have hAβ : 0 ≤ A / β := div_nonneg hA hβ.le
  -- step 1: `(A/β)^{1-ν} ≤ α ν u₀ t / ℓ`
  have h1 : (A / β) ^ (1 - ν) ≤ α * ν * (u₀ * t) / ℓ := by
    have : (A / β) ^ (1 - ν) * (ℓ / (α * ν * u₀)) ≤ t := by
      rw [mul_comm]; exact ht₀
    rw [← le_div_iff₀ hk] at this
    calc (A / β) ^ (1 - ν) ≤ t / (ℓ / (α * ν * u₀)) := this
      _ = α * ν * (u₀ * t) / ℓ := by field_simp
  -- step 2: `α ν u₀ t / ℓ ≤ α ν ξ / ℓ`
  have h2 : α * ν * (u₀ * t) / ℓ ≤ α * ν * ξ / ℓ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hξ (by positivity)) hℓ.le
  -- step 3: `A/β ≤ (α ν ξ/ℓ)^p`
  have h3 : A / β ≤ (α * ν * ξ / ℓ) ^ p := by
    have hpow : ((A / β) ^ (1 - ν)) ^ p = A / β := by
      rw [← Real.rpow_mul hAβ, hpdef, show (1 - ν) * (1 / (1 - ν)) = 1 by
        field_simp [show (1 - ν) ≠ 0 by linarith], Real.rpow_one]
    calc A / β = ((A / β) ^ (1 - ν)) ^ p := hpow.symm
      _ ≤ (α * ν * ξ / ℓ) ^ p :=
          Real.rpow_le_rpow (Real.rpow_nonneg hAβ _) (h1.trans h2) hp
  -- step 4: `β E₀ ≥ A V ≥ log Z + K`
  have hE : V * A ≤ β * moPowerThreshold α V ν ξ ℓ := by
    rw [moPowerThreshold, ← hpdef]
    have := mul_le_mul_of_nonneg_left h3 hV.le
    calc V * A = β * (V * (A / β)) := by field_simp
      _ ≤ β * (V * (α * ν * ξ / ℓ) ^ p) := mul_le_mul_of_nonneg_left this hβ.le
  have hKV : max K 0 ≤ V * (max K 0 / V₀) := by
    rw [mul_div_assoc', le_div_iff₀ hV₀, mul_comm V]
    exact mul_le_mul_of_nonneg_left hV₀V (le_max_right _ _)
  have hAV : Real.log Z + K ≤ V * A := by
    rw [hAdef, moDomRate, mul_add]
    have := le_max_left K 0
    nlinarith
  have hsplit : Real.log (3 * Z / (g * lamMin)) = Real.log Z + K := by
    rw [hKdef, show 3 * Z / (g * lamMin) = Z * (3 / (g * lamMin)) by ring,
      Real.log_mul hZ.ne' (by positivity)]
  have ht0' : 0 ≤ moDomTime α ν u₀ ℓ β A := by
    unfold moDomTime
    exact mul_nonneg hk.le (Real.rpow_nonneg hAβ _)
  have ht0 : 0 ≤ t := ht0'.trans ht₀
  have hξ0 : 0 ≤ ξ := le_trans (mul_nonneg hu₀.le ht0) hξ
  have hS : 0 ≤ moPowerEntropy α V ν (moPowerThreshold α V ν ξ ℓ) := by
    unfold moPowerEntropy moPowerThreshold
    have : 0 ≤ α * ν * ξ / ℓ := by positivity
    positivity
  rw [hsplit]
  linarith

section EventualTimeLaw

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- Eventual inverse-power cooling-time law, general `ν` (Masanes–Oppenheim Eq. (14) form):
for `t ≥ t₀`, `T' ≥ Δ/(2 β v^D (2 α u/ℓ)^p) · t^{-(D+p)}`, `p = 1/(1-ν)`, with the dominance
premise derived from `log Z_B ≤ c V`, `V₀ ≤ V` and `u₀ t ≤ J + w`. -/
theorem mo_power_entropy_eventual_time_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) (P : Matrix (σ × ι) (σ × ι) ℝ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, ∑ x, P y x = 1) (hcol : ∀ x, ∑ y, P y x = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, P y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w)
    (hFinal : moFinalExcited β lam E G P = moGibbsExcited ε G T')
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
  have hg : (0 : ℝ) < G.card := by exact_mod_cast hGne.card_pos
  have hgk : 0 < 3 * (G.card : ℝ) * κ := by positivity
  have hℓ : 0 < Real.log (2 * Fintype.card σ / (3 * G.card * κ)) :=
    Real.log_pos ((one_lt_div hgk).2 hdg)
  have hDom := mo_dominance_of_extensive_free_energy hα hV₀ hV₀V hν0 hν1 hℓ hβ hc hg hlamMin
    (moBathPartition_pos β E) hlogZ hu₀ hGrow ht₀
  rw [← hE₀] at hDom
  exact mo_power_entropy_time_bound ε E lam G P D hβ hΔ hT' hlamMin hlam hn hrow hcol hGne
    hGround hGap hTop hWork hFinal hα (lt_of_lt_of_le hV₀ hV₀V) hν0 hν1 hJw hκ hdg hE₀ hLow hUp
    ht hv hu hVol hWorkTime hJTime hDom

/-- Eventual radiation time law (`ν = D/(D+1)`, Masanes–Oppenheim Eq. (14)): for `t ≥ t₀`,
`T' ≥ Δ/(2 β v^D (2 α u/ℓ)^{D+1}) · t^{-(2D+1)}`, with no dominance premise. -/
theorem mo_radiation_eventual_time_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) (P : Matrix (σ × ι) (σ × ι) ℝ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, ∑ x, P y x = 1) (hcol : ∀ x, ∑ y, P y x = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, P y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w)
    (hFinal : moFinalExcited β lam E G P = moGibbsExcited ε G T')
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
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hν0 : 0 < ν := by rw [hνD]; positivity
  have hν1 : ν < 1 := by
    rw [hνD, div_lt_one (by positivity)]
    linarith
  have hg : (0 : ℝ) < G.card := by exact_mod_cast hGne.card_pos
  have hgk : 0 < 3 * (G.card : ℝ) * κ := by positivity
  have hℓ : 0 < Real.log (2 * Fintype.card σ / (3 * G.card * κ)) :=
    Real.log_pos ((one_lt_div hgk).2 hdg)
  have hDom := mo_dominance_of_extensive_free_energy hα hV₀ hV₀V hν0 hν1 hℓ hβ hc hg hlamMin
    (moBathPartition_pos β E) hlogZ hu₀ hGrow ht₀
  rw [← hE₀] at hDom
  exact mo_radiation_time_bound ε E lam G P D hD hνD hβ hΔ hT' hlamMin hlam hn hrow hcol hGne
    hGround hGap hTop hWork hFinal hα (lt_of_lt_of_le hV₀ hV₀V) hJw hκ hdg hE₀ hLow hUp ht hv hu
    hVol hWorkTime hJTime hDom

end EventualTimeLaw

end Coelestis.Thermodynamics
