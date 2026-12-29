import Coelestis.Thermodynamics.CoolingRealLineUnitary
/-!
# TH-35 · The Masanes–Oppenheim time law in the real-line weight model

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4,
main-text eq. (14) = Suppl. eq. (60): for a radiation bath (`ν = D/(D+1)`) whose volume and
work grow at most linearly in time (arXiv v4 eqs. (12)–(13)),
`T' ≥ const · t^{-(2D+1)}`.

**What this module adds.** Rounds 3–4 prove the time law for a doubly stochastic transition `P`
(TH-35.8–TH-35.11), and rounds 8–11 transfer it to unitary, cyclic and integer-ladder weight models by
reducing to such a `P`. Rounds 14–18 prove the counting floor and the final-temperature bound in
the paper's own weight model (real-line weight `L²(ℝ)`, displacement measure
`U = ∫ A_t ⊗ T_t dν(t)`, arbitrary weight state of infinite rank, `U` unitary), but there the
output is an integral over momenta and no finite `P` exists. The time law is stated here for
that model.

**Route.** The round-3/4 argument uses the protocol only through one inequality: the counting
floor at the threshold energy `E₀` is at most the final excited population. So the time law is
first proved from that inequality alone (`mo_floor_power_entropy_eventual_time_bound`,
`mo_floor_radiation_eventual_time_bound`), with the same bath, threshold and access hypotheses as
TH-35.10/TH-35.11. Round 17's floor for the measure protocol (TH-35.34) and for finitely many real
displacements (TH-35.32) then gives the time law in those models. The unitarity hypothesis is
stated on `U` itself, as norm preservation on `ℂ^{σ×ι} ⊗ L²(ℝ)`, and converted to "every `u_ξ` is
unitary" by round 18's `mo_meas_unitary_iff`.

**Hypotheses.** Finite system `σ` with ground set `G` (energy 0), gap `Δ`, top energy `J`; finite
bath `ι` initially Gibbs at `β > 0`; `ρ_S ≥ λ_min • 1`, `λ_min > 0`; weight state
`Σ_j p_j |ψ_j⟩⟨ψ_j|` (`p_j ≥ 0`, `Σ p_j = 1`, `‖ψ_j‖ = 1`); `ν` s-finite, entries of `A`
`ν`-integrable; work cap in support form; final excited population Gibbs at `T'`. Bath:
power-law entropy `S = αV^{1-ν}E^ν` linked to the level count at `E₀` and `E₀ + J + w` by
`hLow`/`hUp` (slack `κ`), `log Z_B ≤ cV`, `V₀ ≤ V`. Access laws as premises (as in the paper):
`V ≤ (vt)^D`, `w ≤ ut`, `J ≤ ut`, `u₀ t ≤ J + w`, `t ≥ t₀`.

Not covered: an infinite-dimensional bath (the paper allows one, with finitely many levels below
each energy); the access laws are premises, as in the paper. Catalogue: TH-35 (proposals
TH-35.36–TH-35.40 in `B-TH35/catalog-draft.toml`). The proofs are our own.
-/

set_option autoImplicit false
open Finset Filter Topology MeasureTheory
open scoped Kronecker MatrixOrder ComplexOrder Matrix FourierTransform ENNReal
namespace Coelestis.Thermodynamics

section FloorTimeLaw

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Round-3 temperature bound from the floor inequality alone (no transition matrix). -/
theorem mo_floor_power_entropy_temperature_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    {β Δ J w lamMin T' α V ν κ E₀ : ℝ}
    (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hFloor : moExcitedFloor β E G lamMin J w E₀ ≤ moGibbsExcited ε G T')
    (hα : 0 < α) (hV : 0 < V) (hν0 : 0 < ν) (hν1 : ν < 1) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCount E E₀)
    (hUp : (moBathCount E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w)))) :
    0 < β * E₀ - moPowerEntropy α V ν E₀ +
        Real.log (3 * moBathPartition β E / (G.card * lamMin)) ∧
      Δ / (β * E₀ - moPowerEntropy α V ν E₀ +
        Real.log (3 * moBathPartition β E / (G.card * lamMin))) ≤ T' := by
  have hg : (0 : ℝ) < G.card := by exact_mod_cast hGne.card_pos
  have hd : (0 : ℝ) < Fintype.card σ := by nlinarith
  have hZ := moBathPartition_pos β E
  have hgap := mo_power_entropy_counting_gap E hd hg hκ hdg hα hV hν0 hν1 hJw hE₀ hLow hUp
  let L : ℝ := lamMin * Fintype.card σ / (3 * moBathPartition β E) *
    Real.exp (moPowerEntropy α V ν E₀ - β * E₀)
  have hLpos : 0 < L := by positivity
  have hLle : L ≤ moExcitedFloor β E G lamMin J w E₀ := by
    unfold moExcitedFloor
    rw [add_assoc]
    calc L = lamMin * Real.exp (-β * E₀) / moBathPartition β E *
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
      β * E₀ - moPowerEntropy α V ν E₀ +
        Real.log (3 * moBathPartition β E / (G.card * lamMin)) := by
    have heq : (Fintype.card σ : ℝ) / (G.card * L) =
        3 * moBathPartition β E / (G.card * lamMin) *
          Real.exp (β * E₀ - moPowerEntropy α V ν E₀) := by
      simp only [L]
      rw [show β * E₀ - moPowerEntropy α V ν E₀ = -(moPowerEntropy α V ν E₀ - β * E₀) by ring,
        Real.exp_neg]
      have := (Real.exp_pos (moPowerEntropy α V ν E₀ - β * E₀)).ne'
      field_simp
    rw [heq, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hlog] at hres
  exact hres

omit [DecidableEq ι] in
/-- Round-3 time law (with the dominance premise) from the floor inequality alone. -/
theorem mo_floor_power_entropy_time_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u : ℝ} (D : ℕ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hFloor : moExcitedFloor β E G lamMin J w E₀ ≤ moGibbsExcited ε G T')
    (hα : 0 < α) (hV : 0 < V) (hν0 : 0 < ν) (hν1 : ν < 1) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCount E E₀)
    (hUp : (moBathCount E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u)
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u * t) (hJTime : J ≤ u * t)
    (hDom : Real.log (3 * moBathPartition β E / (G.card * lamMin)) -
      moPowerEntropy α V ν E₀ ≤ β * E₀) :
    Δ / (2 * β * v ^ D *
        (2 * α * u / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ (1 / (1 - ν))) *
      t ^ (-((D : ℝ) + 1 / (1 - ν))) ≤ T' := by
  obtain ⟨hDpos, hT⟩ := mo_floor_power_entropy_temperature_bound ε E G hΔ hT' hlamMin
    hGne hGround hGap hFloor hα hV hν0 hν1 hJw hκ hdg hE₀ hLow hUp
  have hg : (0 : ℝ) < G.card := by exact_mod_cast hGne.card_pos
  have hgk : 0 < 3 * (G.card : ℝ) * κ := by positivity
  have hℓ : 0 < Real.log (2 * Fintype.card σ / (3 * G.card * κ)) :=
    Real.log_pos ((one_lt_div hgk).2 hdg)
  set ℓ := Real.log (2 * Fintype.card σ / (3 * G.card * κ)) with hℓdef
  set p : ℝ := 1 / (1 - ν) with hpdef
  have hp : 0 ≤ p := by rw [hpdef]; exact div_nonneg zero_le_one (by linarith)
  have hE0pos : 0 < E₀ := by
    rw [hE₀]
    unfold moPowerThreshold
    have : 0 < α * ν * (J + w) / ℓ := by positivity
    positivity
  have h1 : Δ / (2 * β * E₀) ≤ Δ / (β * E₀ - moPowerEntropy α V ν E₀ +
      Real.log (3 * moBathPartition β E / (G.card * lamMin))) :=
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
    have hc : 0 ≤ α * ν * (J + w) / ℓ := by positivity
    exact mul_le_mul hVol (Real.rpow_le_rpow hc hinner hp) (Real.rpow_nonneg hc _)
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

omit [DecidableEq ι] in
/-- **Eventual time law from the counting floor alone** (general `ν`): any protocol whose final
excited population is Gibbs at `T'` and at least the counting floor at the threshold `E₀`
satisfies, for `t ≥ t₀`, `T' ≥ Δ/(2 β v^D (2 α u/ℓ)^p) · t^{-(D+p)}`, `p = 1/(1-ν)`. -/
theorem mo_floor_power_entropy_eventual_time_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hFloor : moExcitedFloor β E G lamMin J w E₀ ≤ moGibbsExcited ε G T')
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
  exact mo_floor_power_entropy_time_bound ε E G D hβ hΔ hT' hlamMin hGne hGround hGap hFloor
    hα (lt_of_lt_of_le hV₀ hV₀V) hν0 hν1 hJw hκ hdg hE₀ hLow hUp ht hv hu hVol hWorkTime hJTime
    hDom

omit [DecidableEq ι] in
/-- **Eventual radiation time law from the counting floor alone** (`ν = D/(D+1)`, arXiv v4
eq. (14) form): `T' ≥ Δ/(2 β v^D (2 α u/ℓ)^{D+1}) · t^{-(2D+1)}` for `t ≥ t₀`. -/
theorem mo_floor_radiation_eventual_time_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hFloor : moExcitedFloor β E G lamMin J w E₀ ≤ moGibbsExcited ε G T')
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
  have hp : 1 / (1 - ν) = (D : ℝ) + 1 := by
    rw [hνD]
    field_simp
    ring
  have key := mo_floor_power_entropy_eventual_time_bound ε E G D hβ hΔ hT' hlamMin hGne
    hGround hGap hFloor hα hν0 hν1 hJw hκ hdg hE₀ hLow hUp ht hv hu hVol hWorkTime hJTime hc
    hlogZ hV₀ hV₀V hu₀ hGrow ht₀
  rw [hp, show (D : ℝ) + ((D : ℝ) + 1) = 2 * D + 1 by ring] at key
  exact key

/-- **Eventual time law in the paper's weight model, general `ν`**: real-line weight in an
arbitrary state of infinite rank, `U = ∫ A_t ⊗ T_t dν(t)` norm-preserving (unitary) on
`ℂ^{σ×ι} ⊗ L²(ℝ)`, work cap in support form, coherent `ρ_S ≥ λ_min • 1`. -/
theorem mo_meas_power_entropy_eventual_time_bound_tsum [Nonempty ι] {K : Type*} [Countable K]
    (ν' : Measure ℝ) [SFinite ν'] (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ)
    (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (p : K → ℝ) (ψ : K → MoWeightL2)
    {β Δ J w lamMin T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν')
    (hIso : ∀ Φ : σ × ι → MoWeightL2, ∑ y, ‖moMeasOp ν' A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2)
    (hCap : ∀ y x, w < moJointEnergy ε E y - moJointEnergy ε E x → ∀ᵐ s ∂ν', A s y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moQuantumExcited G
      (∑' j, (p j : ℂ) • moMeasOutput ν' A (ψ j) (ρS ⊗ₖ moBathGibbs β E)) =
      moGibbsExcited ε G T')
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
  have hUnit := (mo_meas_unitary_iff_isometry ν' A hA).2 hIso
  have hFloor := (mo_meas_floor_tsum ν' ε E G ρS A p ψ (X := E₀) (J := J) (w := w) hβ.le
    hlamMin.le hLoewner hA hUnit hCap hp hp1 hψ hGround hTop).trans hFinal.le
  exact mo_floor_power_entropy_eventual_time_bound ε E G D hβ hΔ hT' hlamMin hGne hGround hGap
    hFloor hα hν0 hν1 hJw hκ hdg hE₀ hLow hUp ht hv hu hVol hWorkTime hJTime hc hlogZ hV₀ hV₀V
    hu₀ hGrow ht₀

/-- **Masanes–Oppenheim time law (arXiv v4 eq. (14)) in the paper's weight model**: radiation
bath `ν = D/(D+1)`, real-line weight in an arbitrary state of infinite rank,
`U = ∫ A_t ⊗ T_t dν(t)` unitary: `T' ≥ Δ/(2 β v^D (2 α u/ℓ)^{D+1}) · t^{-(2D+1)}` for `t ≥ t₀`. -/
theorem mo_meas_radiation_eventual_time_bound_tsum [Nonempty ι] {K : Type*} [Countable K]
    (ν' : Measure ℝ) [SFinite ν'] (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ)
    (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (p : K → ℝ) (ψ : K → MoWeightL2)
    {β Δ J w lamMin T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν')
    (hIso : ∀ Φ : σ × ι → MoWeightL2, ∑ y, ‖moMeasOp ν' A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2)
    (hCap : ∀ y x, w < moJointEnergy ε E y - moJointEnergy ε E x → ∀ᵐ s ∂ν', A s y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moQuantumExcited G
      (∑' j, (p j : ℂ) • moMeasOutput ν' A (ψ j) (ρS ⊗ₖ moBathGibbs β E)) =
      moGibbsExcited ε G T')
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
  have hUnit := (mo_meas_unitary_iff_isometry ν' A hA).2 hIso
  have hFloor := (mo_meas_floor_tsum ν' ε E G ρS A p ψ (X := E₀) (J := J) (w := w) hβ.le
    hlamMin.le hLoewner hA hUnit hCap hp hp1 hψ hGround hTop).trans hFinal.le
  exact mo_floor_radiation_eventual_time_bound ε E G D hD hνD hβ hΔ hT' hlamMin hGne hGround
    hGap hFloor hα hJw hκ hdg hE₀ hLow hUp ht hv hu hVol hWorkTime hJTime hc hlogZ hV₀ hV₀V hu₀
    hGrow ht₀

/-- Time law (arXiv v4 eq. (14) form) for finitely many real displacements
`U = Σ_{d ∈ D} V_d ⊗ T_d` with exact energy conservation and an infinite-rank weight state. -/
theorem mo_real_radiation_eventual_time_bound_tsum [Nonempty ι] {K : Type*} [Countable K]
    (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ) (Dset : Finset ℝ)
    (Vd : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (p : K → ℝ) (ψ : K → MoWeightL2)
    {β Δ J w lamMin T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ e : ℝ, ∑ d ∈ Dset, ∑ d' ∈ Dset, (if d' - d = e then (Vd d)ᴴ * Vd d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ Dset, ∀ y x, Vd d y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -d)
    (hDw : ∀ d ∈ Dset, -d ≤ w) (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moQuantumExcited G
      (∑' j, (p j : ℂ) • moRealOutput Dset Vd (ψ j) (ρS ⊗ₖ moBathGibbs β E)) =
      moGibbsExcited ε G T')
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
  have hFloor := (mo_real_floor_tsum ε E G ρS Dset Vd p ψ (X := E₀) (J := J) (w := w) hβ.le
    hlamMin.le hLoewner hUnit hCons hDw hp hp1 hψ hGround hTop).trans hFinal.le
  exact mo_floor_radiation_eventual_time_bound ε E G D hD hνD hβ hΔ hT' hlamMin hGne hGround
    hGap hFloor hα hJw hκ hdg hE₀ hLow hUp ht hv hu hVol hWorkTime hJTime hc hlogZ hV₀ hV₀V hu₀
    hGrow ht₀

end FloorTimeLaw

end Coelestis.Thermodynamics
