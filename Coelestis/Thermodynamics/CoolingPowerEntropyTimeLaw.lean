import Coelestis.Thermodynamics.CoolingDegenerateGroundFloor

/-!
# TH-35 · Final-temperature floor for a power-law bath entropy and the inverse-power time law

The thermodynamic-limit step of the Masanes–Oppenheim bound (Nat. Commun. 8, 14538 (2017),
doi 10.1038/ncomms14538; arXiv:1412.3828v4): from the finite counting floor of
`CoolingDegenerateGroundFloor` to the final-temperature bound for a bath of volume `V` with entropy
`S(E) = α V^{1-ν} E^ν` (their Eq. (9)), and from there to the inverse-power cooling-time law
(their Eq. (14)) when the volume and the work cap grow at most linearly in time.

Setting (everything of `CoolingDegenerateGroundFloor` plus the following, all explicit hypotheses).
* Bath entropy. `S(E) = α V^{1-ν} E^ν` with `α > 0`, `V > 0`, `0 < ν < 1` (concave, positive heat
  capacity). The counting function `N(E)` of the finite bath is tied to `S` only at the two energies
  where it is used: `e^{S(E₀)} ≤ N(E₀)` and `N(E₀ + J + w) ≤ κ e^{S(E₀ + J + w)}` with a slack
  `κ > 0`. A finite bath cannot satisfy `N = e^S` at all energies, since `N` is bounded.
* Threshold. `3 g κ < 2 d`, `ℓ = log(2d/(3gκ)) > 0`, and `E₀ = V (α ν (J+w)/ℓ)^{1/(1-ν)}`, the
  energy where `S'(E₀)(J+w) = ℓ` (their Supplementary eq. (51) with `ξ = J + w` and `κ = 1`).
* Time law. Volume `V ≤ (v t)^D` (Eq. (12)), work cap `w ≤ u t` (Eq. (13)), `J ≤ u t`, and the
  large-time premise that the leading term dominates:
  `log(3 Z_B/(g λ_min)) - S(E₀) ≤ β E₀`.

Results.
* `mo_power_entropy_tangent` (helper): `S(X + δ) ≤ S(X) + S'(X) δ` for this family (concavity).
* `mo_power_threshold_slope` (helper): `S'(E₀) (J + w) = ℓ`.
* `mo_counting_gap_of_entropy` (helper): `d N(X) - g N(X+δ) ≥ d e^{S(X)}/3` whenever the
  bridge bounds, a tangent bound with slope `s`, and `g κ e^{s δ} ≤ 2d/3` hold.
* `mo_power_entropy_counting_gap`: the same at `X = E₀` for the power-law family.
* `mo_power_entropy_temperature_bound`: the Eq. (7)/(10)-form bound
  `T' ≥ Δ / (β E₀ - S(E₀) + log(3 Z_B/(g λ_min)))`. Here `β E₀ - S(E₀) = β V f_mic` and
  `log Z_B = -β V f_can` in the paper's notation, so the denominator is
  `β V (f_mic - f_can) + log(3/(g λ_min))`.
* `mo_power_entropy_time_bound`: `T' ≥ Δ/(2 β v^D (2 α u/ℓ)^{p}) · t^{-(D + p)}`, `p = 1/(1-ν)`.
* `mo_radiation_time_bound`: for `ν = D/(D+1)` (radiation in `D` dimensions) the exponent is
  `-(2D+1)`, the form of Eq. (14).

Proof sketch. Concavity of `E^ν` (Bernoulli) gives the tangent bound; at `E₀` the slope times
`J + w` is `ℓ`, so `g N(E₀+J+w) ≤ g κ e^{S(E₀)} e^{ℓ} = (2d/3) e^{S(E₀)}` and the counting floor of
`mo_excited_population_floor` is at least `λ_min d e^{S(E₀) - β E₀}/(3 Z_B)`. Result 4
(`mo_temperature_of_excited_floor`) converts this to the temperature bound. The time law bounds
`E₀` by `(v t)^D (2 α u t/ℓ)^{p}` and the denominator by `2 β E₀`.

Differences from the paper: bath-energy ranking (shift `J + w`, not `ξ = J + T ln(λ_max/λ_min) + w_max`);
explicit slack `κ` instead of the paper's `I`/`Ω` estimates; the remainder terms are kept exactly in
the temperature bound, and the time law drops them only under the named dominance premise, with
constants `2` and `2^{p}` the paper absorbs into "leading terms". Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset
namespace Coelestis.Thermodynamics

/-- Power-law bath entropy `S(E) = α V^{1-ν} E^ν` (Masanes–Oppenheim Eq. (9)). -/
noncomputable def moPowerEntropy (α V ν E : ℝ) : ℝ := α * V ^ (1 - ν) * E ^ ν

/-- Threshold energy `E₀ = V (α ν δ / ℓ)^{1/(1-ν)}`, where `S'(E₀) δ = ℓ`. -/
noncomputable def moPowerThreshold (α V ν δ ℓ : ℝ) : ℝ := V * (α * ν * δ / ℓ) ^ (1 / (1 - ν))

/-- Tangent bound for the power-law entropy: `S(X + δ) ≤ S(X) + S'(X) δ`. -/
theorem mo_power_entropy_tangent {α V ν X δ : ℝ} (hα : 0 ≤ α) (hV : 0 ≤ V) (hν0 : 0 ≤ ν)
    (hν1 : ν ≤ 1) (hX : 0 < X) (hδ : 0 ≤ δ) :
    moPowerEntropy α V ν (X + δ) ≤
      moPowerEntropy α V ν X + α * ν * V ^ (1 - ν) * X ^ (ν - 1) * δ := by
  have hsplit : X + δ = X * (1 + δ / X) := by field_simp
  have hdX : 0 ≤ δ / X := div_nonneg hδ hX.le
  have hB := rpow_one_add_le_one_add_mul_self (s := δ / X) (by linarith) hν0 hν1
  have hpow : (X + δ) ^ ν ≤ X ^ ν + ν * X ^ (ν - 1) * δ := by
    rw [hsplit, Real.mul_rpow hX.le (by linarith)]
    calc X ^ ν * (1 + δ / X) ^ ν ≤ X ^ ν * (1 + ν * (δ / X)) :=
          mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hX.le _)
      _ = X ^ ν + ν * X ^ (ν - 1) * δ := by
          rw [Real.rpow_sub_one hX.ne']
          field_simp
  have hc : 0 ≤ α * V ^ (1 - ν) := mul_nonneg hα (Real.rpow_nonneg hV _)
  unfold moPowerEntropy
  calc α * V ^ (1 - ν) * (X + δ) ^ ν ≤ α * V ^ (1 - ν) * (X ^ ν + ν * X ^ (ν - 1) * δ) :=
        mul_le_mul_of_nonneg_left hpow hc
    _ = _ := by ring

/-- At the threshold, the slope `S'(E₀) = α ν V^{1-ν} E₀^{ν-1}` times `δ` equals `ℓ`. -/
theorem mo_power_threshold_slope {α V ν δ ℓ : ℝ} (hα : 0 < α) (hV : 0 < V) (hν0 : 0 < ν)
    (hν1 : ν < 1) (hδ : 0 < δ) (hℓ : 0 < ℓ) :
    α * ν * V ^ (1 - ν) * moPowerThreshold α V ν δ ℓ ^ (ν - 1) * δ = ℓ := by
  have hc : 0 < α * ν * δ / ℓ := by positivity
  have h1 : (1 - ν) ≠ 0 := by linarith
  have hexp : 1 / (1 - ν) * (ν - 1) = -1 := by
    field_simp
    ring
  unfold moPowerThreshold
  rw [Real.mul_rpow hV.le (Real.rpow_nonneg hc.le _), ← Real.rpow_mul hc.le, hexp,
    Real.rpow_neg_one]
  have hVV : V ^ (1 - ν) * V ^ (ν - 1) = 1 := by
    rw [← Real.rpow_add hV, show (1 - ν) + (ν - 1) = 0 by ring, Real.rpow_zero]
  calc α * ν * V ^ (1 - ν) * (V ^ (ν - 1) * (α * ν * δ / ℓ)⁻¹) * δ
      = (V ^ (1 - ν) * V ^ (ν - 1)) * (α * ν * δ) * (α * ν * δ / ℓ)⁻¹ := by ring
    _ = ℓ := by
      rw [hVV, one_mul, inv_div]
      field_simp

section PowerEntropy

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Counting gap from an entropy: if `e^{S(X)} ≤ N(X)`, `N(X+δ) ≤ κ e^{S(X+δ)}`,
`S(X+δ) ≤ S(X) + s δ` and `g κ e^{s δ} ≤ 2d/3`, then `d N(X) - g N(X+δ) ≥ d e^{S(X)}/3`. -/
theorem mo_counting_gap_of_entropy (E : ι → ℝ) (S : ℝ → ℝ) {d g κ X δ s : ℝ}
    (hd : 0 ≤ d) (hg : 0 ≤ g) (hκ : 0 ≤ κ)
    (hLow : Real.exp (S X) ≤ moBathCount E X)
    (hUp : (moBathCount E (X + δ) : ℝ) ≤ κ * Real.exp (S (X + δ)))
    (hTangent : S (X + δ) ≤ S X + s * δ)
    (hThr : g * κ * Real.exp (s * δ) ≤ 2 * d / 3) :
    d * Real.exp (S X) / 3 ≤ d * moBathCount E X - g * moBathCount E (X + δ) := by
  have h1 : g * moBathCount E (X + δ) ≤ g * κ * Real.exp (S (X + δ)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hUp hg
  have h2 : g * κ * Real.exp (S (X + δ)) ≤ g * κ * Real.exp (s * δ) * Real.exp (S X) := by
    rw [mul_assoc (g * κ) (Real.exp (s * δ)), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (mul_nonneg hg hκ)
  have h3 : g * κ * Real.exp (s * δ) * Real.exp (S X) ≤ 2 * d / 3 * Real.exp (S X) :=
    mul_le_mul_of_nonneg_right hThr (Real.exp_pos _).le
  have h4 : d * Real.exp (S X) ≤ d * moBathCount E X := mul_le_mul_of_nonneg_left hLow hd
  linarith

omit [DecidableEq ι] in
/-- The counting gap at the threshold `E₀` for the power-law entropy family. -/
theorem mo_power_entropy_counting_gap (E : ι → ℝ) {d g κ α V ν δ E₀ : ℝ}
    (hd : 0 < d) (hg : 0 < g) (hκ : 0 < κ) (hdg : 3 * g * κ < 2 * d)
    (hα : 0 < α) (hV : 0 < V) (hν0 : 0 < ν) (hν1 : ν < 1) (hδ : 0 < δ)
    (hE₀ : E₀ = moPowerThreshold α V ν δ (Real.log (2 * d / (3 * g * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCount E E₀)
    (hUp : (moBathCount E (E₀ + δ) : ℝ) ≤ κ * Real.exp (moPowerEntropy α V ν (E₀ + δ))) :
    d * Real.exp (moPowerEntropy α V ν E₀) / 3 ≤
      d * moBathCount E E₀ - g * moBathCount E (E₀ + δ) := by
  have hgk : 0 < 3 * g * κ := by positivity
  have hratio : 0 < 2 * d / (3 * g * κ) := by positivity
  have hℓ : 0 < Real.log (2 * d / (3 * g * κ)) :=
    Real.log_pos ((one_lt_div hgk).2 hdg)
  have hE0pos : 0 < E₀ := by
    rw [hE₀]
    unfold moPowerThreshold
    have : 0 < α * ν * δ / Real.log (2 * d / (3 * g * κ)) := by positivity
    positivity
  have hTan := mo_power_entropy_tangent hα.le hV.le hν0.le hν1.le hE0pos hδ.le
  have hslope := mo_power_threshold_slope hα hV hν0 hν1 hδ hℓ
  rw [← hE₀] at hslope
  refine mo_counting_gap_of_entropy E (moPowerEntropy α V ν) hd.le hg.le hκ.le hLow hUp hTan
    (le_of_eq ?_)
  rw [hslope, Real.exp_log hratio]
  field_simp

/-- Final-temperature bound for a power-law bath entropy (Masanes–Oppenheim Eq. (7)/(10) form):
`T' ≥ Δ / (β E₀ - S(E₀) + log(3 Z_B/(g λ_min)))`, and the denominator is positive. -/
theorem mo_power_entropy_temperature_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) (P : Matrix (σ × ι) (σ × ι) ℝ)
    {β Δ J w lamMin T' α V ν κ E₀ : ℝ}
    (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, ∑ x, P y x = 1) (hcol : ∀ x, ∑ y, P y x = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, P y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w)
    (hFinal : moFinalExcited β lam E G P = moGibbsExcited ε G T')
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
  have hfl := mo_excited_population_floor ε E lam G P (X := E₀) hβ hlamMin.le hlam hn hrow hcol
    hGround hTop hWork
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
    (hLle.trans (hfl.trans hFinal.le))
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

/-- Inverse-power cooling-time law (Masanes–Oppenheim Eq. (14) form, general `ν`): with volume
`V ≤ (v t)^D`, work cap `w ≤ u t`, top energy `J ≤ u t` and the leading term dominating the
remainder, `T' ≥ Δ/(2 β v^D (2 α u/ℓ)^{p}) · t^{-(D + p)}` with `p = 1/(1-ν)`. -/
theorem mo_power_entropy_time_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) (P : Matrix (σ × ι) (σ × ι) ℝ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u : ℝ} (D : ℕ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, ∑ x, P y x = 1) (hcol : ∀ x, ∑ y, P y x = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, P y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w)
    (hFinal : moFinalExcited β lam E G P = moGibbsExcited ε G T')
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
  obtain ⟨hDpos, hT⟩ := mo_power_entropy_temperature_bound ε E lam G P hβ.le hΔ hT' hlamMin
    hlam hn hrow hcol hGne hGround hGap hTop hWork hFinal hα hV hν0 hν1 hJw hκ hdg hE₀ hLow hUp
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

/-- Radiation in `D` dimensions (`ν = D/(D+1)`, Masanes–Oppenheim Eq. (14)):
`T' ≥ Δ/(2 β v^D (2 α u/ℓ)^{D+1}) · t^{-(2D+1)}`. -/
theorem mo_radiation_time_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ) (P : Matrix (σ × ι) (σ × ι) ℝ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, ∑ x, P y x = 1) (hcol : ∀ x, ∑ y, P y x = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, P y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w)
    (hFinal : moFinalExcited β lam E G P = moGibbsExcited ε G T')
    (hα : 0 < α) (hV : 0 < V) (hJw : 0 < J + w) (hκ : 0 < κ)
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
  have key := mo_power_entropy_time_bound ε E lam G P D hβ hΔ hT' hlamMin hlam hn hrow hcol
    hGne hGround hGap hTop hWork hFinal hα hV hν0 hν1 hJw hκ hdg hE₀ hLow hUp ht hv hu hVol
    hWorkTime hJTime hDom
  rw [hp, show (D : ℝ) + ((D : ℝ) + 1) = 2 * D + 1 by ring] at key
  exact key

end PowerEntropy

end Coelestis.Thermodynamics
