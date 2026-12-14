import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# RT-07 · RRKM theory and its classical (Kassel) limit (proofs)

**Theory.** RRKM theory gives the microcanonical unimolecular rate constant of an energized
molecule with internal energy `E` above the threshold `E₀` as
`k(E) = N‡(E − E₀) / (h ρ(E))`,
where `N‡(ε)` is the sum of states of the transition state (reaction coordinate removed) with
non-fixed energy up to `ε`, `ρ(E)` is the density of states of the reactant and `h` is
Planck's constant. With classical harmonic counts for a reactant of `s` oscillators
(frequencies `ν₀, …, ν_{s−1}`) and a transition state with `s − 1` oscillators (frequencies
`ν‡₀, …, ν‡_{s−2}`) it reduces to the Kassel (classical RRK) form
`k(E) = ν̄ (1 − E₀/E)^{s−1}`, `ν̄ = Π νᵢ / Π ν‡ᵢ`.

**Setting.** The RRKM formula is the *defining* expression of `k(E)`, taken from the
statistical assumptions of the theory, which are not derived here: rapid intramolecular
energy redistribution (ergodicity, a microcanonical ensemble of the energized molecule at every
energy), a transition-state dividing surface that is crossed at most once (no recrossing),
and no tunnelling. Below threshold the rate is set to zero by convention: `k(E) = 0` for
`E ≤ E₀`. To avoid natural-number subtraction the number of oscillators is written `s = n + 1`:
the reactant has frequencies `ν : Fin (n+1) → ℝ` and the transition state `ν‡ : Fin n → ℝ`.
The classical harmonic sum of states of `m` oscillators is `N(E) = E^m / (m! Π h νᵢ)`, and the
classical density of states of `n + 1` oscillators is `ρ(E) = E^n / (n! Π h νᵢ)`. Positivity of
`h`, of all frequencies and of `E₀` are explicit hypotheses where used.

**Results.**
* `classicalSumStates_hasDerivAt`: the classical density of states is the energy derivative of
  the classical sum of states, `dN/dE = ρ(E)`.
* `rrkm_classical_eq_kassel`: with classical counts, the RRKM rate equals the Kassel rate for
  every energy (both vanish for `E ≤ E₀`).
* `rrkm_classical_strictMonoOn`: for `s ≥ 2` oscillators the classical RRKM rate is strictly
  increasing in `E` above `E₀`.
* `rrkm_classical_tendsto_atTop`: the classical RRKM rate tends to `ν̄ = Π νᵢ / Π ν‡ᵢ` as
  `E → ∞`.
* `rrkm_classical_thermal_average`: the canonical (high-pressure) average
  `∫ k(E) ρ(E) e^{−E/k_BT} dE / ∫ ρ(E) e^{−E/k_BT} dE` of the classical RRKM rate is the
  Arrhenius form `ν̄ e^{−E₀/k_BT}`.

**Proof sketch.** `Π_{i<m} h νᵢ = h^m Π νᵢ`, so the ratio
`(E−E₀)^n/(n! hⁿ Πν‡) / (h · Eⁿ/(n! h^{n+1} Πν))` simplifies to `ν̄ ((E−E₀)/E)ⁿ`. The derivative
is the power rule together with `(n+1)! = (n+1) · n!`. Monotonicity: `1 − E₀/E` is positive and
strictly increasing for `E > E₀ > 0`, and `x ↦ xⁿ` is strictly increasing on `x ≥ 0` for `n ≥ 1`.
The limit uses `E₀/E → 0`. For the thermal average, `k(E) ρ(E) = N‡(E − E₀)/h` vanishes for
`E ≤ E₀`; shifting `E ↦ E − E₀` and Euler's integral `∫₀^∞ Eⁿ e^{−E/θ} dE = n! θ^{n+1}`
(Mathlib's `Real.integral_rpow_mul_exp_neg_mul_Ioi` with `Γ(n+1) = n!`) give numerator and
denominator in closed form.

**Not covered.** Quantum (direct or Beyer–Swinehart) state counting and the Whitten–Rabinovitch
approximation; conservation of angular momentum and centrifugal corrections; reaction-path
degeneracy; tunnelling and recrossing corrections; the derivation of the RRKM formula from
the statistical assumptions; collisional energy transfer and pressure fall-off via the
Lindemann scheme of RT-04 (only the high-pressure canonical average is treated).

Catalogue id: RT-07.
-/

namespace Coelestis.RateTheory

open Filter Topology Set Finset MeasureTheory

/-- RRKM microcanonical rate constant `k(E) = N‡(E − E₀) / (h ρ(E))` for a transition-state
sum of states `Nts`, a reactant density of states `ρ`, Planck's constant `h` and threshold
energy `E₀`; by convention `k(E) = 0` for `E ≤ E₀`. -/
noncomputable def rrkmRate (Nts ρ : ℝ → ℝ) (h E₀ E : ℝ) : ℝ :=
  if E ≤ E₀ then 0 else Nts (E - E₀) / (h * ρ E)

/-- Classical harmonic sum of states of `m` oscillators with frequencies `ν`:
`N(E) = E^m / (m! Π h νᵢ)`. -/
noncomputable def classicalSumStates {m : ℕ} (h : ℝ) (ν : Fin m → ℝ) (E : ℝ) : ℝ :=
  E ^ m / ((m.factorial : ℝ) * ∏ i, h * ν i)

/-- Classical harmonic density of states of `n + 1` oscillators with frequencies `ν`:
`ρ(E) = Eⁿ / (n! Π h νᵢ)`. -/
noncomputable def classicalDensity {n : ℕ} (h : ℝ) (ν : Fin (n + 1) → ℝ) (E : ℝ) : ℝ :=
  E ^ n / ((n.factorial : ℝ) * ∏ i, h * ν i)

/-- Kassel (classical RRK) rate `k(E) = ν̄ (1 − E₀/E)ⁿ` for `n + 1` reactant oscillators, with
`ν̄ = Π νᵢ / Π ν‡ᵢ`; `k(E) = 0` for `E ≤ E₀`. -/
noncomputable def kasselRate {n : ℕ} (ν : Fin (n + 1) → ℝ) (νts : Fin n → ℝ) (E₀ E : ℝ) : ℝ :=
  if E ≤ E₀ then 0 else ((∏ i, ν i) / ∏ i, νts i) * (1 - E₀ / E) ^ n

/-- **Classical density of states.** `ρ(E) = dN/dE` for `n + 1` classical oscillators. -/
theorem classicalSumStates_hasDerivAt {n : ℕ} (h : ℝ) (ν : Fin (n + 1) → ℝ) (E : ℝ) :
    HasDerivAt (classicalSumStates h ν) (classicalDensity h ν E) E := by
  unfold classicalSumStates classicalDensity
  have hd := HasDerivAt.div_const (hasDerivAt_pow (n + 1) E)
    ((((n + 1).factorial : ℕ) : ℝ) * ∏ i, h * ν i)
  convert hd using 1
  rw [Nat.factorial_succ]
  push_cast
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_assoc, mul_div_mul_left _ _ hn]

/-- **RRKM → Kassel.** With classical harmonic counts (`n` transition-state oscillators,
`n + 1` reactant oscillators), the RRKM rate equals the Kassel rate
`ν̄ (1 − E₀/E)ⁿ` for `E > E₀`, and both are `0` for `E ≤ E₀`. -/
theorem rrkm_classical_eq_kassel {n : ℕ} (h : ℝ) (ν : Fin (n + 1) → ℝ) (νts : Fin n → ℝ)
    (E₀ : ℝ) (hh : 0 < h) (hν : ∀ i, 0 < ν i) (hνts : ∀ i, 0 < νts i) (hE₀ : 0 < E₀)
    (E : ℝ) :
    rrkmRate (classicalSumStates h νts) (classicalDensity h ν) h E₀ E =
      kasselRate ν νts E₀ E := by
  unfold rrkmRate kasselRate classicalSumStates classicalDensity
  split_ifs with hE
  · rfl
  replace hE := not_le.mp hE
  have hEpos : 0 < E := hE₀.trans hE
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hP : 0 < ∏ i, ν i := Finset.prod_pos fun i _ => hν i
  have hQ : 0 < ∏ i, νts i := Finset.prod_pos fun i _ => hνts i
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [one_sub_div hEpos.ne', div_pow]
  field_simp
  ring

/-- **Monotonicity.** For `s = n + 1 ≥ 2` oscillators the classical RRKM rate is strictly
increasing in `E` on `E > E₀`. -/
theorem rrkm_classical_strictMonoOn {n : ℕ} (h : ℝ) (ν : Fin (n + 1) → ℝ) (νts : Fin n → ℝ)
    (E₀ : ℝ) (hh : 0 < h) (hν : ∀ i, 0 < ν i) (hνts : ∀ i, 0 < νts i) (hE₀ : 0 < E₀)
    (hn : 0 < n) :
    StrictMonoOn (rrkmRate (classicalSumStates h νts) (classicalDensity h ν) h E₀)
      (Ioi E₀) := by
  intro a ha b hb hab
  rw [rrkm_classical_eq_kassel h ν νts E₀ hh hν hνts hE₀,
    rrkm_classical_eq_kassel h ν νts E₀ hh hν hνts hE₀]
  simp only [Set.mem_Ioi] at ha hb
  unfold kasselRate
  simp only [not_le.mpr ha, not_le.mpr hb, ite_false]
  have hP : 0 < ∏ i, ν i := Finset.prod_pos fun i _ => hν i
  have hQ : 0 < ∏ i, νts i := Finset.prod_pos fun i _ => hνts i
  have ha0 : 0 < a := hE₀.trans ha
  have hb0 : 0 < b := hE₀.trans hb
  apply mul_lt_mul_of_pos_left _ (div_pos hP hQ)
  have h1 : 0 ≤ 1 - E₀ / a := by
    rw [sub_nonneg, div_le_one ha0]; exact ha.le
  have h2 : 1 - E₀ / a < 1 - E₀ / b := by
    apply sub_lt_sub_left
    exact div_lt_div_of_pos_left hE₀ ha0 hab
  exact pow_lt_pow_left₀ h2 h1 hn.ne'

/-- **High-energy limit.** The classical RRKM rate tends to `ν̄ = Π νᵢ / Π ν‡ᵢ` as `E → ∞`. -/
theorem rrkm_classical_tendsto_atTop {n : ℕ} (h : ℝ) (ν : Fin (n + 1) → ℝ) (νts : Fin n → ℝ)
    (E₀ : ℝ) (hh : 0 < h) (hν : ∀ i, 0 < ν i) (hνts : ∀ i, 0 < νts i) (hE₀ : 0 < E₀) :
    Tendsto (rrkmRate (classicalSumStates h νts) (classicalDensity h ν) h E₀) atTop
      (𝓝 ((∏ i, ν i) / ∏ i, νts i)) := by
  have hlim : Tendsto (fun E : ℝ => ((∏ i, ν i) / ∏ i, νts i) * (1 - E₀ / E) ^ n) atTop
      (𝓝 ((∏ i, ν i) / ∏ i, νts i)) := by
    have h0 : Tendsto (fun E : ℝ => E₀ / E) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).pow n
    simpa using h1.const_mul ((∏ i, ν i) / ∏ i, νts i)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop E₀] with E hE
  rw [rrkm_classical_eq_kassel h ν νts E₀ hh hν hνts hE₀]
  unfold kasselRate
  simp only [not_le.mpr hE, ite_false]


/-- `∫₀^∞ E^m e^{−E/θ} dE = m! θ^{m+1}` (Euler's Gamma integral at a natural number). -/
private theorem gamma_nat_integral (m : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∫ E in Ioi (0 : ℝ), E ^ m * Real.exp (-E / θ) = (m.factorial : ℝ) * θ ^ (m + 1) := by
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := 1 / θ)
    (by positivity) (by positivity)
  rw [Real.Gamma_nat_eq_factorial, one_div_one_div] at key
  have hpow : θ ^ ((m : ℝ) + 1) = θ ^ (m + 1) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  rw [hpow] at key
  rw [mul_comm (m.factorial : ℝ), ← key]
  · refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [add_sub_cancel_right, Real.rpow_natCast]
    congr 2
    ring

/-- Shift of a half-line integral: `∫_{E > a} g(E − a) dE = ∫_{E > 0} g(E) dE`. -/
private theorem integral_Ioi_comp_sub (g : ℝ → ℝ) (a : ℝ) :
    ∫ E in Ioi a, g (E - a) = ∫ E in Ioi (0 : ℝ), g E := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  rw [← integral_sub_right_eq_self (μ := volume) ((Ioi (0 : ℝ)).indicator g) a]
  congr 1
  funext E
  by_cases hE : a < E
  · rw [indicator_of_mem (by simpa using hE), indicator_of_mem (by simpa using hE)]
  · rw [indicator_of_notMem (by simpa using hE), indicator_of_notMem (by simpa using hE)]

/-- **High-pressure thermal average (Arrhenius form).** Averaging the classical RRKM rate over
the canonical distribution of reactant energies, `∫ k(E) ρ(E) e^{−E/k_BT} dE / Q` with the
classical partition function `Q = ∫ ρ(E) e^{−E/k_BT} dE` (integrals over `E > 0`), gives
`ν̄ e^{−E₀/k_BT}`. -/
theorem rrkm_classical_thermal_average {n : ℕ} (h : ℝ) (ν : Fin (n + 1) → ℝ)
    (νts : Fin n → ℝ) (E₀ : ℝ) (hh : 0 < h) (hν : ∀ i, 0 < ν i) (hνts : ∀ i, 0 < νts i)
    (hE₀ : 0 < E₀) (kB T : ℝ) (hkB : 0 < kB) (hT : 0 < T) :
    (∫ E in Ioi (0 : ℝ), rrkmRate (classicalSumStates h νts) (classicalDensity h ν) h E₀ E *
        classicalDensity h ν E * Real.exp (-E / (kB * T))) /
      (∫ E in Ioi (0 : ℝ), classicalDensity h ν E * Real.exp (-E / (kB * T))) =
      ((∏ i, ν i) / ∏ i, νts i) * Real.exp (-E₀ / (kB * T)) := by
  set θ := kB * T with hθdef
  have hθ : 0 < θ := mul_pos hkB hT
  have hP : 0 < ∏ i, h * ν i := Finset.prod_pos fun i _ => mul_pos hh (hν i)
  have hQ : 0 < ∏ i, h * νts i := Finset.prod_pos fun i _ => mul_pos hh (hνts i)
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  -- denominator
  have hden : ∫ E in Ioi (0 : ℝ), classicalDensity h ν E * Real.exp (-E / θ) =
      (1 / ((n.factorial : ℝ) * ∏ i, h * ν i)) * ((n.factorial : ℝ) * θ ^ (n + 1)) := by
    rw [← gamma_nat_integral n hθ, ← integral_const_mul]
    congr 1; funext E; unfold classicalDensity; ring
  -- numerator
  set F : ℝ → ℝ := fun E => rrkmRate (classicalSumStates h νts) (classicalDensity h ν) h E₀ E *
        classicalDensity h ν E * Real.exp (-E / θ) with hF
  have hsupp : ∫ E in Ioi (0 : ℝ), F E = ∫ E in Ioi E₀, F E := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    congr 1; funext E
    simp only [Set.indicator_apply, Set.mem_Ioi]
    split_ifs with h1 h2 h2
    · rfl
    · simp only [hF, rrkmRate, not_lt.mp h2, ite_true, zero_mul]
    · exact absurd (hE₀.trans h2) h1
    · rfl
  set A : ℝ := Real.exp (-E₀ / θ) / (h * ((n.factorial : ℝ) * ∏ i, h * νts i)) with hA
  have hnum : ∫ E in Ioi (0 : ℝ), F E = A * ((n.factorial : ℝ) * θ ^ (n + 1)) := by
    rw [hsupp, ← gamma_nat_integral n hθ, ← integral_Ioi_comp_sub _ E₀, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun E hE => ?_)
    have hE' : E₀ < E := hE
    have hEpos : 0 < E := hE₀.trans hE'
    have hρ : classicalDensity h ν E ≠ 0 := by unfold classicalDensity; positivity
    simp only [hF, rrkmRate, not_le.mpr hE', ite_false]
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hρ]
    have hexp : Real.exp (-E / θ) = Real.exp (-E₀ / θ) * Real.exp (-(E - E₀) / θ) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [hexp, hA]
    unfold classicalSumStates
    field_simp
  rw [hnum, hden, hA]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hPν : 0 < ∏ i, ν i := Finset.prod_pos fun i _ => hν i
  have hQν : 0 < ∏ i, νts i := Finset.prod_pos fun i _ => hνts i
  field_simp
  ring

end Coelestis.RateTheory
