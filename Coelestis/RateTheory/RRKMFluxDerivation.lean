import Coelestis.RateTheory.RRKM
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# RT-07 · The RRKM rate formula from the microcanonical transition-state flux

**What changes against RT-07.** In `RateTheory.RRKM` the RRKM formula
`k(E) = N‡(E − E₀)/(h ρ(E))` is the definition `rrkmRate`. Here it is derived as
microcanonical transition-state theory (TST): the rate is the one-way flux of systems at energy
`E` through the dividing surface, divided by the density of reactant states at `E`.

**Setting.** At the dividing surface the reaction coordinate is a classical degree of freedom
with mass `m > 0`, momentum `p` and phase-space cell `h > 0`, and its kinetic energy is `p²/(2m)`.
The remaining transition-state degrees of freedom enter through their sum of states `N‡(ε)`: the
number of transition-state states with energy at most `ε` above the threshold `E₀`. It may be
quantum (a step function) or classical. The explicit assumptions on `N‡` are:
* it is monotone;
* it vanishes at negative energies.

A system with transition-state energy `ε` and momentum `p` has total energy `E₀ + ε + p²/(2m)`.
It crosses forward at the rate `p/m` per unit length of the reaction coordinate, and the
phase-space measure of the coordinate pair is `dq dp/h`. So the one-way flux of the systems with
total energy at most `E` is
`Φ(E) = (1/h) ∫_{p>0} (p/m) N‡(E − E₀ − p²/(2m)) dp` (`tstCumulativeFlux`). Its energy
derivative `dΦ/dE` is the flux at energy `E`. The microcanonical TST rate is that flux divided by
the reactant density of states `ρ(E)` (`tstMicrocanonicalRate`).

**Model inputs (not derived).** The flux-over-population form is the content of the
statistical assumptions: the reactant is microcanonically equilibrated at every energy (rapid
intramolecular energy redistribution), the dividing surface is not recrossed, and the reaction
coordinate is classical (no tunnelling). The reactant density of states is an input function.

**Results.**
* `tst_momentum_substitution`: `∫_{p>0} (p/m) g(p²/(2m)) dp = ∫_{u>0} g(u) du` for every `g`.
* `tstCumulativeFlux_eq`: `Φ(E) = (1/h) ∫_0^{E−E₀} N‡(ε) dε`.
* `tstCumulativeFlux_hasDerivAt`: at an energy where `N‡` is continuous at `E − E₀` (no
  transition-state level exactly at `E − E₀`), the flux at energy `E` is `N‡(E − E₀)/h`.
* `tstMicrocanonicalRate_eq_rrkmRate`: so the microcanonical TST rate is the RRKM formula
  `rrkmRate N‡ ρ h E₀ E`, including the convention `k = 0` at and below threshold.
* `tstMicrocanonicalRate_classical_eq_kassel`: with the classical harmonic counts of RT-07
  (`n ≥ 1` transition-state oscillators, the count taken as `0` below zero energy), the
  microcanonical TST rate equals the Kassel rate `ν̄ (1 − E₀/E)ⁿ` at every energy.

**Proof sketch.** On `p > 0` the map `p ↦ p²/(2m)` is injective with derivative `p/m`, and the
one-dimensional change of variables gives the substitution. Since `N‡` vanishes for negative
arguments, the integral over `u > 0` is `∫_0^{E−E₀} N‡`. The fundamental theorem of calculus at
a continuity point (monotone functions are locally integrable) gives `dΦ/dE`. At and below
threshold `N‡(E − E₀) = 0`; at `E = E₀` this follows from continuity.

**Not covered.** The dynamical justification of microcanonical equilibrium and of no recrossing.
The classical harmonic count `N(ε) = εⁿ/(n! Π hνᵢ)` is taken from RT-07; its derivation as a
phase-space volume is not given here. Also not covered: tunnelling, angular-momentum
conservation and reaction-path degeneracy.

Catalogue id: RT-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open MeasureTheory Set Filter Topology

/-- Cumulative one-way flux through the dividing surface of the systems with total energy at
most `E`: `(1/h) ∫_{p>0} (p/m) N‡(E − E₀ − p²/(2m)) dp`. -/
noncomputable def tstCumulativeFlux (m h E₀ : ℝ) (Nts : ℝ → ℝ) (E : ℝ) : ℝ :=
  (1 / h) * ∫ p in Ioi (0 : ℝ), p / m * Nts (E - E₀ - p ^ 2 / (2 * m))

/-- Microcanonical TST rate: the flux at energy `E` (energy derivative of the cumulative flux)
divided by the reactant density of states `ρ(E)`. -/
noncomputable def tstMicrocanonicalRate (m h E₀ : ℝ) (Nts ρ : ℝ → ℝ) (E : ℝ) : ℝ :=
  deriv (tstCumulativeFlux m h E₀ Nts) E / ρ E

/-- **Kinetic-energy substitution.** For `m > 0` and every `g`,
`∫_{p>0} (p/m) g(p²/(2m)) dp = ∫_{u>0} g(u) du`. -/
theorem tst_momentum_substitution (m : ℝ) (hm : 0 < m) (g : ℝ → ℝ) :
    ∫ p in Ioi (0 : ℝ), p / m * g (p ^ 2 / (2 * m)) = ∫ u in Ioi (0 : ℝ), g u := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun p : ℝ => p ^ 2 / (2 * m)) (x / m) (Ioi 0) x := by
    intro x _
    have h := ((hasDerivAt_pow 2 x).div_const (2 * m)).hasDerivWithinAt (s := Ioi 0)
    convert h using 1
    field_simp
    ring
  have hinj : InjOn (fun p : ℝ => p ^ 2 / (2 * m)) (Ioi 0) := by
    intro x hx y hy hxy
    have h2m : (2 * m) ≠ 0 := by positivity
    have hsq : x ^ 2 = y ^ 2 := by
      have := hxy
      simp only at this
      field_simp at this
      linarith
    have hx0 : 0 ≤ x := le_of_lt hx
    have hy0 : 0 ≤ y := le_of_lt hy
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  have himage : (fun p : ℝ => p ^ 2 / (2 * m)) '' Ioi 0 = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact mem_Ioi.mpr (div_pos (pow_pos (mem_Ioi.mp hp) 2) (mul_pos two_pos hm))
    · intro hu
      have hu' : (0 : ℝ) < u := hu
      refine ⟨√(2 * m * u), Real.sqrt_pos.2 (by positivity), ?_⟩
      simp only
      rw [Real.sq_sqrt (by positivity)]
      field_simp
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himage] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [smul_eq_mul]
  rw [abs_of_pos (div_pos hx hm)]

/-- The shifted integral of a count that vanishes at negative energies. -/
private theorem tst_shift_integral (Nts : ℝ → ℝ) (hzero : ∀ x, x < 0 → Nts x = 0) (a : ℝ) :
    ∫ u in Ioi (0 : ℝ), Nts (a - u) = ∫ x in (0 : ℝ)..a, Nts x := by
  rcases lt_or_ge a 0 with ha | ha
  · have hL : ∫ u in Ioi (0 : ℝ), Nts (a - u) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu => hzero _ (by
        have : (0 : ℝ) < u := hu
        linarith)
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
      rw [ae_iff]
      simp
    have hR : ∫ x in (0 : ℝ)..a, Nts x = ∫ x in (0 : ℝ)..a, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae] with x hx hmem
      rw [uIoc_of_ge ha.le] at hmem
      exact hzero x (lt_of_le_of_ne hmem.2 hx)
    rw [hL, hR, intervalIntegral.integral_zero]
  · have hsplit : ∫ u in Ioi (0 : ℝ), Nts (a - u) = ∫ u in Ioc (0 : ℝ) a, Nts (a - u) :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
        fun u hu => hzero _ (by
          have h1 : (0 : ℝ) < u := hu.1
          have h2 : ¬ (u ≤ a) := fun h => hu.2 ⟨h1, h⟩
          linarith [not_le.mp h2])
    rw [hsplit, ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_comp_sub_left]
    simp

/-- **Cumulative flux.** For `m > 0` and a count `N‡` vanishing at negative energies,
`Φ(E) = (1/h) ∫_0^{E−E₀} N‡(ε) dε`. -/
theorem tstCumulativeFlux_eq (m h E₀ : ℝ) (hm : 0 < m) (Nts : ℝ → ℝ)
    (hzero : ∀ x, x < 0 → Nts x = 0) (E : ℝ) :
    tstCumulativeFlux m h E₀ Nts E = (1 / h) * ∫ x in (0 : ℝ)..(E - E₀), Nts x := by
  unfold tstCumulativeFlux
  congr 1
  have h := tst_momentum_substitution m hm (fun u => Nts (E - E₀ - u))
  rw [h, tst_shift_integral Nts hzero]

/-- **Flux at energy `E`.** For `m > 0` and a monotone count `N‡` vanishing at negative
energies and continuous at `E − E₀`, the cumulative flux has derivative `N‡(E − E₀)/h` at `E`. -/
theorem tstCumulativeFlux_hasDerivAt (m h E₀ : ℝ) (hm : 0 < m) (Nts : ℝ → ℝ)
    (hmono : Monotone Nts) (hzero : ∀ x, x < 0 → Nts x = 0) (E : ℝ)
    (hcont : ContinuousAt Nts (E - E₀)) :
    HasDerivAt (tstCumulativeFlux m h E₀ Nts) (Nts (E - E₀) / h) E := by
  have hfun : tstCumulativeFlux m h E₀ Nts =
      fun E' => (1 / h) * ∫ x in (0 : ℝ)..(E' - E₀), Nts x :=
    funext (tstCumulativeFlux_eq m h E₀ hm Nts hzero)
  rw [hfun]
  have hF : HasDerivAt (fun a => ∫ x in (0 : ℝ)..a, Nts x) (Nts (E - E₀)) (E - E₀) :=
    intervalIntegral.integral_hasDerivAt_right (hmono.intervalIntegrable)
      (hmono.measurable.stronglyMeasurable.stronglyMeasurableAtFilter) hcont
  have hshift : HasDerivAt (fun E' : ℝ => E' - E₀) 1 E := (hasDerivAt_id E).sub_const E₀
  have hcomp := hF.comp E hshift
  exact (hcomp.const_mul (1 / h)).congr_deriv (by ring)

/-- A count that vanishes at negative energies and is continuous at `0` vanishes at `0`. -/
private theorem tst_count_zero (Nts : ℝ → ℝ) (hzero : ∀ x, x < 0 → Nts x = 0)
    (hcont : ContinuousAt Nts 0) : Nts 0 = 0 := by
  have h1 : Tendsto Nts (𝓝[<] 0) (𝓝 (Nts 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto Nts (𝓝[<] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hzero x hx).symm
  exact tendsto_nhds_unique h1 h2

/-- **The RRKM formula from microcanonical TST.** For `m > 0` and a monotone transition-state
count `N‡` that vanishes at negative energies and is continuous at `E − E₀`, the microcanonical
TST rate (flux at energy `E` over the reactant density of states) is the RRKM rate
`N‡(E − E₀)/(h ρ(E))`, and `0` at and below threshold. -/
theorem tstMicrocanonicalRate_eq_rrkmRate (m h E₀ : ℝ) (hm : 0 < m) (Nts ρ : ℝ → ℝ)
    (hmono : Monotone Nts) (hzero : ∀ x, x < 0 → Nts x = 0) (E : ℝ)
    (hcont : ContinuousAt Nts (E - E₀)) :
    tstMicrocanonicalRate m h E₀ Nts ρ E = rrkmRate Nts ρ h E₀ E := by
  unfold tstMicrocanonicalRate rrkmRate
  rw [(tstCumulativeFlux_hasDerivAt m h E₀ hm Nts hmono hzero E hcont).deriv]
  split_ifs with hE
  · rcases lt_or_eq_of_le hE with hlt | heq
    · rw [hzero _ (by linarith)]; simp
    · have h0 : E - E₀ = 0 := by linarith
      rw [h0] at hcont ⊢
      rw [tst_count_zero Nts hzero hcont]; simp
  · rw [div_div]

/-- **Classical TST gives the Kassel rate.** With the classical harmonic count of `n ≥ 1`
transition-state oscillators (taken as `0` below zero energy) and the classical density of
`n + 1` reactant oscillators, the microcanonical TST rate is the Kassel rate `ν̄ (1 − E₀/E)ⁿ`
at every energy. -/
theorem tstMicrocanonicalRate_classical_eq_kassel {n : ℕ} (hn : 0 < n) (m h : ℝ)
    (ν : Fin (n + 1) → ℝ) (νts : Fin n → ℝ) (E₀ : ℝ) (hm : 0 < m) (hh : 0 < h)
    (hν : ∀ i, 0 < ν i) (hνts : ∀ i, 0 < νts i) (hE₀ : 0 < E₀) (E : ℝ) :
    tstMicrocanonicalRate m h E₀ (fun ε => classicalSumStates h νts (max ε 0))
        (classicalDensity h ν) E =
      kasselRate ν νts E₀ E := by
  set N : ℝ → ℝ := fun ε => classicalSumStates h νts (max ε 0) with hN
  have hden : 0 < (n.factorial : ℝ) * ∏ i, h * νts i :=
    mul_pos (by exact_mod_cast Nat.factorial_pos n)
      (Finset.prod_pos fun i _ => mul_pos hh (hνts i))
  have hmono : Monotone N := by
    intro x y hxy
    simp only [hN, classicalSumStates]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (le_max_right x 0) (max_le_max hxy le_rfl) n) hden.le
  have hzero : ∀ x, x < 0 → N x = 0 := by
    intro x hx
    simp only [hN, classicalSumStates, max_eq_right hx.le]
    rw [zero_pow hn.ne', zero_div]
  have hcont : Continuous N := by
    simp only [hN, classicalSumStates]
    exact ((continuous_id.max continuous_const).pow n).div_const _
  rw [tstMicrocanonicalRate_eq_rrkmRate m h E₀ hm N (classicalDensity h ν) hmono hzero E
    hcont.continuousAt]
  rw [← rrkm_classical_eq_kassel h ν νts E₀ hh hν hνts hE₀ E]
  unfold rrkmRate
  split_ifs with hE
  · rfl
  · simp only [hN, max_eq_left (by linarith : (0 : ℝ) ≤ E - E₀)]

end Coelestis.RateTheory
