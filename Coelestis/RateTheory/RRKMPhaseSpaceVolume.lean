import Coelestis.RateTheory.RRKMFluxDerivation
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# RT-07 · Classical harmonic state counts as phase-space volumes

**What changes against RT-07.** `RateTheory.RRKM` takes the classical harmonic sum of states
`N(E) = Eⁿ/(n! Π hνᵢ)` as a formula, and `RateTheory.RRKMFluxDerivation` derives the RRKM rate
from the microcanonical transition-state flux for a given count. Here the classical count is
derived: it is the phase-space volume of the region of energy at most `E`, in units of `hⁿ`.

**Setting.** `n` independent classical harmonic oscillators with masses `μᵢ > 0` and
frequencies `νᵢ > 0` (angular frequencies `2πνᵢ`). The phase space is
`(Fin n → ℝ) × (Fin n → ℝ)` (positions `q`, momenta `p`) with Lebesgue measure, and the
Hamiltonian is `H(q, p) = Σ (pᵢ²/(2μᵢ) + μᵢ(2πνᵢ)² qᵢ²/2)` (`harmonicHamiltonian`). The
classical sum of states is the phase-space volume of `{H ≤ E}` divided by `hⁿ`, one state per
cell of volume `hⁿ` (`phaseSpaceSumStates`); `h > 0` is Planck's constant.

**Results.**
* `harmonic_phaseVolume`: for `E ≥ 0`, `vol{H ≤ E} = Eⁿ/(n! Π νᵢ)`.
* `phaseSpaceSumStates_eq_classical`: so the phase-space count is RT-07's classical count
  `Eⁿ/(n! Π hνᵢ)` for `E ≥ 0`; `phaseSpaceSumStates_eq_classical_max`: for `n ≥ 1` it is that
  count evaluated at `max E 0` at every energy (the region is empty for `E < 0`).
* `phaseSpaceSumStates_hasDerivAt`: the reactant density of states, the energy derivative of the
  phase-space count of `n + 1` oscillators, is RT-07's classical density `Eⁿ/(n! Π hνᵢ)` at
  every `E > 0`.
* `tstMicrocanonicalRate_phaseSpace_eq_kassel`: microcanonical TST with the phase-space count of
  `n ≥ 1` transition-state oscillators and the derivative of the phase-space count of `n + 1`
  reactant oscillators as density gives the Kassel rate `ν̄ (1 − E₀/E)ⁿ` at every energy.

**Proof sketch.** Identify the phase space with `Fin n ⊕ Fin n → ℝ` (measure-preserving
`sumPiEquivProdPi`). The diagonal linear map with entries `2πνᵢμᵢ/√(2μᵢ)` on positions and
`1/√(2μᵢ)` on momenta turns `{H ≤ E}` into the preimage of the Euclidean ball of radius `√E` in
`2n` dimensions; its determinant is `Π πνᵢ`. Mathlib's ball volume
(`volume_sum_rpow_le` with `p = 2`) gives `π^n Eⁿ/n!`, and the Haar change of variables under a
linear map (`addHaar_preimage_linearMap`) divides by the determinant.

**Not covered.** Quantum state counting (Beyer–Swinehart, Whitten–Rabinovitch); anharmonicity
and coupling between modes; angular momentum; the statistical assumptions of RRKM theory
(see `RateTheory.RRKMFluxDerivation`).

Catalogue id: RT-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open MeasureTheory Set Filter Topology

/-- Hamiltonian of `n` independent harmonic oscillators with masses `μ` and frequencies `ν`,
`H(q, p) = Σ (pᵢ²/(2μᵢ) + μᵢ (2πνᵢ)² qᵢ²/2)`, on the phase space `(q, p)`. -/
noncomputable def harmonicHamiltonian {n : ℕ} (μ ν : Fin n → ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ∑ i, ((z.2 i) ^ 2 / (2 * μ i) + μ i * (2 * Real.pi * ν i) ^ 2 * (z.1 i) ^ 2 / 2)

/-- Classical sum of states: the phase-space volume of `{H ≤ E}` in units of `hⁿ`. -/
noncomputable def phaseSpaceSumStates {n : ℕ} (h : ℝ) (μ ν : Fin n → ℝ) (E : ℝ) : ℝ :=
  (volume {z : (Fin n → ℝ) × (Fin n → ℝ) | harmonicHamiltonian μ ν z ≤ E}).toReal / h ^ n

/-- Volume of a Euclidean ball written in coordinates. -/
private theorem volume_sum_sq_le {ι : Type*} [Fintype ι] (E : ℝ) (hE : 0 ≤ E) :
    volume {x : ι → ℝ | ∑ j, x j ^ 2 ≤ E} =
      ENNReal.ofReal (E ^ (Fintype.card ι / 2 : ℝ) * Real.sqrt Real.pi ^ Fintype.card ι /
        Real.Gamma (Fintype.card ι / 2 + 1)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hset : {x : ι → ℝ | ∑ j, x j ^ 2 ≤ E} = univ := by
      ext x; simp [hE]
    rw [hset]
    rw [MeasureTheory.volume_pi, Measure.pi_univ]
    simp [Real.Gamma_one]
  · have key := MeasureTheory.volume_sum_rpow_le (ι := ι) (p := 2) one_le_two (Real.sqrt E)
    have hset : {x : ι → ℝ | ∑ j, x j ^ 2 ≤ E} =
        {x : ι → ℝ | (∑ i, |x i| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ Real.sqrt E} := by
      ext x
      simp only [mem_ofPred_eq]
      have hs : ∑ i, |x i| ^ (2 : ℝ) = ∑ j, x j ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.rpow_two, sq_abs]
      rw [hs, ← Real.sqrt_eq_rpow, Real.sqrt_le_sqrt_iff hE]
    rw [hset, key, ← ENNReal.ofReal_pow (Real.sqrt_nonneg E), ← ENNReal.ofReal_mul
      (pow_nonneg (Real.sqrt_nonneg E) _)]
    congr 1
    have hG : 2 * Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    rw [hG, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hE]
    ring_nf


private theorem harmonicHamiltonian_nonneg {n : ℕ} (μ ν : Fin n → ℝ) (hμ : ∀ i, 0 < μ i)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : 0 ≤ harmonicHamiltonian μ ν z := by
  unfold harmonicHamiltonian
  refine Finset.sum_nonneg fun i _ => ?_
  have := hμ i
  positivity

/-- **Phase-space volume of the harmonic energy shell.** For `E ≥ 0` the region `H ≤ E` of `n`
harmonic oscillators has volume `Eⁿ/(n! Π νᵢ)`. -/
theorem harmonic_phaseVolume {n : ℕ} (μ ν : Fin n → ℝ) (hμ : ∀ i, 0 < μ i)
    (hν : ∀ i, 0 < ν i) (E : ℝ) (hE : 0 ≤ E) :
    volume {z : (Fin n → ℝ) × (Fin n → ℝ) | harmonicHamiltonian μ ν z ≤ E} =
      ENNReal.ofReal (E ^ n / ((n.factorial : ℝ) * ∏ i, ν i)) := by
  classical
  have hmp := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)
  rw [← hmp.measure_preimage_equiv]
  set s : Fin n → ℝ := fun i => Real.sqrt (2 * μ i) with hs
  have hs_pos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (by linarith [hμ i])
  have hs_sq : ∀ i, s i ^ 2 = 2 * μ i := fun i => Real.sq_sqrt (by linarith [hμ i])
  set c : Fin n ⊕ Fin n → ℝ :=
    Sum.elim (fun i => 2 * Real.pi * ν i * μ i / s i) (fun i => 1 / s i) with hc
  set L : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) :=
    (Matrix.diagonal c).mulVecLin with hL
  have hpre : (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin n => ℝ) ⁻¹'
      {z : (Fin n → ℝ) × (Fin n → ℝ) | harmonicHamiltonian μ ν z ≤ E} =
      L ⁻¹' {y | ∑ j, y j ^ 2 ≤ E} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, hL, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal,
      Fintype.sum_sum_type, MeasurableEquiv.coe_sumPiEquivProdPi, harmonicHamiltonian, hc,
      Sum.elim_inl, Sum.elim_inr]
    have hsum : ∑ i, ((Equiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ) x).2 i ^ 2 /
          (2 * μ i) + μ i * (2 * Real.pi * ν i) ^ 2 *
            (Equiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ) x).1 i ^ 2 / 2) =
        ∑ i, (2 * Real.pi * ν i * μ i / s i * x (Sum.inl i)) ^ 2 +
          ∑ i, (1 / s i * x (Sum.inr i)) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hμi := hμ i
      have hsi := (hs_pos i).ne'
      change x (Sum.inr i) ^ 2 / (2 * μ i) + μ i * (2 * Real.pi * ν i) ^ 2 * x (Sum.inl i) ^ 2 / 2
        = _
      simp only [mul_pow, inv_pow, div_pow, one_div, hs_sq i]
      field_simp
      ring
    rw [hsum]
  have hdet : LinearMap.det L = Real.pi ^ n * ∏ i, ν i := by
    rw [hL, Matrix.det_mulVecLin, Matrix.det_diagonal, Fintype.prod_sum_type, hc]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hterm : ∀ i, 2 * Real.pi * ν i * μ i / s i * (1 / s i) = Real.pi * ν i := by
      intro i
      have hμi := hμ i
      rw [div_mul_div_comm, mul_one, ← sq, hs_sq i]
      field_simp
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun i _ => hterm i),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod : 0 < ∏ i, ν i := Finset.prod_pos fun i _ => hν i
  have hdet_pos : 0 < LinearMap.det L := by rw [hdet]; positivity
  rw [hpre, Measure.addHaar_preimage_linearMap (μ := volume) hdet_pos.ne', volume_sum_sq_le E hE,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_of_pos (inv_pos.mpr hdet_pos), hdet]
  simp only [Fintype.card_sum, Fintype.card_fin]
  have hcard : ((n + n : ℕ) : ℝ) / 2 = n := by push_cast; ring
  have hsq : Real.sqrt Real.pi ^ (n + n) = Real.pi ^ n := by
    rw [← two_mul, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  rw [hcard, Real.rpow_natCast, Real.Gamma_nat_eq_factorial, hsq]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hpi : 0 < Real.pi ^ n := by positivity
  field_simp


/-- **Classical harmonic count.** The phase-space volume of `{H ≤ E}` in units of `hⁿ` is
`Eⁿ/(n! Π hνᵢ)` for `E ≥ 0`. -/
theorem phaseSpaceSumStates_eq_classical {n : ℕ} (h : ℝ) (μ ν : Fin n → ℝ) (hh : 0 < h)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) (E : ℝ) (hE : 0 ≤ E) :
    phaseSpaceSumStates h μ ν E = classicalSumStates h ν E := by
  have hprod : 0 < ∏ i, ν i := Finset.prod_pos fun i _ => hν i
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold phaseSpaceSumStates classicalSumStates
  rw [harmonic_phaseVolume μ ν hμ hν E hE, ENNReal.toReal_ofReal (by positivity),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hhn : 0 < h ^ n := pow_pos hh n
  field_simp

private theorem phaseSpaceSumStates_of_neg {n : ℕ} (h : ℝ) (μ ν : Fin n → ℝ) (hμ : ∀ i, 0 < μ i)
    (E : ℝ) (hE : E < 0) : phaseSpaceSumStates h μ ν E = 0 := by
  unfold phaseSpaceSumStates
  have hempty : {z : (Fin n → ℝ) × (Fin n → ℝ) | harmonicHamiltonian μ ν z ≤ E} = ∅ := by
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hE.trans_le (harmonicHamiltonian_nonneg μ ν hμ z)
  rw [hempty, measure_empty, ENNReal.toReal_zero, zero_div]

/-- For `n ≥ 1` oscillators the phase-space count is the classical count at `max E 0`, at every
energy. -/
theorem phaseSpaceSumStates_eq_classical_max {n : ℕ} (hn : 0 < n) (h : ℝ)
    (μ ν : Fin n → ℝ) (hh : 0 < h) (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) :
    phaseSpaceSumStates h μ ν = fun E => classicalSumStates h ν (max E 0) := by
  funext E
  rcases lt_or_ge E 0 with hE | hE
  · rw [phaseSpaceSumStates_of_neg h μ ν hμ E hE, max_eq_right hE.le, classicalSumStates,
      zero_pow hn.ne', zero_div]
  · rw [max_eq_left hE, phaseSpaceSumStates_eq_classical h μ ν hh hμ hν E hE]

/-- **Classical density of states.** The energy derivative of the phase-space count of `n + 1`
oscillators is `Eⁿ/(n! Π hνᵢ)` at every `E > 0`. -/
theorem phaseSpaceSumStates_hasDerivAt {n : ℕ} (h : ℝ) (μ ν : Fin (n + 1) → ℝ) (hh : 0 < h)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) (E : ℝ) (hE : 0 < E) :
    HasDerivAt (phaseSpaceSumStates h μ ν) (classicalDensity h ν E) E := by
  refine (classicalSumStates_hasDerivAt h ν E).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hE] with x hx
  exact phaseSpaceSumStates_eq_classical h μ ν hh hμ hν x (le_of_lt hx)

/-- **Kassel rate from phase-space counts.** Microcanonical TST with the phase-space count of
`n ≥ 1` transition-state oscillators and, as reactant density, the energy derivative of the
phase-space count of `n + 1` reactant oscillators is the Kassel rate `ν̄ (1 − E₀/E)ⁿ`. -/
theorem tstMicrocanonicalRate_phaseSpace_eq_kassel {n : ℕ} (hn : 0 < n) (m h : ℝ)
    (μ ν : Fin (n + 1) → ℝ) (μts νts : Fin n → ℝ) (E₀ : ℝ) (hm : 0 < m) (hh : 0 < h)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) (hμts : ∀ i, 0 < μts i) (hνts : ∀ i, 0 < νts i)
    (hE₀ : 0 < E₀) (E : ℝ) :
    tstMicrocanonicalRate m h E₀ (phaseSpaceSumStates h μts νts)
        (deriv (phaseSpaceSumStates h μ ν)) E =
      kasselRate ν νts E₀ E := by
  rw [phaseSpaceSumStates_eq_classical_max hn h μts νts hh hμts hνts]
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
  rw [← tstMicrocanonicalRate_classical_eq_kassel hn m h ν νts E₀ hm hh hν hνts hE₀ E,
    tstMicrocanonicalRate_eq_rrkmRate m h E₀ hm N _ hmono hzero E hcont.continuousAt,
    tstMicrocanonicalRate_eq_rrkmRate m h E₀ hm N _ hmono hzero E hcont.continuousAt]
  unfold rrkmRate
  split_ifs with hE
  · rfl
  · rw [(phaseSpaceSumStates_hasDerivAt h μ ν hh hμ hν E (by linarith [not_le.mp hE])).deriv]

end Coelestis.RateTheory
