import Coelestis.QuantumFieldTheory.SchwingerTransferLimit
import Coelestis.QuantumFieldTheory.SchwingerRegulatorRemoval
import Mathlib.MeasureTheory.Integral.Prod

/-!
# QF-03 · Pauli parameter integral with photon mass and spacelike transfer

With photon mass `λ`, spacelike transfer `t = -q² ≥ 0` and pole mass `m > 0`, the
one-loop Pauli parameter integral has the Feynman-parameter denominator
`(1-z)² m² + x(1-z-x) t + z λ²`. Here `z` is the photon parameter and `x`,
`1-z-x` are the fermion parameters. At `λ = 0` it is the massless-photon
integral of `SchwingerTransferLimit`. At `t = 0` it is the regulated double
integral of QF-122.

Rescaling the inner fermion parameter gives a kernel on the unit square. On the
square it is bounded above by `z m²/(m² + s(1-s)t)`. It is bounded below by the
product of `m²/(m² + s(1-s)t)` and half the QF-122 weight. Integrating
these bounds, and using QF-122's photon-mass removal, gives:
* for fixed `t ≥ 0`, removing the photon mass (`λ → 0⁺`) yields the
  massless-photon integral, because the Pauli form factor is infrared finite;
* the joint limit `(t, λ) → (0⁺, 0⁺)` is Schwinger's `alpha/(2π)`, so the
  iterated limits in either order agree with it.

At fixed `λ > 0` the denominator is at least `min(m², λ²)/2` on the simplex for
every `t ≥ 0`. So the integral is continuous in `t` at `t = 0`, where it is
QF-122's double integral; its photon-mass limit is then `alpha/(2π)`. This is
the static order of limits: first `t → 0⁺`, then `λ → 0⁺`.

Catalogue id: QF-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- One-loop Pauli parameter integral with photon mass `lam` at spacelike transfer `t`. -/
noncomputable def schwingerPauliRegIntegral (alpha m t lam : ℝ) : ℝ :=
  (alpha / Real.pi) *
    (∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - z),
      m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t + z * lam ^ 2))

/-- At zero photon mass the integral is the massless-photon transfer integral. -/
theorem schwinger_pauli_reg_integral_zero_mass (alpha m t : ℝ) :
    schwingerPauliRegIntegral alpha m t 0 = schwingerPauliTransferIntegral alpha m t := by
  simp only [schwingerPauliRegIntegral, schwingerPauliTransferIntegral, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]

/-- At zero transfer the integral is the regulated double integral of QF-122. -/
theorem schwinger_pauli_reg_integral_zero_transfer (alpha m lam : ℝ) :
    schwingerPauliRegIntegral alpha m 0 lam =
      alpha / Real.pi * (∫ z in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..(1 - z),
        (m ^ 2 * (1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + z * lam ^ 2)) := by
  simp only [schwingerPauliRegIntegral, mul_zero, add_zero, mul_assoc]

/-- Kernel of the integral after rescaling the fermion parameter. -/
private noncomputable def regKernel (m t lam z s : ℝ) : ℝ :=
  m ^ 2 * (1 - z) ^ 2 * z / ((1 - z) ^ 2 * (m ^ 2 + s * (1 - s) * t) + z * lam ^ 2)

private theorem regKernel_reduce (m t lam z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..(1 - z),
      m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t + z * lam ^ 2)) =
      ∫ s in (0 : ℝ)..1, regKernel m t lam z s := by
  have hb : 1 - z ≠ 0 := (sub_pos.mpr hz.2).ne'
  have hScale := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ => m ^ 2 * ((1 - z) * z) /
      ((1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t + z * lam ^ 2)) (a := 0) (b := 1) hb
  simp only [mul_zero, mul_one, smul_eq_mul] at hScale
  rw [← mul_inv_cancel_left₀ hb (∫ x in (0 : ℝ)..(1 - z), _), ← hScale,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [regKernel]
  have hden : (1 - z) ^ 2 * m ^ 2 + (1 - z) * s * (1 - z - (1 - z) * s) * t + z * lam ^ 2 =
      (1 - z) ^ 2 * (m ^ 2 + s * (1 - s) * t) + z * lam ^ 2 := by ring
  rw [hden]
  ring

private theorem regKernel_bounds (m t lam z s : ℝ) (hm : 0 < m) (ht : 0 ≤ t) (hlam : lam ≠ 0)
    (hz : z ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    m ^ 2 / (m ^ 2 + s * (1 - s) * t) * (regulatedPauliWeight m lam z / 2) ≤
        regKernel m t lam z s ∧
      regKernel m t lam z s ≤ m ^ 2 / (m ^ 2 + s * (1 - s) * t) * z := by
  have hm2 : 0 < m ^ 2 := by positivity
  have hss : 0 ≤ s * (1 - s) * t := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) ht
  have hD : 0 < m ^ 2 + s * (1 - s) * t := by linarith
  have hl2 : 0 < lam ^ 2 := by positivity
  have ha2 : 0 ≤ (1 - z) ^ 2 := sq_nonneg _
  have hW : 0 < (1 - z) ^ 2 * m ^ 2 + z * lam ^ 2 := by
    rcases eq_or_lt_of_le hz.1 with h | h
    · subst h; simp; positivity
    · have : 0 < z * lam ^ 2 := mul_pos h hl2
      nlinarith [mul_nonneg ha2 hm2.le]
  have hK : 0 < (1 - z) ^ 2 * (m ^ 2 + s * (1 - s) * t) + z * lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show m ^ 2 ≤ m ^ 2 + s * (1 - s) * t by linarith) ha2]
  have hzl : 0 ≤ z * lam ^ 2 := mul_nonneg hz.1 hl2.le
  constructor
  · have hN : 0 ≤ m ^ 2 * (1 - z) ^ 2 * z := mul_nonneg (mul_nonneg hm2.le ha2) hz.1
    have hEq : m ^ 2 / (m ^ 2 + s * (1 - s) * t) * (regulatedPauliWeight m lam z / 2) =
        (m ^ 2 * (1 - z) ^ 2 * z) * m ^ 2 /
          ((m ^ 2 + s * (1 - s) * t) * ((1 - z) ^ 2 * m ^ 2 + z * lam ^ 2)) := by
      rw [regulatedPauliWeight]
      field_simp
    rw [hEq, regKernel, div_le_div_iff₀ (mul_pos hD hW) hK]
    have hDm : 0 ≤ s * (1 - s) * t := hss
    nlinarith [mul_nonneg (mul_nonneg hN hzl) hDm]
  · rw [regKernel, div_mul_eq_mul_div, div_le_div_iff₀ hK hD]
    have hn : 0 ≤ m ^ 2 * z := mul_nonneg hm2.le hz.1
    nlinarith [mul_nonneg hn hzl]

private theorem regKernel_cont (m t lam z : ℝ) (hm : 0 < m) (ht : 0 ≤ t) (hlam : lam ≠ 0)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s => regKernel m t lam z s) volume 0 1 := by
  have hcont : Continuous fun s : ℝ =>
      (1 - z) ^ 2 * (m ^ 2 + s * (1 - s) * t) + z * lam ^ 2 := by fun_prop
  refine ContinuousOn.intervalIntegrable (continuousOn_const.div hcont.continuousOn ?_)
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  have hb := regKernel_bounds m t lam z s hm ht hlam hz hs
  have hm2 : 0 < m ^ 2 := by positivity
  have hl2 : 0 < lam ^ 2 := by positivity
  have hss : 0 ≤ s * (1 - s) * t := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) ht
  show (1 - z) ^ 2 * (m ^ 2 + s * (1 - s) * t) + z * lam ^ 2 ≠ 0
  rcases eq_or_lt_of_le hz.1 with h | h
  · subst h; simp; positivity
  · have : 0 < z * lam ^ 2 := mul_pos h hl2
    nlinarith [mul_nonneg (sq_nonneg (1 - z)) (show 0 ≤ m ^ 2 + s * (1 - s) * t by linarith)]

private theorem kernelK_cont (m t : ℝ) (hm : 0 < m) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ => m ^ 2 / (m ^ 2 + s * (1 - s) * t)) volume 0 1 := by
  have hcont : Continuous (fun s : ℝ => m ^ 2 + s * (1 - s) * t) := by fun_prop
  refine ContinuousOn.intervalIntegrable (continuousOn_const.div hcont.continuousOn ?_)
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  have hs1 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  show m ^ 2 + s * (1 - s) * t ≠ 0
  have hm2 : 0 < m ^ 2 := by positivity
  nlinarith [mul_nonneg hs1 ht]

private theorem weight_integrable (m lam : ℝ) (hm : 0 < m) (hlam : lam ≠ 0) :
    IntervalIntegrable (fun z => regulatedPauliWeight m lam z) volume 0 1 := by
  have hcont : Continuous fun z : ℝ => (1 - z) ^ 2 * m ^ 2 + z * lam ^ 2 := by fun_prop
  refine ContinuousOn.intervalIntegrable ?_
  have hnum : Continuous fun z : ℝ => 2 * z * ((1 - z) ^ 2 * m ^ 2) := by fun_prop
  show ContinuousOn (fun z => (2 * z * ((1 - z) ^ 2 * m ^ 2)) /
    ((1 - z) ^ 2 * m ^ 2 + z * lam ^ 2)) _
  refine hnum.continuousOn.div hcont.continuousOn ?_
  intro z hz
  rw [uIcc_of_le zero_le_one] at hz
  have hm2 : 0 < m ^ 2 := by positivity
  have hl2 : 0 < lam ^ 2 := by positivity
  rcases eq_or_lt_of_le hz.1 with h | h
  · subst h; simp; positivity
  · have : 0 < z * lam ^ 2 := mul_pos h hl2
    nlinarith [mul_nonneg (sq_nonneg (1 - z)) hm2.le]

/-- Two-sided bounds for the regulated integral in terms of the transfer kernel
`K(t) = ∫₀¹ m²/(m² + s(1-s)t) ds` and the QF-122 weight. -/
private theorem reg_integral_bounds (m t lam : ℝ) (hm : 0 < m) (ht : 0 ≤ t) (hlam : lam ≠ 0) :
    (∫ s in (0 : ℝ)..1, m ^ 2 / (m ^ 2 + s * (1 - s) * t)) / 2 *
        (∫ z in (0 : ℝ)..1, regulatedPauliWeight m lam z) ≤
      (∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - z),
        m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t + z * lam ^ 2)) ∧
    (∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - z),
        m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t + z * lam ^ 2)) ≤
      (∫ s in (0 : ℝ)..1, m ^ 2 / (m ^ 2 + s * (1 - s) * t)) / 2 := by
  set K := ∫ s in (0 : ℝ)..1, m ^ 2 / (m ^ 2 + s * (1 - s) * t) with hKdef
  let A : ℝ → ℝ := fun z => ∫ s in (0 : ℝ)..1, regKernel m t lam z s
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    (fun z hz => regKernel_reduce m t lam z hz)]
  change K / 2 * _ ≤ ∫ z in (0 : ℝ)..1, A z ∧ (∫ z in (0 : ℝ)..1, A z) ≤ K / 2
  have hAbounds : ∀ z ∈ Icc (0 : ℝ) 1,
      K * (regulatedPauliWeight m lam z / 2) ≤ A z ∧ A z ≤ K * z := by
    intro z hz
    constructor
    · have h := intervalIntegral.integral_mono_on zero_le_one
        ((kernelK_cont m t hm ht).mul_const (regulatedPauliWeight m lam z / 2))
        (regKernel_cont m t lam z hm ht hlam hz)
        (fun s hs => (regKernel_bounds m t lam z s hm ht hlam hz hs).1)
      rwa [intervalIntegral.integral_mul_const] at h
    · have h := intervalIntegral.integral_mono_on zero_le_one
        (regKernel_cont m t lam z hm ht hlam hz) ((kernelK_cont m t hm ht).mul_const z)
        (fun s hs => (regKernel_bounds m t lam z s hm ht hlam hz hs).2)
      rwa [intervalIntegral.integral_mul_const] at h
  have hWnn : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ regulatedPauliWeight m lam z := by
    intro z hz
    unfold regulatedPauliWeight
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) hz.1) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · have := sq_nonneg (1 - z); have := sq_nonneg m; have := sq_nonneg lam
      nlinarith [hz.1]
  have hKle : K ≤ 1 := by
    have h := intervalIntegral.integral_mono_on zero_le_one (kernelK_cont m t hm ht)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun s hs => by
        have hs1 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
        have hm2 : 0 < m ^ 2 := by positivity
        rw [div_le_one (by nlinarith [mul_nonneg hs1 ht])]
        nlinarith [mul_nonneg hs1 ht])
    simpa using h
  have hKnn : 0 ≤ K := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro s hs
    have hs1 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
    have hm2 : 0 < m ^ 2 := by positivity
    exact div_nonneg hm2.le (by nlinarith [mul_nonneg hs1 ht])
  -- Integrability of `A`: measurable and bounded on the unit interval.
  have hAint : IntervalIntegrable A volume 0 1 := by
    have hmeas : StronglyMeasurable fun z : ℝ =>
        ∫ s, regKernel m t lam z s ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
      apply StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => regKernel m t lam p.1 p.2)
      apply Measurable.stronglyMeasurable
      unfold regKernel
      fun_prop
    have hAeq : A = fun z : ℝ => ∫ s, regKernel m t lam z s ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
      funext z
      simp only [A, intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Measure.integrableOn_of_bounded (M := 1) (by simp) ?_ ?_
    · rw [hAeq]; exact hmeas.aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun z hz => ?_
      have hz' : z ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hz
      obtain ⟨hlo, hhi⟩ := hAbounds z hz'
      have hlo' : 0 ≤ A z := le_trans (mul_nonneg hKnn (by linarith [hWnn z hz'])) hlo
      rw [Real.norm_eq_abs, abs_of_nonneg hlo']
      nlinarith [hz'.1, hz'.2]
  constructor
  · have h := intervalIntegral.integral_mono_on zero_le_one
      ((weight_integrable m lam hm hlam).const_mul (K / 2)) hAint
      (fun z hz => by
        have := (hAbounds z hz).1
        linarith)
    rwa [intervalIntegral.integral_const_mul] at h
  · have h := intervalIntegral.integral_mono_on zero_le_one hAint
      ((continuous_id.intervalIntegrable 0 1).const_mul K) (fun z hz => (hAbounds z hz).2)
    rw [intervalIntegral.integral_const_mul] at h
    simp only [id_eq, integral_id] at h
    norm_num at h
    linarith

/-- The QF-122 weight integral tends to one as the photon mass is removed. -/
private theorem weight_integral_limit (m : ℝ) (hm : 0 < m) :
    Tendsto (fun lam => ∫ z in (0 : ℝ)..1, regulatedPauliWeight m lam z) (𝓝 0) (𝓝 1) := by
  have h := schwinger_photon_mass_removal (2 * Real.pi) m hm
  have hπ : (2 * Real.pi) / (2 * Real.pi) = 1 := div_self (by positivity)
  simpa only [hπ, one_mul] using h

/-- The transfer kernel tends to one at zero transfer (via `SchwingerTransferLimit`). -/
private theorem kernel_limit (m : ℝ) (hm : 0 < m) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..1, m ^ 2 / (m ^ 2 + s * (1 - s) * t)) (𝓝[≥] 0) (𝓝 1) := by
  have h := schwinger_pauli_transfer_limit (2 * Real.pi) m hm
  have hπ : (2 * Real.pi) / (2 * Real.pi) = 1 := div_self (by positivity)
  rw [hπ] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  rw [schwinger_pauli_transfer_integral_eq _ _ _ hm ht, hπ, one_mul]

/-- Photon-mass removal at fixed spacelike transfer: the Pauli integral is
infrared finite and tends to the massless-photon integral. -/
theorem schwinger_pauli_reg_photon_mass_removal (alpha m t : ℝ) (hm : 0 < m) (ht : 0 ≤ t) :
    Tendsto (schwingerPauliRegIntegral alpha m t) (𝓝[>] 0)
      (𝓝 (schwingerPauliTransferIntegral alpha m t)) := by
  set K := ∫ s in (0 : ℝ)..1, m ^ 2 / (m ^ 2 + s * (1 - s) * t)
  have hLow : Tendsto (fun lam => K / 2 * ∫ z in (0 : ℝ)..1, regulatedPauliWeight m lam z)
      (𝓝[>] 0) (𝓝 (K / 2)) := by
    have := ((weight_integral_limit m hm).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul (K / 2)
    simpa using this
  have hI : Tendsto (fun lam => ∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - z),
      m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t + z * lam ^ 2))
      (𝓝[>] 0) (𝓝 (K / 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds
      (eventually_nhdsWithin_of_forall fun lam hlam =>
        (reg_integral_bounds m t lam hm ht (ne_of_gt hlam)).1)
      (eventually_nhdsWithin_of_forall fun lam hlam =>
        (reg_integral_bounds m t lam hm ht (ne_of_gt hlam)).2)
  rw [schwinger_pauli_transfer_integral_eq _ _ _ hm ht,
    show alpha / (2 * Real.pi) * K = alpha / Real.pi * (K / 2) by ring]
  exact hI.const_mul (alpha / Real.pi)

/-- Joint limit: as the transfer and the photon mass both tend to zero, the
regulated Pauli integral tends to Schwinger's `alpha/(2π)`. -/
theorem schwinger_pauli_reg_joint_limit (alpha m : ℝ) (hm : 0 < m) :
    Tendsto (fun p : ℝ × ℝ => schwingerPauliRegIntegral alpha m p.1 p.2)
      ((𝓝[≥] 0) ×ˢ (𝓝[>] 0)) (𝓝 (alpha / (2 * Real.pi))) := by
  have hK := (kernel_limit m hm).comp
    (tendsto_fst (f := 𝓝[≥] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have hW := ((weight_integral_limit m hm).mono_left nhdsWithin_le_nhds).comp
    (tendsto_snd (f := 𝓝[≥] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have hLow : Tendsto (fun p : ℝ × ℝ =>
      (∫ s in (0 : ℝ)..1, m ^ 2 / (m ^ 2 + s * (1 - s) * p.1)) / 2 *
        ∫ z in (0 : ℝ)..1, regulatedPauliWeight m p.2 z)
      ((𝓝[≥] 0) ×ˢ (𝓝[>] 0)) (𝓝 (1 / 2 * 1)) :=
    (hK.div_const 2).mul hW
  have hUp : Tendsto (fun p : ℝ × ℝ => (∫ s in (0 : ℝ)..1, m ^ 2 / (m ^ 2 + s * (1 - s) * p.1)) / 2)
      ((𝓝[≥] 0) ×ˢ (𝓝[>] 0)) (𝓝 (1 / 2)) := hK.div_const 2
  have hEv : ∀ᶠ p : ℝ × ℝ in (𝓝[≥] 0) ×ˢ (𝓝[>] 0), 0 ≤ p.1 ∧ 0 < p.2 :=
    Filter.Eventually.prod_mk
      (self_mem_nhdsWithin : Ici (0 : ℝ) ∈ 𝓝[≥] (0 : ℝ))
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  rw [mul_one] at hLow
  have hI := tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hUp
    (hEv.mono fun p hp => (reg_integral_bounds m p.1 p.2 hm hp.1 (ne_of_gt hp.2)).1)
    (hEv.mono fun p hp => (reg_integral_bounds m p.1 p.2 hm hp.1 (ne_of_gt hp.2)).2)
  rw [show alpha / (2 * Real.pi) = alpha / Real.pi * (1 / 2) by field_simp]
  exact hI.const_mul (alpha / Real.pi)

/-- Lower bound of the regulated denominator on the simplex, uniform in `t ≥ 0`. -/
private theorem regDen_floor (m t lam z x : ℝ) (ht : 0 ≤ t) (hz : z ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) (1 - z)) :
    min (m ^ 2) (lam ^ 2) / 2 ≤ (1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t + z * lam ^ 2 := by
  set μ := min (m ^ 2) (lam ^ 2)
  have hμm : μ ≤ m ^ 2 := min_le_left _ _
  have hμl : μ ≤ lam ^ 2 := min_le_right _ _
  have hμ0 : 0 ≤ μ := le_min (sq_nonneg m) (sq_nonneg lam)
  have hxt : 0 ≤ x * (1 - z - x) * t :=
    mul_nonneg (mul_nonneg hx.1 (by linarith [hx.2])) ht
  have hw : 0 ≤ 1 - z := by linarith [hz.2]
  nlinarith [mul_le_mul_of_nonneg_left hμm (sq_nonneg (1 - z)),
    mul_le_mul_of_nonneg_left hμl hz.1, mul_nonneg hμ0 (sq_nonneg (z - 1 / 2))]

/-- Continuity in the transfer at fixed positive photon mass: the regulated
Pauli integral tends to its zero-transfer value as `t → 0⁺`. -/
theorem schwinger_pauli_reg_transfer_continuity (alpha m lam : ℝ) (hm : 0 < m)
    (hlam : 0 < lam) :
    Tendsto (fun t => schwingerPauliRegIntegral alpha m t lam) (𝓝[≥] 0)
      (𝓝 (schwingerPauliRegIntegral alpha m 0 lam)) := by
  set κ := min (m ^ 2) (lam ^ 2) / 2 with hκ
  have hκpos : 0 < κ := by
    have : 0 < min (m ^ 2) (lam ^ 2) := lt_min (by positivity) (by positivity)
    rw [hκ]; linarith
  let g : ℝ → ℝ → ℝ → ℝ := fun t z x =>
    m ^ 2 * ((1 - z) * z) / max ((1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t + z * lam ^ 2) κ
  have hgc : Continuous fun q : (ℝ × ℝ) × ℝ => g q.1.1 q.1.2 q.2 := by
    have hden : Continuous fun q : (ℝ × ℝ) × ℝ =>
        max ((1 - q.1.2) ^ 2 * m ^ 2 + q.2 * (1 - q.1.2 - q.2) * q.1.1 + q.1.2 * lam ^ 2) κ :=
      (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ =>
        (1 - q.1.2) ^ 2 * m ^ 2 + q.2 * (1 - q.1.2 - q.2) * q.1.1 + q.1.2 * lam ^ 2).max
        continuous_const
    have hnum : Continuous fun q : (ℝ × ℝ) × ℝ => m ^ 2 * ((1 - q.1.2) * q.1.2) := by fun_prop
    exact hnum.div hden fun q => (lt_of_lt_of_le hκpos (le_max_right _ _)).ne'
  have hInner : Continuous fun p : ℝ × ℝ => ∫ x in (0 : ℝ)..(1 - p.2), g p.1 p.2 x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p : ℝ × ℝ => fun x => g p.1 p.2 x) hgc (by fun_prop)
  have hOuter : Continuous fun t => ∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - z), g t z x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t z => ∫ x in (0 : ℝ)..(1 - z), g t z x) hInner 0 1
  have hEq : ∀ t, 0 ≤ t → schwingerPauliRegIntegral alpha m t lam =
      alpha / Real.pi * ∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - z), g t z x := by
    intro t ht
    unfold schwingerPauliRegIntegral
    congr 1
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le zero_le_one] at hz
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith [hz.2])] at hx
    simp only [g]
    rw [max_eq_left (regDen_floor m t lam z x ht hz hx)]
  have hT := ((hOuter.const_mul (alpha / Real.pi)).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
  rw [hEq 0 le_rfl]
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hEq t ht).symm

/-- Static order of limits: at zero transfer, removing the photon mass gives
Schwinger's `alpha/(2π)` (QF-122). -/
theorem schwinger_pauli_reg_static_mass_removal (alpha m : ℝ) (hm : 0 < m) :
    Tendsto (fun lam => schwingerPauliRegIntegral alpha m 0 lam) (𝓝[>] 0)
      (𝓝 (alpha / (2 * Real.pi))) := by
  simp_rw [schwinger_pauli_reg_integral_zero_transfer]
  exact (schwinger_double_parameter_mass_removal alpha m hm).mono_left nhdsWithin_le_nhds

end Coelestis.QuantumFieldTheory
