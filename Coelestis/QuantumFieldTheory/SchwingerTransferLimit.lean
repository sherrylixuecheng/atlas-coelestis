import Coelestis.QuantumFieldTheory.SchwingerPauliIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.Basic

/-!
# QF-03 · Spacelike-transfer Pauli parameter integral and its zero-transfer limit

For a massless photon, positive pole mass `m` and spacelike momentum transfer
`t = -q² ≥ 0`, the one-loop Pauli parameter integral has the Feynman-parameter
denominator `(1-z)² m² + x(1-z-x) t`, where `z` is the photon parameter and
`x`, `1-z-x` are the fermion parameters. At `t = 0` this is the static
integral of QF-67.

Rescaling the inner fermion parameter by the length `1-z` of its interval
removes `z` from the denominator. The double integral then factorizes as
`alpha/(2π)` times `∫₀¹ m²/(m² + s(1-s)t) ds`. That kernel lies between
`m²/(m² + t/4)` and `1`, so the integral tends to the static value as
`t → 0⁺`. QF-67 evaluates the static value as `alpha/(2π)`.

Not covered: the projection of this integral from the QED vertex (see the
QF-03 assembly), timelike transfer, and the photon-mass regulator (QF-122).
Catalogue id: QF-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- One-loop Pauli parameter integral at spacelike transfer `t = -q²`, with a
massless photon. At `t = 0` it is `schwingerPauliParameterIntegral`. -/
noncomputable def schwingerPauliTransferIntegral (alpha m t : ℝ) : ℝ :=
  (alpha / Real.pi) *
    (∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - z),
      m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t))

/-- At zero transfer the integral is the static Pauli integral of QF-67. -/
theorem schwinger_pauli_transfer_integral_zero (alpha m : ℝ) :
    schwingerPauliTransferIntegral alpha m 0 = schwingerPauliParameterIntegral alpha m := by
  simp only [schwingerPauliTransferIntegral, schwingerPauliParameterIntegral, mul_zero, add_zero]

/-- Rescaling the fermion parameter factorizes the integral into the Schwinger
coefficient times the transfer kernel `∫₀¹ m²/(m² + s(1-s)t) ds`. -/
theorem schwinger_pauli_transfer_integral_eq (alpha m t : ℝ) (hm : 0 < m) (ht : 0 ≤ t) :
    schwingerPauliTransferIntegral alpha m t =
      alpha / (2 * Real.pi) * ∫ s in (0 : ℝ)..1, m ^ 2 / (m ^ 2 + s * (1 - s) * t) := by
  set K := ∫ s in (0 : ℝ)..1, m ^ 2 / (m ^ 2 + s * (1 - s) * t) with hK
  have hm2 : 0 < m ^ 2 := by positivity
  have hInner : ∀ z ∈ Ioo (0 : ℝ) 1,
      (∫ x in (0 : ℝ)..(1 - z),
        m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t)) = z * K := by
    intro z hz
    have hb : 0 < 1 - z := sub_pos.mpr hz.2
    have hScale := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ => m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t))
      (a := 0) (b := 1) hb.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hScale
    have hEq : (∫ s in (0 : ℝ)..1,
        m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + (1 - z) * s * (1 - z - (1 - z) * s) * t)) =
        ∫ s in (0 : ℝ)..1, (z / (1 - z)) * (m ^ 2 / (m ^ 2 + s * (1 - s) * t)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have hs1 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
      have hden : 0 < m ^ 2 + s * (1 - s) * t := by nlinarith [mul_nonneg hs1 ht]
      have hden' : (1 - z) ^ 2 * m ^ 2 + (1 - z) * s * (1 - z - (1 - z) * s) * t =
          (1 - z) ^ 2 * (m ^ 2 + s * (1 - s) * t) := by ring
      simp only
      rw [hden']
      field_simp [hb.ne', hden.ne']
    rw [intervalIntegral.integral_const_mul] at hEq
    have hInv : (∫ x in (0 : ℝ)..(1 - z),
        m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t)) =
        (1 - z) * ∫ s in (0 : ℝ)..1,
          m ^ 2 * ((1 - z) * z) /
            ((1 - z) ^ 2 * m ^ 2 + (1 - z) * s * (1 - z - (1 - z) * s) * t) := by
      rw [hScale, mul_inv_cancel_left₀ hb.ne']
    rw [hInv, hEq, ← mul_assoc, mul_div_cancel₀ z hb.ne']
  unfold schwingerPauliTransferIntegral
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one hInner,
    intervalIntegral.integral_mul_const, integral_id]
  ring

/-- The Pauli parameter integral tends to Schwinger's `alpha/(2π)` as the
spacelike transfer tends to zero; the static value is QF-67. -/
theorem schwinger_pauli_transfer_limit (alpha m : ℝ) (hm : 0 < m) :
    Tendsto (schwingerPauliTransferIntegral alpha m) (𝓝[≥] 0) (𝓝 (alpha / (2 * Real.pi))) := by
  have hm2 : 0 < m ^ 2 := by positivity
  let K : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, m ^ 2 / (m ^ 2 + s * (1 - s) * t)
  have hInt : ∀ t, 0 ≤ t →
      IntervalIntegrable (fun s : ℝ => m ^ 2 / (m ^ 2 + s * (1 - s) * t)) MeasureTheory.volume 0 1 := by
    intro t ht
    have hcont : Continuous (fun s : ℝ => m ^ 2 + s * (1 - s) * t) := by fun_prop
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div hcont.continuousOn ?_)
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hs1 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
    show m ^ 2 + s * (1 - s) * t ≠ 0
    nlinarith [mul_nonneg hs1 ht]
  have hUpper : ∀ t, 0 ≤ t → K t ≤ 1 := by
    intro t ht
    have h := intervalIntegral.integral_mono_on zero_le_one (hInt t ht)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun s hs => by
        have hs1 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
        have hden : 0 < m ^ 2 + s * (1 - s) * t := by nlinarith [mul_nonneg hs1 ht]
        rw [div_le_one hden]
        nlinarith [mul_nonneg hs1 ht])
    simpa using h
  have hLower : ∀ t, 0 ≤ t → m ^ 2 / (m ^ 2 + t / 4) ≤ K t := by
    intro t ht
    have h := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (c := m ^ 2 / (m ^ 2 + t / 4))) (hInt t ht) (fun s hs => by
        have hs1 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
        have hsq : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
        have hden : 0 < m ^ 2 + s * (1 - s) * t := by nlinarith [mul_nonneg hs1 ht]
        apply div_le_div_of_nonneg_left hm2.le hden
        nlinarith [mul_le_mul_of_nonneg_right hsq ht])
    simpa using h
  have hLowerLim : Tendsto (fun t : ℝ => m ^ 2 / (m ^ 2 + t / 4)) (𝓝[≥] 0) (𝓝 1) := by
    have hcont : Continuous (fun t : ℝ => m ^ 2 + t / 4) := by fun_prop
    have hc : ContinuousAt (fun t : ℝ => m ^ 2 / (m ^ 2 + t / 4)) 0 :=
      continuousAt_const.div hcont.continuousAt (by
        show m ^ 2 + (0 : ℝ) / 4 ≠ 0
        rw [zero_div, add_zero]; exact hm2.ne')
    have h := hc.tendsto
    simp only [zero_div, add_zero, div_self hm2.ne'] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hK : Tendsto K (𝓝[≥] 0) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowerLim tendsto_const_nhds
      (eventually_nhdsWithin_of_forall fun t ht => hLower t ht)
      (eventually_nhdsWithin_of_forall fun t ht => hUpper t ht)
  have hEq : (fun t => alpha / (2 * Real.pi) * K t) =ᶠ[𝓝[≥] 0]
      schwingerPauliTransferIntegral alpha m :=
    eventually_nhdsWithin_of_forall fun t ht =>
      (schwinger_pauli_transfer_integral_eq alpha m t hm ht).symm
  have hLim := (hK.const_mul (alpha / (2 * Real.pi))).congr' hEq
  rw [mul_one] at hLim
  exact hLim

end Coelestis.QuantumFieldTheory
