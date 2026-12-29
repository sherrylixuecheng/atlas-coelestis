import Coelestis.ParticlePhysics.AxialAnomalySpectralFlow

/-!
# Exponentially regulated axial charge with zero-mode endpoints

Catalogue id: PP-62, related parent PP-10. Written by GPT-6.2 Sol medium.
Reuses the exponential regulator, gapped charge limits and counted lowest Landau level
from `AxialAnomalySpectralFlow` (Claude Opus 5.5 medium).

For massless fermions on a circle of positive length with frozen strictly negative-energy
initial occupations, the regularized charge changes apply even when a momentum level is
exactly zero at an endpoint. At integer measured phase the two geometric tails cancel;
the unoccupied zero mode contributes −1/2 to each sector of the reference vacuum. The
finite interval between occupation thresholds supplies the remaining contribution.
Integration of the electric field and the counted Landau degeneracy give the longitudinal
and uniform parallel-field forms. The T⁴ operator on the full smooth twisted-periodic
domain and the local axial-current divergence equation lie outside this module.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.ParticlePhysics

private theorem integerPhase_reference_sum (k : ℤ) {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℤ => ((if n < k then (1 : ℝ) else 0) - 1 / 2) *
      Real.exp (-(a * |(n : ℝ) - (k : ℝ)|))) (-(1 / 2)) := by
  let q := Real.exp (-a)
  have hqNonneg : 0 ≤ q := (Real.exp_pos _).le
  have hqLt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hGeo := hasSum_geometric_of_lt_one hqNonneg hqLt
  rw [← (Equiv.addRight k).hasSum_iff]
  have hPos := hGeo.mul_left (-(1 / 2) : ℝ)
  have hNeg := hGeo.mul_left ((1 / 2 : ℝ) * q)
  have hSum := HasSum.of_nat_of_neg_add_one
    (f := (fun n : ℤ => ((if n < k then (1 : ℝ) else 0) - 1 / 2) *
      Real.exp (-(a * |(n : ℝ) - (k : ℝ)|))) ∘ (Equiv.addRight k))
    (hPos.congr_fun ?_) (hNeg.congr_fun ?_)
  · convert hSum using 1
    have hq : 1 - q ≠ 0 := sub_ne_zero.mpr hqLt.ne'
    field_simp [hq]
    ring
  · intro j
    simp only [Function.comp_apply, Equiv.coe_addRight]
    rw [ite_eq_right (by omega), Int.cast_add, Int.cast_natCast, add_sub_cancel_right,
      abs_of_nonneg (Nat.cast_nonneg j), show -(a * (j : ℝ)) = (j : ℝ) * (-a) by ring,
      Real.exp_natCast_mul]
    ring
  · intro j
    simp only [Function.comp_apply, Equiv.coe_addRight]
    rw [ite_eq_left (by omega), Int.cast_add, add_sub_cancel_right, Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one, abs_neg, abs_of_nonneg (by positivity)]
    have hExp : Real.exp (-(a * ((j : ℝ) + 1))) = q * q ^ j := by
      rw [show -(a * ((j : ℝ) + 1)) = -a + (j : ℝ) * (-a) by ring,
        Real.exp_add, Real.exp_natCast_mul]
    rw [hExp]
    ring

private theorem finiteOccupationChange (m k : ℤ) :
    ∑ n ∈ Finset.Ico (min m k) (max m k),
      ((if n < m then (1 : ℝ) else 0) - (if n < k then 1 else 0)) = (m : ℝ) - k := by
  rcases le_total m k with hmk | hkm
  · rw [min_eq_left hmk, max_eq_right hmk]
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℝ))]
    · have hSize : (((k - m).toNat : ℕ) : ℝ) = ((k - m : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hmk)
      rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, hSize]
      push_cast
      ring
    · intro n hn
      rw [Finset.mem_Ico] at hn
      rw [ite_eq_right (by omega), ite_eq_left hn.2]
      norm_num
  · rw [min_eq_right hkm, max_eq_left hkm]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
    · have hSize : (((m - k).toNat : ℕ) : ℝ) = ((m - k : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hkm)
      rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, hSize]
      push_cast
      ring
    · intro n hn
      rw [Finset.mem_Ico] at hn
      rw [ite_eq_left hn.2, ite_eq_right (by omega)]
      norm_num

private theorem integerPhase_charge_tendsto (m k : ℤ) :
    Tendsto (fun a : ℝ => ∑' n : ℤ, ((if n < m then (1 : ℝ) else 0) - 1 / 2) *
      Real.exp (-(a * |(n : ℝ) - (k : ℝ)|))) (𝓝[>] 0) (𝓝 ((m : ℝ) - k - 1 / 2)) := by
  let s := Finset.Ico (min m k) (max m k)
  let changeAt (a : ℝ) := ∑ n ∈ s,
    ((if n < m then (1 : ℝ) else 0) - (if n < k then 1 else 0)) *
      Real.exp (-(a * |(n : ℝ) - (k : ℝ)|))
  have hCont : Continuous changeAt := by fun_prop
  have hAtZero : changeAt 0 = (m : ℝ) - k := by
    simpa only [changeAt, zero_mul, neg_zero, Real.exp_zero, mul_one, s] using
      finiteOccupationChange m k
  have hChange : Tendsto changeAt (𝓝[>] 0) (𝓝 ((m : ℝ) - k)) := by
    rw [← hAtZero]
    exact (hCont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hLimit := hChange.sub_const (1 / 2)
  apply hLimit.congr'
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  have hFinite : HasSum (fun n : ℤ =>
      ((if n < m then (1 : ℝ) else 0) - (if n < k then 1 else 0)) *
        Real.exp (-(a * |(n : ℝ) - (k : ℝ)|))) (changeAt a) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    change n ∉ Finset.Ico (min m k) (max m k) at hn
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
    rcases hn with hn | hn
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), sub_self, zero_mul]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self, zero_mul]
  have hTotal := hFinite.add (integerPhase_reference_sum k ha)
  rw [sub_eq_add_neg, ← hTotal.tsum_eq]
  congr 1
  funext n
  ring

private theorem rightEnergy_scaled {e L : ℝ} (hL : 0 < L) (A : ℝ) (n : ℤ) :
    rightEnergy e L A n = (2 * Real.pi / L) * ((n : ℝ) - fluxPhase e L A) := by
  unfold rightEnergy fluxPhase
  field_simp

private theorem cutoff_scale_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a : ℝ => a * c) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h : Tendsto (fun a : ℝ => a * c) (𝓝 0) (𝓝 (0 * c)) := tendsto_id.mul_const c
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    exact mul_pos ha hc

private theorem rightCharge_tendsto_all {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    Tendsto (regRightCharge e L A₀ A₁) (𝓝[>] 0)
      (𝓝 ((⌈fluxPhase e L A₀⌉ : ℝ) - fluxPhase e L A₁ - 1 / 2)) := by
  by_cases hGap : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁
  · exact regRightCharge_tendsto hL A₀ A₁ hGap
  push Not at hGap
  obtain ⟨k, hk⟩ := hGap
  have hc : 0 < 2 * Real.pi / L := by positivity
  rw [← hk]
  apply ((integerPhase_charge_tendsto ⌈fluxPhase e L A₀⌉ k).comp
    (cutoff_scale_tendsto hc)).congr
  intro a
  simp only [Function.comp_apply, regRightCharge]
  congr 1
  funext n
  have hOcc : rightEnergy e L A₀ n < 0 ↔ n < ⌈fluxPhase e L A₀⌉ := by
    rw [rightEnergy_scaled hL, ← smul_eq_mul, smul_neg_iff_of_pos_left hc, sub_neg]
    exact Int.lt_ceil.symm
  have hAbs : |rightEnergy e L A₁ n| = (2 * Real.pi / L) * |(n : ℝ) - (k : ℝ)| := by
    rw [rightEnergy_scaled hL, abs_mul, abs_of_pos hc, ← hk]
  simp only [hOcc, hAbs, mul_assoc]

private theorem leftCharge_tendsto_all {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    Tendsto (regLeftCharge e L A₀ A₁) (𝓝[>] 0)
      (𝓝 (fluxPhase e L A₁ - (⌊fluxPhase e L A₀⌋ : ℝ) - 1 / 2)) := by
  by_cases hGap : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁
  · exact regLeftCharge_tendsto hL A₀ A₁ hGap
  push Not at hGap
  obtain ⟨k, hk⟩ := hGap
  have hc : 0 < 2 * Real.pi / L := by positivity
  have h := ((integerPhase_charge_tendsto (⌊fluxPhase e L A₀⌋ + 1) k).comp
    (cutoff_scale_tendsto hc)).neg
  have hValue : -((((⌊fluxPhase e L A₀⌋ + 1 : ℤ) : ℝ)) - k - 1 / 2) =
      fluxPhase e L A₁ - (⌊fluxPhase e L A₀⌋ : ℝ) - 1 / 2 := by
    rw [← hk]
    push_cast
    ring
  rw [hValue] at h
  apply h.congr
  intro a
  simp only [Function.comp_apply, regLeftCharge]
  rw [← tsum_neg]
  congr 1
  funext n
  have hOpp (A : ℝ) : leftEnergy e L A n = -rightEnergy e L A n := rfl
  have hOcc : leftEnergy e L A₀ n < 0 ↔ ¬ n < ⌊fluxPhase e L A₀⌋ + 1 := by
    rw [hOpp, neg_neg_iff_pos, rightEnergy_scaled hL, mul_pos_iff_of_pos_left hc, sub_pos,
      not_lt, Int.add_one_le_iff, Int.floor_lt]
  have hAbs : |leftEnergy e L A₁ n| = (2 * Real.pi / L) * |(n : ℝ) - (k : ℝ)| := by
    rw [hOpp, abs_neg, rightEnergy_scaled hL, abs_mul, abs_of_pos hc, ← hk]
  simp only [hOcc, hAbs, mul_assoc]
  split_ifs <;> ring

/-- The frozen circle regulator gives the axial charge change at arbitrary endpoints, and the
initial vector charge is preserved even when a zero mode is present. -/
theorem regularized_axial_and_vector_change_all_endpoints {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    Tendsto (regAxialChange e L A₀ A₁) (𝓝[>] 0) (𝓝 (-(e * L * (A₁ - A₀) / Real.pi))) ∧
    Tendsto (fun a => (regRightCharge e L A₀ A₁ a + regLeftCharge e L A₀ A₁ a) -
      (regRightCharge e L A₀ A₀ a + regLeftCharge e L A₀ A₀ a)) (𝓝[>] 0) (𝓝 0) := by
  have hR₁ := rightCharge_tendsto_all (e := e) hL A₀ A₁
  have hL₁ := leftCharge_tendsto_all (e := e) hL A₀ A₁
  have hR₀ := rightCharge_tendsto_all (e := e) hL A₀ A₀
  have hL₀ := leftCharge_tendsto_all (e := e) hL A₀ A₀
  constructor
  · have h := (hR₁.sub hL₁).sub (hR₀.sub hL₀)
    have hVal : (⌈fluxPhase e L A₀⌉ : ℝ) - fluxPhase e L A₁ - 1 / 2 -
        (fluxPhase e L A₁ - (⌊fluxPhase e L A₀⌋ : ℝ) - 1 / 2) -
        ((⌈fluxPhase e L A₀⌉ : ℝ) - fluxPhase e L A₀ - 1 / 2 -
          (fluxPhase e L A₀ - (⌊fluxPhase e L A₀⌋ : ℝ) - 1 / 2)) =
        -(e * L * (A₁ - A₀) / Real.pi) := by
      unfold fluxPhase
      field_simp [Real.pi_ne_zero]
      <;> ring
    rw [hVal] at h
    exact h
  · have h := (hR₁.add hL₁).sub (hR₀.add hL₀)
    have hVal : (⌈fluxPhase e L A₀⌉ : ℝ) - fluxPhase e L A₁ - 1 / 2 +
        (fluxPhase e L A₁ - (⌊fluxPhase e L A₀⌋ : ℝ) - 1 / 2) -
        ((⌈fluxPhase e L A₀⌉ : ℝ) - fluxPhase e L A₀ - 1 / 2 +
          (fluxPhase e L A₀ - (⌊fluxPhase e L A₀⌋ : ℝ) - 1 / 2)) = 0 := by ring
    rw [hVal] at h
    exact h

/-- The total regulated vector charge depends only on the initial phase. With strict
negative-energy occupation, the result is `-1` at integer initial phase and `0` elsewhere. -/
theorem regularized_vector_charge_all_endpoints {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    Tendsto (fun a => regRightCharge e L A₀ A₁ a + regLeftCharge e L A₀ A₁ a) (𝓝[>] 0)
      (𝓝 ((⌈fluxPhase e L A₀⌉ : ℝ) - (⌊fluxPhase e L A₀⌋ : ℝ) - 1)) := by
  have h := (rightCharge_tendsto_all (e := e) hL A₀ A₁).add (leftCharge_tendsto_all (e := e) hL A₀ A₁)
  have hVal :
      (⌈fluxPhase e L A₀⌉ : ℝ) - fluxPhase e L A₁ - 1 / 2 +
          (fluxPhase e L A₁ - (⌊fluxPhase e L A₀⌋ : ℝ) - 1 / 2) =
        (⌈fluxPhase e L A₀⌉ : ℝ) - (⌊fluxPhase e L A₀⌋ : ℝ) - 1 := by ring
  rw [hVal] at h
  exact h

/-- The vacuum axial charge has the gapped sawtooth away from integers and a zero
value at integer phase, when both zero-energy modes are empty. -/
theorem regularized_vacuum_axial_charge_all_endpoints {e L : ℝ} (hL : 0 < L) (A : ℝ) :
    Tendsto (fun a => regRightCharge e L A A a - regLeftCharge e L A A a) (𝓝[>] 0)
      (𝓝 ((⌈fluxPhase e L A⌉ : ℝ) + (⌊fluxPhase e L A⌋ : ℝ) - 2 * fluxPhase e L A)) := by
  have h := (rightCharge_tendsto_all (e := e) hL A A).sub (leftCharge_tendsto_all (e := e) hL A A)
  have hVal : (⌈fluxPhase e L A⌉ : ℝ) - fluxPhase e L A - 1 / 2 -
        (fluxPhase e L A - (⌊fluxPhase e L A⌋ : ℝ) - 1 / 2) =
      (⌈fluxPhase e L A⌉ : ℝ) + (⌊fluxPhase e L A⌋ : ℝ) - 2 * fluxPhase e L A := by ring
  rw [hVal] at h
  exact h

/-- Regularized integrated anomaly: with `E = −dA/dt`, the regularized axial charge changes by
`(e/π) L ∫ E dt` for any field history, including endpoints with zero modes. -/
theorem regularized_axial_anomaly_electric_field_all_endpoints {e L : ℝ} (hL : 0 < L) (A E : ℝ → ℝ)
    (t₀ t₁ : ℝ) (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁) :
    Tendsto (regAxialChange e L (A t₀) (A t₁)) (𝓝[>] 0)
      (𝓝 (e / Real.pi * L * ∫ t in t₀..t₁, E t)) := by
  have hFTC : ∫ t in t₀..t₁, -E t = A t₁ - A t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hField t) hInt.neg
  rw [intervalIntegral.integral_neg] at hFTC
  have hE : ∫ t in t₀..t₁, E t = -(A t₁ - A t₀) := by linarith
  have hval : e / Real.pi * L * ∫ t in t₀..t₁, E t = -(e * L * (A t₁ - A t₀) / Real.pi) := by
    rw [hE]
    ring
  rw [hval]
  exact (regularized_axial_and_vector_change_all_endpoints hL (A t₀) (A t₁)).1

/-- Regularized 3+1 lowest-Landau-level anomaly with counted degeneracy and no integrality
assumption on the flux change along `z`, including endpoints with zero modes. -/
theorem regularized_axial_anomaly_landau_all_endpoints {e B Lx Ly Lz : ℝ} (hLx : 0 < Lx)
    (hLz : 0 < Lz) (N : ℕ) (hN : 0 < N) (hFluxB : e * B * Lx * Ly = 2 * Real.pi * N)
    (A E : ℝ → ℝ) (t₀ t₁ : ℝ)
    (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁) :
    Tendsto (fun δ => ((landauGuidingCentres e B Lx Ly).ncard : ℝ) *
        regAxialChange e Lz (A t₀) (A t₁) δ) (𝓝[>] 0)
      (𝓝 (e ^ 2 * B * (Lx * Ly * Lz) / (2 * Real.pi ^ 2) * ∫ t in t₀..t₁, E t)) := by
  have h := (regularized_axial_anomaly_electric_field_all_endpoints (e := e) hLz A E t₀ t₁ hField hInt).const_mul ((landauGuidingCentres e B Lx Ly).ncard : ℝ)
  have hval : ((landauGuidingCentres e B Lx Ly).ncard : ℝ) *
      (e / Real.pi * Lz * ∫ t in t₀..t₁, E t) =
      e ^ 2 * B * (Lx * Ly * Lz) / (2 * Real.pi ^ 2) * ∫ t in t₀..t₁, E t := by
    rw [landau_degeneracy hLx N hN hFluxB]
    have hNval : (N : ℝ) = e * B * Lx * Ly / (2 * Real.pi) := by
      rw [hFluxB]; field_simp
    rw [hNval]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hval] at h
  exact h

end Coelestis.ParticlePhysics
