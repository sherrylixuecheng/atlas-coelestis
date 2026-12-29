import ContinuumMechanics.Contact.Hertz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# EA-42 · Work and energy under a Hertz contact load

Integrating the admitted Hertz load over a nonnegative approach gives the
stored compression energy, two fifths of load times approach. For an
undamped scalar contact trajectory of positive effective mass, the
Hertz force cancels the derivative of kinetic energy. If the trajectory
starts uncompressed and reaches a supplied zero-velocity turning point,
its approach there is determined by the incoming energy. The time of
the turning point, existence of an impact trajectory, and dissipation or
wave radiation are outside this model.
-/

set_option autoImplicit false

open Set
open ContinuumMechanics.Contact

namespace Coelestis.Elasticity

/-- Stored compression energy in the conservative Hertz load law. -/
noncomputable def hertzCompressionEnergy (R E δ : ℝ) : ℝ :=
  (8 / 15 : ℝ) * E * Real.sqrt R * δ ^ (5 / 2 : ℝ)

private theorem hertz_compression_energy_derivative (R E δ : ℝ) :
    HasDerivAt (hertzCompressionEnergy R E) (hertzLoad R E δ) δ := by
  have hd := (Real.hasDerivAt_rpow_const (x := δ) (p := 5 / 2)
    (Or.inr (by norm_num))).const_mul ((8 / 15 : ℝ) * E * Real.sqrt R)
  unfold hertzCompressionEnergy hertzLoad
  convert hd using 1
  rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]
  ring

/-- Compression energy is exactly the load work and equals two fifths of
the final load times the approach. -/
theorem hertz_compression_work (R E δ : ℝ) (hδ : 0 ≤ δ) :
    (∫ s in (0 : ℝ)..δ, hertzLoad R E s) = hertzCompressionEnergy R E δ ∧
      hertzCompressionEnergy R E δ = (2 / 5 : ℝ) * δ * hertzLoad R E δ := by
  have hContinuous : Continuous (hertzLoad R E) := by
    apply continuous_iff_continuousAt.mpr
    exact fun x => (hasDerivAt_hertzLoad R E x).continuousAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc (0 : ℝ) δ) => hertz_compression_energy_derivative R E s)
    (hContinuous.intervalIntegrable 0 δ)
  have hzero : hertzCompressionEnergy R E 0 = 0 := by
    simp [hertzCompressionEnergy, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]
  refine ⟨by simpa [hzero] using hFTC, ?_⟩
  unfold hertzCompressionEnergy hertzLoad
  rw [show δ ^ (5 / 2 : ℝ) = δ ^ (3 / 2 : ℝ) * δ by
    simpa only [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] using
      Real.rpow_add_one' (y := (3 / 2 : ℝ)) hδ (by norm_num)]
  ring

/-- Kinetic plus compression energy is constant along a supplied conservative
Hertz contact trajectory. -/
theorem hertz_contact_energy_conserved (R E M T : ℝ) (δ v : ℝ → ℝ) (hM : 0 < M)
    (hδ : ∀ s ∈ Icc 0 T, HasDerivAt δ (v s) s)
    (hv : ∀ s ∈ Icc 0 T, HasDerivAt v (-(hertzLoad R E (δ s)) / M) s)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    M / 2 * (v t) ^ 2 + hertzCompressionEnergy R E (δ t) =
      M / 2 * (v 0) ^ 2 + hertzCompressionEnergy R E (δ 0) := by
  let U (s : ℝ) := M / 2 * (v s) ^ 2 + hertzCompressionEnergy R E (δ s)
  have hDeriv (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt U 0 s := by
    have hkin := ((hv s hs).fun_pow 2).const_mul (M / 2)
    have hpot := (hertz_compression_energy_derivative R E (δ s)).comp s (hδ s hs)
    apply (hkin.add hpot).congr_deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hM.ne'] <;> ring
  have hIntegral : (∫ _s in (0 : ℝ)..t, (0 : ℝ)) = U t - U 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact hDeriv s ⟨hs.1, hs.2.trans ht.2⟩
    · exact continuous_const.intervalIntegrable _ _
  exact sub_eq_zero.mp (by simpa using hIntegral.symm)

/-- At a given nonnegative turning-point approach, the incoming kinetic
energy fixes the compression reached from an initially uncompressed state. -/
theorem hertz_turning_point_approach (R E M T : ℝ) (δ v : ℝ → ℝ)
    (hR : 0 < R) (hE : 0 < E) (hM : 0 < M) (hT : 0 ≤ T)
    (hδ : ∀ s ∈ Icc 0 T, HasDerivAt δ (v s) s)
    (hv : ∀ s ∈ Icc 0 T, HasDerivAt v (-(hertzLoad R E (δ s)) / M) s)
    (hInit : δ 0 = 0) (hStop : v T = 0) (hIndent : 0 ≤ δ T) :
    δ T = (15 * M * (v 0) ^ 2 / (16 * E * Real.sqrt R)) ^ (2 / 5 : ℝ) := by
  have hCons := hertz_contact_energy_conserved R E M T δ v hM hδ hv T ⟨hT, le_rfl⟩
  rw [hInit, hStop] at hCons
  simp only [hertzCompressionEnergy, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0),
    zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, zero_add] at hCons
  have hden : 0 < 16 * E * Real.sqrt R := by positivity
  have hPower : (δ T) ^ (5 / 2 : ℝ) = 15 * M * (v 0) ^ 2 / (16 * E * Real.sqrt R) := by
    apply (eq_div_iff hden.ne').2
    nlinarith only [hCons]
  calc
    δ T = ((δ T) ^ (5 / 2 : ℝ)) ^ ((5 / 2 : ℝ)⁻¹) :=
      (Real.rpow_rpow_inv hIndent (by norm_num : (5 / 2 : ℝ) ≠ 0)).symm
    _ = _ := by rw [hPower]; norm_num

end Coelestis.Elasticity
