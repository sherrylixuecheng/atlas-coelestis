import Mathlib
import Coelestis.QuantumFieldTheory.CasimirModeCutoffSubtraction
import Coelestis.QuantumFieldTheory.CasimirRegulatedTransverseMode

/-!
# QF-26 · From the transverse frequency integral to the subtracted plate energy

For positive cutoff ε and normal-mode spacing Δ, the separated radial
frequency integral starts at Δs. Taking its upper cutoff to infinity yields
the transverse branch weight in the mode subtraction. Apply that identity
both to discrete normal indices and the continuum density in the same
normal coordinate. Their difference has the electromagnetic limit.
The two-polarization oscillator spectrum is the starting point.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The regulated radial frequency contribution at a single longitudinal index. -/
noncomputable def plateTransverseEnergy (ε Δ s : ℝ) : ℝ :=
  ∫ ω in Ioi (Δ*s), ω^2 * Real.exp (-ε*ω)

theorem plate_transverse_energy_weight (ε Δ s : ℝ) (hε : 0 < ε)
    (hΔ : 0 < Δ) (hs : 0 ≤ s) :
    plateTransverseEnergy ε Δ s = (ε⁻¹)^3 * plateCutoffWeight (ε*Δ) s := by
  have hbase : IntegrableOn (fun ω : ℝ => Real.exp (-ω) * ω^2) (Ioi 0) := by
    simpa [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two] using
      Real.GammaIntegral_convergent (s := 3) (by norm_num)
  have hscaled := (integrableOn_Ioi_comp_mul_left_iff
    (fun ω : ℝ => Real.exp (-ω) * ω^2) 0 hε).2 (by simpa using hbase)
  have heq (ω : ℝ) :
      ω^2 * Real.exp (-ε*ω) =
        (1 / ε^2) * (Real.exp (-(ε*ω)) * (ε*ω)^2) := by
    rw [show -ε*ω = -(ε*ω) by ring]
    field_simp [hε.ne'] <;> ring
  have hInt0 : IntegrableOn (fun ω : ℝ => ω^2 * Real.exp (-ε*ω)) (Ioi 0) := by
    simp_rw [heq]
    exact hscaled.const_mul _
  have hInt := hInt0.mono_set (Ioi_subset_Ioi (mul_nonneg hΔ.le hs))
  have hLimit := intervalIntegral_tendsto_integral_Ioi (Δ*s) hInt
    (tendsto_id : Tendsto (fun b : ℝ => b) atTop atTop)
  let P (ω : ℝ) :=
    Real.exp (-ε*ω) * (ω^2/ε + 2*ω/ε^2 + 2/ε^3)
  have hAtTop : Tendsto (fun b : ℝ => ε*b) atTop atTop := by
    simpa [mul_comm] using (tendsto_id.const_mul_atTop hε)
  have hP (n : ℕ) :
      Tendsto (fun b : ℝ => (ε*b)^n * Real.exp (-(ε*b))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hAtTop
  have hAux := ((hP 2).add ((hP 1).const_mul 2)).add ((hP 0).const_mul 2)
  simp only [add_zero, mul_zero] at hAux
  have hTail : Tendsto P atTop (𝓝 0) := by
    have h := hAux.const_mul ((ε⁻¹)^3)
    simp only [mul_zero] at h
    refine h.congr fun b => ?_
    dsimp [P]
    simp only [pow_one, pow_zero]
    simp_rw [show -(ε*b) = -ε*b by ring]
    rw [inv_pow]
    field_simp [hε.ne'] <;> ring
  have hEval : (∫ ω in Ioi (Δ*s), ω^2 * Real.exp (-ε*ω)) = P (Δ*s) := by
    apply tendsto_nhds_unique hLimit
    have h := (hTail.const_sub (P (Δ*s))).congr (fun b =>
      (casimir_regulated_frequency_integral ε (Δ*s) b hε.ne').symm)
    rw [sub_zero] at h
    exact h
  rw [plateTransverseEnergy, hEval]
  dsimp only [P, plateCutoffWeight]
  rw [inv_pow]
  simp_rw [show -(ε * Δ * s) = -ε * (Δ*s) by ring]
  field_simp [hε.ne'] <;> ring

/-- The discrete transverse energies minus the bulk transverse energy give the
cutoff mode energy in the same normalization. -/
noncomputable def plateTransverseRelativeEnergy (ℏ c A a ε : ℝ) : ℝ :=
  let Δ := Real.pi / a
  ℏ * c * A / (2 * Real.pi) *
    ((∑' n : ℕ, plateTransverseEnergy ε Δ n) - plateTransverseEnergy ε Δ 0 / 2 -
      ∫ s in Ioi 0, plateTransverseEnergy ε Δ s)

theorem plate_transverse_regulator_limit (ℏ c A a : ℝ) (ha : 0 < a) :
    Tendsto (plateTransverseRelativeEnergy ℏ c A a) (𝓝[>] (0 : ℝ))
      (𝓝 (-Real.pi^2 * ℏ * c * A / (720 * a^3))) := by
  refine (plate_electromagnetic_cutoff_limit ℏ c A a ha).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
  have hεpos : 0 < ε := hε
  let Δ := Real.pi / a
  have hΔ : 0 < Δ := div_pos Real.pi_pos ha
  have hWeight (s : ℝ) (hs : 0 ≤ s) := plate_transverse_energy_weight ε Δ s hεpos hΔ hs
  have hBulk :
      (∫ s in Ioi 0, plateTransverseEnergy ε Δ s) =
        ε⁻¹^3 * ∫ s in Ioi 0, plateCutoffWeight (ε*Δ) s := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun s hs => hWeight s (le_of_lt hs))
  unfold plateRegulatedEnergy plateTransverseRelativeEnergy plateCutoffRelative
  change _ = ℏ * c * A / (2 * Real.pi) *
    ((∑' n : ℕ, plateTransverseEnergy ε Δ n) - plateTransverseEnergy ε Δ 0 / 2 - _)
  have hDiscrete (n : ℕ) := hWeight (n : ℝ) (Nat.cast_nonneg n)
  rw [hBulk, hWeight 0 le_rfl]
  simp_rw [hDiscrete, tsum_mul_left]
  change ℏ * c * A * Δ^3 / (2 * Real.pi) *
    (((∑' n : ℕ, plateCutoffWeight (ε*Δ) n) - plateCutoffWeight (ε*Δ) 0 / 2 -
      ∫ s in Ioi 0, plateCutoffWeight (ε*Δ) s) / (ε*Δ)^3) = _
  rw [inv_pow]
  field_simp [hεpos.ne', hΔ.ne', Real.pi_ne_zero] <;> ring

end Coelestis.QuantumFieldTheory
