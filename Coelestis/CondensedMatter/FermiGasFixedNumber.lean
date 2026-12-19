import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# CD-44 · Fixed-mean-number heat capacity from finite grand-canonical occupations

For finitely many one-particle levels εᵢ let pᵢ(T)=1/(1+exp((εᵢ−μ(T))/T))
in units k_B=1. If the mean particle number is stationary at positive T,
differentiation and elimination of μ′ give the weighted-variance form
C=(M₂−M₁²/M₀)/T² with Mₖ=Σ pᵢ(1−pᵢ)(εᵢ−μ)^k. This verifies the
derivative at a point before a density-of-states or Sommerfeld limit.
An exactly fixed particle number in the canonical ensemble is not assumed.
-/

namespace Coelestis.CondensedMatter

/-- Grand-canonical occupation of a one-particle level. -/
noncomputable def fermiOccupation (ε μ T : ℝ) : ℝ :=
  (1 + Real.exp ((ε - μ) / T))⁻¹

/-- Weight p(1-p), expressed in exponential form. -/
noncomputable def fermiThermalWeight (ε μ T : ℝ) : ℝ :=
  Real.exp ((ε - μ) / T) / (1 + Real.exp ((ε - μ) / T)) ^ 2

/-- Thermal moments of the finite set of levels about the chemical potential. -/
noncomputable def fermiThermalMoment {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ T : ℝ) (k : ℕ) : ℝ :=
  ∑ i, fermiThermalWeight (ε i) μ T * (ε i - μ) ^ k

/-- Eliminating the derivative of the chemical potential at fixed mean particle number. -/
theorem fermi_fixed_number_heat_capacity {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) {μ : ℝ → ℝ} {T μdot : ℝ} (hT : 0 < T)
    (hμ : HasDerivAt μ μdot T) (hM : fermiThermalMoment ε (μ T) T 0 ≠ 0)
    (hN : HasDerivAt (fun t => ∑ i, fermiOccupation (ε i) (μ t) t) 0 T) :
    HasDerivAt (fun t => ∑ i, ε i * fermiOccupation (ε i) (μ t) t)
      ((fermiThermalMoment ε (μ T) T 2 -
        fermiThermalMoment ε (μ T) T 1 ^ 2 / fermiThermalMoment ε (μ T) T 0) / T ^ 2) T := by
  let z := fun i => ε i - μ T
  let w := fun i => fermiThermalWeight (ε i) (μ T) T
  have hOcc (i : ι) : HasDerivAt (fun t => fermiOccupation (ε i) (μ t) t)
      (w i * (μdot / T + z i / T ^ 2)) T := by
    have hh := (hμ.const_sub (ε i)).div (hasDerivAt_id T) hT.ne'
    have he := hh.exp.const_add 1
    have hpos : 0 < 1 + Real.exp ((ε i - μ T) / T) :=
      add_pos zero_lt_one (Real.exp_pos _)
    convert he.inv hpos.ne' using 1
    · rfl
    · dsimp [w, z, fermiThermalWeight]
      field_simp [hT.ne', hpos.ne']
      ring
  have hWeighted (a : ι → ℝ) :
      HasDerivAt (fun t => ∑ i, a i * fermiOccupation (ε i) (μ t) t)
        (μdot / T * (∑ i, a i * w i) + (1 / T ^ 2) * (∑ i, a i * w i * z i)) T := by
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hOcc i).const_mul (a i)) using 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hNum : μdot / T * fermiThermalMoment ε (μ T) T 0 +
      (1 / T ^ 2) * fermiThermalMoment ε (μ T) T 1 = 0 := by
    have hNumDeriv := hWeighted (fun _ => 1)
    simp only [one_mul] at hNumDeriv
    simpa [fermiThermalMoment, w, z, mul_comm] using hNumDeriv.unique hN
  have hChoice : μdot / T = -(fermiThermalMoment ε (μ T) T 1 /
      (T ^ 2 * fermiThermalMoment ε (μ T) T 0)) := by
    rw [← neg_div]
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hT.ne') hM)).2
    field_simp [hT.ne'] at hNum ⊢
    linear_combination hNum
  have hRel : HasDerivAt (fun t => ∑ i, z i * fermiOccupation (ε i) (μ t) t)
      (μdot / T * fermiThermalMoment ε (μ T) T 1 +
        (1 / T ^ 2) * fermiThermalMoment ε (μ T) T 2) T := by
    convert hWeighted z using 1
    unfold fermiThermalMoment
    dsimp [z, w]
    simp only [pow_one, pow_two]
    congr 1 <;> congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  rw [hChoice] at hRel
  convert hRel.fun_add (hN.const_mul (μ T)) using 1
  · funext t
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [z]
    ring
  · field_simp [hT.ne', hM]
    ring

end Coelestis.CondensedMatter
