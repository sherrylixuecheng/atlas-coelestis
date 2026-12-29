import Coelestis.Astrophysics.BondiMonatomicSubcriticalAssembly
import Mathlib.Tactic

/-!
# AC-16 · Calibrated monatomic Bondi density and speed at the inner endpoint

For steady spherical Newtonian monatomic inflow with `γ = 5/3`,
take actual classical density and inward speed on positive radii,
with the prescribed ambient state and exact mass and Bernoulli
equations. The calibrated inner Mach limit `m₀` is positive and
at most one. It determines both physical prefactors: the limits
of `(√r)³ρ` and `√r v` are `ρ∞A₀³` and `c∞m₀A₀`,
where `A₀=√(2GM/(c∞²(m₀²+3)))`. The normalized limiting flux
satisfies `Mdot (m₀²+3)² = 16 C m₀`.

The exact existence and uniqueness results for critical and
subcritical rates identify the Mach limit of an arbitrary flow in
this class. Multiply the actual Bernoulli equation by radius and
express it in the scaled density amplitude to obtain the prefactors.
Taking the limit of the actual mass equation gives the calibration.
At the critical rate the coefficients reduce to their Mach-one
values. No smoothness at the singular origin is asserted.
Catalogue id: AC-16.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- The calibrated limit of `√r (ρ/ρ∞)^(1/3)` at the inner endpoint. -/
noncomputable def bondiMonatomicInnerScale (p : BondiPhysicalParameters) (m : ℝ) : ℝ :=
  Real.sqrt (2 * p.G * p.M / (p.c ^ 2 * (m ^ 2 + 3)))

private lemma transfer_inner_mach (p : BondiPhysicalParameters)
    {ρ v ρ' v' : ℝ → ℝ} {m₀ : ℝ}
    (hρ : EqOn ρ ρ' (Ioi 0)) (hv : EqOn v v' (Ioi 0))
    (hm : Tendsto (bondiMonatomicFlowMach p ρ' v') (𝓝[>] (0 : ℝ)) (𝓝 m₀)) :
    Tendsto (bondiMonatomicFlowMach p ρ v) (𝓝[>] (0 : ℝ)) (𝓝 m₀) := by
  have hNear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  apply hm.congr'
  exact hNear.mono fun r hr => by
    unfold bondiMonatomicFlowMach
    rw [hρ hr, hv hr]

private lemma monatomic_inner_mach_exists (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ) (Mdot : ℝ) (hFlow : IsBondiMonatomicFlowAtRate p Mdot ρ v) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ ≤ 1 ∧
      Tendsto (bondiMonatomicFlowMach p ρ v) (𝓝[>] (0 : ℝ)) (𝓝 m₀) := by
  let C := bondiMonatomicCriticalFlux p
  have hC : 0 < C := by dsimp [C, bondiMonatomicCriticalFlux]; positivity [p.hG, p.hM, p.hc, p.hρinf]
  obtain ⟨hDensity, hSpeed, hFields, hFlux, hBern⟩ := hFlow
  have hMdot : 0 < Mdot := by
    rw [← hFlux 1 one_pos]
    positivity [(hFields 1 one_pos).1, (hFields 1 one_pos).2.1, Real.pi_pos]
  have hUpper : Mdot ≤ C :=
    (bondi_monatomic_global_flux_bound p ρ v Mdot
      (fun r hr => ⟨(hFields r hr).1, (hFields r hr).2.1⟩) hFlux hBern).2
  by_cases hEq : Mdot = C
  · have hCritical : IsBondiMonatomicCriticalFlow p ρ v :=
      ⟨hDensity, hSpeed, hFields, fun r hr => (hFlux r hr).trans hEq, hBern⟩
    obtain ⟨ρc, vc, hDensityC, hSpeedC, hFieldsC, hFluxC, hBernC, _, _, hMachC⟩ :=
      bondi_monatomic_classical_global_solution p
    have hCriticalC : IsBondiMonatomicCriticalFlow p ρc vc :=
      ⟨hDensityC, hSpeedC, hFieldsC, hFluxC, hBernC⟩
    obtain ⟨hρ, hv⟩ :=
      bondi_monatomic_critical_positive_axis_unique p ρ v ρc vc hCritical hCriticalC
    exact ⟨1, one_pos, le_rfl, transfer_inner_mach p hρ hv hMachC⟩
  · let fraction := Mdot / C
    have hPos : 0 < fraction := div_pos hMdot hC
    have hBelow : fraction < 1 := (div_lt_one hC).2 (lt_of_le_of_ne hUpper hEq)
    have hRate : fraction * C = Mdot := div_mul_cancel₀ _ hC.ne'
    have hOriginal : IsBondiMonatomicFlowAtRate p (fraction * C) ρ v :=
      ⟨hDensity, hSpeed, hFields, fun r hr => (hFlux r hr).trans hRate.symm, hBern⟩
    obtain ⟨ρs, vs, m₀, hsFlow, _, _, hm₀, hm₀One, hMachS⟩ :=
      bondi_monatomic_subcritical_classical_global_solution p fraction hPos hBelow
    obtain ⟨hρ, hv⟩ :=
      bondi_monatomic_subcritical_positive_axis_unique p fraction hPos hBelow ρ v ρs vs hOriginal hsFlow
    exact ⟨m₀, hm₀, hm₀One.le, transfer_inner_mach p hρ hv hMachS⟩

private noncomputable def scaledDensityAmplitude (p : BondiPhysicalParameters)
    (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.sqrt r * (ρ r / p.ρinf) ^ (1 / 3 : ℝ)

private lemma monatomic_scaled_equations (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ) (Mdot : ℝ) (hFlow : IsBondiMonatomicFlowAtRate p Mdot ρ v)
    (r : ℝ) (hr : 0 < r) :
    let A := scaledDensityAmplitude p ρ r
    let m := bondiMonatomicFlowMach p ρ v r
    A ^ 2 * (m ^ 2 + 3) = 3 * r + 2 * p.G * p.M / p.c ^ 2 ∧
    (Real.sqrt r) ^ 3 * ρ r = p.ρinf * A ^ 3 ∧
    Real.sqrt r * v r = p.c * m * A ∧
    Mdot = 4 * Real.pi * p.ρinf * p.c * m * A ^ 4 := by
  obtain ⟨_, _, hFields, hFlux, hBern⟩ := hFlow
  let q := ρ r / p.ρinf
  let a := q ^ (1 / 3 : ℝ)
  let A := scaledDensityAmplitude p ρ r
  let m := bondiMonatomicFlowMach p ρ v r
  have hq : 0 < q := div_pos (hFields r hr).1 p.hρinf
  have ha : 0 < a := Real.rpow_pos_of_pos hq _
  have hRho : ρ r = p.ρinf * a ^ 3 := by
    calc
      ρ r = p.ρinf * q := (mul_div_cancel₀ _ p.hρinf.ne').symm
      _ = _ := by
        congr 1
        dsimp only [a]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
        norm_num
  have hSound : bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) = p.c ^ 2 * a ^ 2 := by
    have hPow : a ^ 2 = q ^ (2 / 3 : ℝ) := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
      congr 1
      push_cast
      ring
    change p.c ^ 2 * q ^ ((5 / 3 : ℝ) - 1) = _
    rw [hPow, show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]
  have hm : m = v r / (p.c * a) := by
    change v r / Real.sqrt (bondiSoundSq (5 / 3) p.c p.ρinf (ρ r)) = _
    rw [hSound, ← mul_pow, Real.sqrt_sq (mul_pos p.hc ha).le]
  have hv : v r = p.c * a * m := by
    rw [hm, mul_div_cancel₀ _ (mul_pos p.hc ha).ne']
  have hA : A = Real.sqrt r * a := rfl
  have hA2 : A ^ 2 = r * a ^ 2 := by rw [hA, mul_pow, Real.sq_sqrt hr.le]
  have hA4 : A ^ 4 = r ^ 2 * a ^ 4 := by
    calc
      _ = (A ^ 2) ^ 2 := by ring
      _ = _ := by rw [hA2]; ring
  have hEnergy : p.c ^ 2 * (a ^ 2 * (m ^ 2 + 3)) = 2 * (p.G * p.M / r) + 3 * p.c ^ 2 := by
    have h := hBern r hr
    rw [hv, hSound] at h
    linear_combination 2 * h
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 p.hc.ne')
    rw [hA2]
    calc
      _ = r * (p.c ^ 2 * (a ^ 2 * (m ^ 2 + 3))) := by ring
      _ = _ := by rw [hEnergy]; field_simp [hr.ne', p.hc.ne']; ring
  · change (Real.sqrt r) ^ 3 * ρ r = p.ρinf * A ^ 3
    rw [hRho, hA]
    ring
  · change Real.sqrt r * v r = p.c * m * A
    rw [hv, hA]
    ring
  · rw [← hFlux r hr, hRho, hv, hA4]
    ring

/-- The limiting Mach number, flux calibration and both physical
inner coefficients for any actual monatomic classical Bondi flow. -/
theorem bondi_monatomic_inner_asymptotics (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ) (Mdot : ℝ) (hFlow : IsBondiMonatomicFlowAtRate p Mdot ρ v) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ ≤ 1 ∧
      Tendsto (bondiMonatomicFlowMach p ρ v) (𝓝[>] (0 : ℝ)) (𝓝 m₀) ∧
      Mdot * (m₀ ^ 2 + 3) ^ 2 = 16 * bondiMonatomicCriticalFlux p * m₀ ∧
      Tendsto (fun r => (Real.sqrt r) ^ 3 * ρ r) (𝓝[>] (0 : ℝ))
        (𝓝 (p.ρinf * (bondiMonatomicInnerScale p m₀) ^ 3)) ∧
      Tendsto (fun r => Real.sqrt r * v r) (𝓝[>] (0 : ℝ))
        (𝓝 (p.c * m₀ * bondiMonatomicInnerScale p m₀)) := by
  obtain ⟨m₀, hmPos, hmLe, hMach⟩ := monatomic_inner_mach_exists p ρ v Mdot hFlow
  let m := bondiMonatomicFlowMach p ρ v
  let A := scaledDensityAmplitude p ρ
  let A₀ := bondiMonatomicInnerScale p m₀
  have hNear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hRoot (r : ℝ) (hr : 0 < r) :
      A r = Real.sqrt ((3 * r + 2 * p.G * p.M / p.c ^ 2) / (m r ^ 2 + 3)) := by
    have hSquare : A r ^ 2 = (3 * r + 2 * p.G * p.M / p.c ^ 2) / (m r ^ 2 + 3) :=
      (eq_div_iff (by positivity : m r ^ 2 + 3 ≠ 0)).2
        (monatomic_scaled_equations p ρ v Mdot hFlow r hr).1
    have hRho : 0 < ρ r := (hFlow.2.2.1 r hr).1
    rw [← hSquare, Real.sqrt_sq]
    dsimp [A, scaledDensityAmplitude]
    positivity [hRho, p.hρinf]
  have hRadius : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hNumerator : Tendsto (fun r : ℝ => 3 * r + 2 * p.G * p.M / p.c ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * p.G * p.M / p.c ^ 2)) := by
    simpa only [mul_zero, zero_add] using (hRadius.const_mul 3).add_const (2 * p.G * p.M / p.c ^ 2)
  have hDenominator : Tendsto (fun r => m r ^ 2 + 3) (𝓝[>] (0 : ℝ)) (𝓝 (m₀ ^ 2 + 3)) :=
    (hMach.pow 2).add_const 3
  have hQuotient : Tendsto (fun r => (3 * r + 2 * p.G * p.M / p.c ^ 2) / (m r ^ 2 + 3))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * p.G * p.M / (p.c ^ 2 * (m₀ ^ 2 + 3)))) := by
    rw [← div_div]
    exact hNumerator.div hDenominator (by positivity)
  have hAmplitude : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 A₀) := by
    apply (Real.continuous_sqrt.continuousAt.tendsto.comp hQuotient).congr'
    exact hNear.mono fun r hr => (hRoot r hr).symm
  have hRhoLimit : Tendsto (fun r => (Real.sqrt r) ^ 3 * ρ r)
      (𝓝[>] (0 : ℝ)) (𝓝 (p.ρinf * A₀ ^ 3)) := by
    apply (tendsto_const_nhds.mul (hAmplitude.pow 3)).congr'
    exact hNear.mono fun r hr => (monatomic_scaled_equations p ρ v Mdot hFlow r hr).2.1.symm
  have hVelLimit : Tendsto (fun r => Real.sqrt r * v r)
      (𝓝[>] (0 : ℝ)) (𝓝 (p.c * m₀ * A₀)) := by
    apply ((tendsto_const_nhds.mul hMach).mul hAmplitude).congr'
    exact hNear.mono fun r hr => (monatomic_scaled_equations p ρ v Mdot hFlow r hr).2.2.1.symm
  have hMassEq : (fun _ : ℝ => Mdot) =ᶠ[𝓝[>] (0 : ℝ)]
      fun r => 4 * Real.pi * p.ρinf * p.c * m r * A r ^ 4 :=
    hNear.mono fun r hr => (monatomic_scaled_equations p ρ v Mdot hFlow r hr).2.2.2
  have hMassLimit : Tendsto (fun r => 4 * Real.pi * p.ρinf * p.c * m r * A r ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 (4 * Real.pi * p.ρinf * p.c * m₀ * A₀ ^ 4)) :=
    (tendsto_const_nhds.mul hMach).mul (hAmplitude.pow 4)
  have hMass := tendsto_nhds_unique (tendsto_const_nhds.congr' hMassEq) hMassLimit
  have hAmplitudeFourth : A₀ ^ 4 = (2 * p.G * p.M / (p.c ^ 2 * (m₀ ^ 2 + 3))) ^ 2 := by
    calc
      A₀ ^ 4 = (A₀ ^ 2) ^ 2 := by ring
      _ = _ := by
        dsimp only [A₀, bondiMonatomicInnerScale]
        rw [Real.sq_sqrt (by positivity [p.hG, p.hM, p.hc])]
  refine ⟨m₀, hmPos, hmLe, hMach, ?_, hRhoLimit, hVelLimit⟩
  rw [hMass, hAmplitudeFourth]
  unfold bondiMonatomicCriticalFlux
  field_simp [p.hc.ne', (show 0 < m₀ ^ 2 + 3 by positivity).ne']
  ring

/-- At the critical rate both inner coefficients have their explicit
Mach-one values, derived from the actual classical fields. -/
theorem bondi_monatomic_critical_inner_asymptotics (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ) (hFlow : IsBondiMonatomicCriticalFlow p ρ v) :
    Tendsto (fun r => (Real.sqrt r) ^ 3 * ρ r) (𝓝[>] (0 : ℝ))
      (𝓝 (p.ρinf * (Real.sqrt (p.G * p.M / (2 * p.c ^ 2))) ^ 3)) ∧
    Tendsto (fun r => Real.sqrt r * v r) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (p.G * p.M / 2))) := by
  let C := bondiMonatomicCriticalFlux p
  have hC : 0 < C := by
    dsimp only [C, bondiMonatomicCriticalFlux]
    positivity [p.hG, p.hM, p.hc, p.hρinf]
  obtain ⟨m₀, hmPos, _, _, hCalibrated, hDensity, hSpeed⟩ :=
    bondi_monatomic_inner_asymptotics p ρ v C hFlow
  have hCritical : (m₀ ^ 2 + 3) ^ 2 = 16 * m₀ := by
    apply mul_left_cancel₀ hC.ne'
    calc
      C * (m₀ ^ 2 + 3) ^ 2 = 16 * C * m₀ := hCalibrated
      _ = C * (16 * m₀) := by ring
  have hFactored : (m₀ - 1) ^ 2 * (m₀ ^ 2 + 2 * m₀ + 9) = 0 := by
    linear_combination hCritical
  have hPositive : 0 < m₀ ^ 2 + 2 * m₀ + 9 := by positivity
  have hMachOne : m₀ = 1 := by
    apply sub_eq_zero.mp
    apply mul_self_eq_zero.mp
    simpa only [pow_two] using (mul_eq_zero.mp hFactored).resolve_right hPositive.ne'
  have hScale : bondiMonatomicInnerScale p 1 = Real.sqrt (p.G * p.M / (2 * p.c ^ 2)) := by
    unfold bondiMonatomicInnerScale
    congr 1
    field_simp [p.hc.ne']
    <;> ring
  have hSpeedScale : p.c * Real.sqrt (p.G * p.M / (2 * p.c ^ 2)) =
      Real.sqrt (p.G * p.M / 2) := by
    apply (sq_eq_sq₀ (mul_nonneg p.hc.le (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)).1
    rw [mul_pow, Real.sq_sqrt (by positivity [p.hG, p.hM, p.hc]),
      Real.sq_sqrt (by positivity [p.hG, p.hM])]
    field_simp [p.hc.ne']
  rw [hMachOne, hScale] at hDensity hSpeed
  exact ⟨hDensity, by simpa only [mul_one, hSpeedScale] using hSpeed⟩

end Coelestis.Astrophysics
