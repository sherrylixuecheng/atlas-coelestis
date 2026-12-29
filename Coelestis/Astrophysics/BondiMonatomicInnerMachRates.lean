import Coelestis.Astrophysics.BondiMonatomicFluxSelectionAssembly
import Coelestis.Astrophysics.BondiMonatomicInnerAsymptoticsAssembly

/-!
# AC-55 · Inner Mach approach rates of monatomic Bondi inflow

For steady spherical Newtonian inflow at `γ = 5/3`, use positive classical
density and inward speed on the positive radius axis. The two steady
conservation equations hold exactly and the fields match ambient density
and zero speed at infinity. The limiting Mach number is calibrated by
the flux. For subcritical flux the inner Mach deficit has a positive
linear coefficient in radius. The critical profile approaches Mach one
with a positive square-root coefficient.

Eliminate density from the steady equations and subtract the limiting
polynomial. Its linear factor is nonzero at a subcritical inner Mach
number. At critical flux the polynomial has a double root, and strict
subsonicity of the critical profile fixes the sign of the square root.
Catalogue ids: AC-16, AC-55.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

open private normalized_monatomic_flux from Coelestis.Astrophysics.BondiMonatomicFluxSelectionAssembly

private lemma monatomic_rate_equation (p : BondiPhysicalParameters) (ρ v : ℝ → ℝ)
    (Mdot : ℝ) (hFlow : IsBondiMonatomicFlowAtRate p Mdot ρ v) (r : ℝ) (hr : 0 < r) :
    let m := bondiMonatomicFlowMach p ρ v r
    let k := p.c ^ 2 / (p.G * p.M)
    Mdot * (m ^ 2 + 3) ^ 2 =
      4 * bondiMonatomicCriticalFlux p * m * (3 * (k * r) + 2) ^ 2 := by
  have h := normalized_monatomic_flux p ρ v Mdot hr (hFlow.2.2.1 r hr).1
    (hFlow.2.2.2.1 r hr) (hFlow.2.2.2.2 r hr)
  rw [show bondiMonatomicRadiusRatio p r = (p.c ^ 2 / (p.G * p.M)) * r by
    unfold bondiMonatomicRadiusRatio
    rw [div_mul_eq_mul_div, mul_comm (p.c ^ 2) r]] at h
  exact h

/-- Below critical flux the inner Mach deficit is asymptotically linear in radius. -/
theorem bondi_monatomic_subcritical_inner_mach_rate (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ) (Mdot : ℝ) (hFlow : IsBondiMonatomicFlowAtRate p Mdot ρ v)
    (hSub : Mdot < bondiMonatomicCriticalFlux p) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ < 1 ∧
      Tendsto (bondiMonatomicFlowMach p ρ v) (𝓝[>] (0 : ℝ)) (𝓝 m₀) ∧
      Tendsto (fun r => (m₀ - bondiMonatomicFlowMach p ρ v r) / r)
        (𝓝[>] (0 : ℝ)) (𝓝 (p.c ^ 2 * m₀ * (m₀ ^ 2 + 3) / (p.G * p.M * (1 - m₀ ^ 2)))) := by
  let C := bondiMonatomicCriticalFlux p
  let m := bondiMonatomicFlowMach p ρ v
  let k := p.c ^ 2 / (p.G * p.M)
  obtain ⟨m₀, hmPos, hmLe, hm, hCalibration, _, _⟩ :=
    bondi_monatomic_inner_asymptotics p ρ v Mdot hFlow
  have hmLt : m₀ < 1 := lt_of_le_of_ne hmLe (by
    intro h
    rw [h] at hCalibration
    norm_num at hCalibration
    linarith)
  refine ⟨m₀, hmPos, hmLt, hm, ?_⟩
  let D (z : ℝ) := 9 - z * m₀ * (6 + z ^ 2 + z * m₀ + m₀ ^ 2)
  have hD : D m₀ = 3 * (1 - m₀ ^ 2) * (m₀ ^ 2 + 3) := by dsimp [D]; ring
  have hmSq : m₀ ^ 2 < 1 := by nlinarith [mul_pos hmPos (sub_pos.mpr hmLt)]
  have hDPos : 0 < D m₀ := by rw [hD]; positivity
  have hC : 0 < C := by
    dsimp [C, bondiMonatomicCriticalFlux]
    positivity [p.hG, p.hM, p.hc, p.hρinf, Real.pi_pos]
  have hRad : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hDL : Tendsto (fun r => D (m r)) (𝓝[>] (0 : ℝ)) (𝓝 (D m₀)) :=
    ((show Continuous D by dsimp [D]; fun_prop).continuousAt (x := m₀)).tendsto.comp hm
  let N (r z : ℝ) := z * (m₀ ^ 2 + 3) ^ 2 * (9 * k ^ 2 * r + 12 * k) / 4
  have hNL : Tendsto (fun r => N r (m r)) (𝓝[>] (0 : ℝ)) (𝓝 (N 0 m₀)) := by
    dsimp [N]
    exact ((hm.mul_const _).mul ((hRad.const_mul _).add_const _)).div_const _
  have hTarget : N 0 m₀ / D m₀ =
      p.c ^ 2 * m₀ * (m₀ ^ 2 + 3) / (p.G * p.M * (1 - m₀ ^ 2)) := by
    rw [hD]
    dsimp [N, k]
    field_simp [p.hG.ne', p.hM.ne', (sub_pos.mpr hmSq).ne',
      (show 0 < m₀ ^ 2 + 3 by positivity).ne']
    <;> ring
  rw [← hTarget]
  apply (hNL.div hDL hDPos.ne').congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hDL.eventually_ne hDPos.ne'] with r hr hDr
  have he := monatomic_rate_equation p ρ v Mdot hFlow r hr
  change Mdot * (m r ^ 2 + 3) ^ 2 = 4 * C * m r * (3 * (k * r) + 2) ^ 2 at he
  have hEliminate : 4 * C * ((m₀ - m r) * D (m r) - r * N r (m r)) = 0 := by
    dsimp only [D, N]
    linear_combination ((m₀ ^ 2 + 3) ^ 2 * he - (m r ^ 2 + 3) ^ 2 * hCalibration) / 4
  have hFactor : (m₀ - m r) * D (m r) = r * N r (m r) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hEliminate).resolve_left (by positivity))
  change N r (m r) / D (m r) = (m₀ - m r) / r
  apply (div_eq_div_iff hDr (mem_Ioi.mp hr).ne').2
  rw [mul_comm (N r (m r)) r, hFactor]

/-- At critical flux the inner Mach deficit is asymptotically proportional to the square root of radius. -/
theorem bondi_monatomic_critical_inner_mach_rate (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ) (hFlow : IsBondiMonatomicCriticalFlow p ρ v) :
    Tendsto (fun r => (1 - bondiMonatomicFlowMach p ρ v r) / Real.sqrt r)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.sqrt (p.c ^ 2 / (p.G * p.M)))) := by
  let C := bondiMonatomicCriticalFlux p
  let m := bondiMonatomicFlowMach p ρ v
  let k := p.c ^ 2 / (p.G * p.M)
  obtain ⟨ρc, vc, hDensity, hSpeed, hFields, hFlux, hBern, _, hSub, hmC⟩ :=
    bondi_monatomic_classical_global_solution p
  have hReference : IsBondiMonatomicCriticalFlow p ρc vc :=
    ⟨hDensity, hSpeed, hFields, hFlux, hBern⟩
  obtain ⟨hρ, hv⟩ := bondi_monatomic_critical_positive_axis_unique p ρ v ρc vc hFlow hReference
  have hNear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hm : Tendsto m (𝓝[>] (0 : ℝ)) (𝓝 1) := hmC.congr' (hNear.mono fun r hr => by
    dsimp [m, bondiMonatomicFlowMach]
    rw [hρ hr, hv hr])
  have hmLe (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : m r ≤ 1 := by
    dsimp [m, bondiMonatomicFlowMach]
    rw [hρ hr, hv hr]
    have hSound : 0 < bondiSoundSq (5 / 3) p.c p.ρinf (ρc r) :=
      (sq_nonneg (vc r)).trans_lt (hSub r hr)
    rw [div_le_iff₀ (Real.sqrt_pos.2 hSound), one_mul]
    exact (Real.le_sqrt (hFields r hr).2.1.le hSound.le).2 (hSub r hr).le
  have hAtRate : IsBondiMonatomicFlowAtRate p C ρ v := hFlow
  have hC : 0 < C := by
    dsimp [C, bondiMonatomicCriticalFlux]
    positivity [p.hG, p.hM, p.hc, p.hρinf, Real.pi_pos]
  have hRad : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    nhdsWithin_le_nhds
  let D (z : ℝ) := z ^ 2 + 2 * z + 9
  let N (r z : ℝ) := 4 * z * (9 * k ^ 2 * r + 12 * k)
  have hDL : Tendsto (fun r => D (m r)) (𝓝[>] (0 : ℝ)) (𝓝 (D 1)) :=
    ((show Continuous D by dsimp [D]; fun_prop).continuousAt (x := 1)).tendsto.comp hm
  have hNL : Tendsto (fun r => N r (m r)) (𝓝[>] (0 : ℝ)) (𝓝 (N 0 1)) :=
    (hm.const_mul 4).mul ((hRad.const_mul _).add_const _)
  have hDOne : D 1 = 12 := by norm_num [D]
  have hLimit : N 0 1 / D 1 = 4 * k := by rw [hDOne]; dsimp [N]; ring
  have hQuot := ((hNL.div hDL (by rw [hDOne]; norm_num)).sqrt)
  rw [hLimit, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hQuot
  apply hQuot.congr'
  filter_upwards [hNear] with r hr
  have he := monatomic_rate_equation p ρ v C hAtRate r hr
  change C * (m r ^ 2 + 3) ^ 2 = 4 * C * m r * (3 * (k * r) + 2) ^ 2 at he
  have hFactor : (1 - m r) ^ 2 * D (m r) = r * N r (m r) := by
    apply mul_left_cancel₀ hC.ne'
    dsimp only [D, N]
    linear_combination he
  have hDPos : 0 < D (m r) := by
    dsimp [D]
    nlinarith [sq_nonneg (m r + 1)]
  have hSquare : N r (m r) / D (m r) = ((1 - m r) / Real.sqrt r) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (mem_Ioi.mp hr).le]
    apply (div_eq_div_iff hDPos.ne' (mem_Ioi.mp hr).ne').2
    rw [mul_comm (N r (m r)) r, hFactor]
  change Real.sqrt (N r (m r) / D (m r)) = (1 - m r) / Real.sqrt r
  rw [hSquare, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr (hmLe r hr)) (Real.sqrt_nonneg _))]

end Coelestis.Astrophysics
