import Coelestis.Astrophysics.BondiMonatomicPhysicalUniqueness
import Coelestis.Astrophysics.BondiMonatomicClassicalGlobal

/-!
# AC-16 · Maximum flux and selection of the monatomic Bondi branch

In steady spherical Newtonian inflow onto a positive point mass with
polytropic index `γ = 5/3`, impose the mass and Bernoulli equations at
every positive radius and positive density and inward speed. The
accretion rate is bounded above by the critical value
`π G² M² ρ∞ / c∞³`. The verified classical monatomic Bondi solution
attains the bound. Among classical positive-axis flows with the ambient
matching, a Mach-one limit at zero radius selects that critical rate
and the existing unique critical fields on the positive axis.

The proof eliminates density using the dimensionless Bernoulli and
flux equations. A nonnegative polynomial gives the finite-radius
envelope and its zero-radius limit. The Mach-one limit then makes the
normalized flux equality sharp. No smooth extension to the singular
origin or time-dependent stability is assumed.
Catalogue id: AC-16.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- Critical mass-flux scale for spherical monatomic Bondi inflow. -/
noncomputable def bondiMonatomicCriticalFlux (p : BondiPhysicalParameters) : ℝ :=
  Real.pi * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3

/-- Radius in units of the Bondi radius `GM/c∞²`. -/
noncomputable def bondiMonatomicRadiusRatio (p : BondiPhysicalParameters) (r : ℝ) : ℝ :=
  r * p.c ^ 2 / (p.G * p.M)

/-- The physical Mach number of the monatomic inward flow. -/
noncomputable def bondiMonatomicFlowMach (p : BondiPhysicalParameters) (ρ v : ℝ → ℝ) (r : ℝ) : ℝ :=
  v r / Real.sqrt (bondiSoundSq (5 / 3) p.c p.ρinf (ρ r))

private lemma critical_flux_pos (p : BondiPhysicalParameters) : 0 < bondiMonatomicCriticalFlux p := by
  unfold bondiMonatomicCriticalFlux
  positivity [p.hG, p.hM, p.hc, p.hρinf, Real.pi_pos]

private lemma radius_ratio_at_zero (p : BondiPhysicalParameters) :
    Tendsto (bondiMonatomicRadiusRatio p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (bondiMonatomicRadiusRatio p) :=
    (continuous_id.mul_const _).div_const _
  have hZero : bondiMonatomicRadiusRatio p 0 = 0 := by simp [bondiMonatomicRadiusRatio]
  have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  simpa only [hZero] using h

private lemma normalized_monatomic_flux (p : BondiPhysicalParameters) (ρ v : ℝ → ℝ)
    (Mdot : ℝ) {r : ℝ} (hr : 0 < r) (hρ : 0 < ρ r)
    (hFlux : 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot)
    (hBern : v r ^ 2 / 2 + 3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) / 2 -
      p.G * p.M / r = 3 * p.c ^ 2 / 2) :
    Mdot * ((bondiMonatomicFlowMach p ρ v r) ^ 2 + 3) ^ 2 =
      4 * bondiMonatomicCriticalFlux p * bondiMonatomicFlowMach p ρ v r *
        (3 * bondiMonatomicRadiusRatio p r + 2) ^ 2 := by
  let x := bondiMonatomicRadiusRatio p r
  let C := bondiMonatomicCriticalFlux p
  let q := ρ r / p.ρinf
  let a := q ^ (1 / 3 : ℝ)
  let m := v r / (p.c * a)
  have hx : 0 < x := div_pos (mul_pos hr (pow_pos p.hc 2)) (mul_pos p.hG p.hM)
  have hq : 0 < q := div_pos hρ p.hρinf
  have ha : 0 < a := Real.rpow_pos_of_pos hq _
  have hca : 0 < p.c * a := mul_pos p.hc ha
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
    change p.c ^ 2 * q ^ ((5 / 3 : ℝ) - 1) = p.c ^ 2 * a ^ 2
    rw [hPow, show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]
  have hMach : bondiMonatomicFlowMach p ρ v r = m := by
    dsimp only [bondiMonatomicFlowMach, m]
    rw [hSound, ← mul_pow, Real.sqrt_sq_eq_abs, abs_of_pos hca]
  have hVel : v r = p.c * a * m := (mul_div_cancel₀ _ hca.ne').symm
  have hRad : r = x * (p.G * p.M) / p.c ^ 2 := by
    dsimp [x, bondiMonatomicRadiusRatio]
    field_simp [p.hG.ne', p.hM.ne', p.hc.ne']
  have hGrav : p.G * p.M / r = p.c ^ 2 / x := by
    dsimp [x, bondiMonatomicRadiusRatio]
    field_simp [hr.ne', p.hG.ne', p.hM.ne', p.hc.ne']
  have hEnergy : a ^ 2 * (m ^ 2 + 3) = 2 / x + 3 := by
    rw [hVel, hSound, hGrav] at hBern
    apply mul_left_cancel₀ (pow_ne_zero 2 p.hc.ne')
    linear_combination 2 * hBern
  have hScaledEnergy : (x * a ^ 2) * (m ^ 2 + 3) = 3 * x + 2 := by
    rw [mul_assoc, hEnergy]
    field_simp [hx.ne']
    <;> ring
  have hMass : Mdot = 4 * C * m * (x * a ^ 2) ^ 2 := by
    calc
      Mdot = 4 * Real.pi * r ^ 2 * ρ r * v r := hFlux.symm
      _ = _ := by
        rw [hRho, hVel, congrArg (fun z : ℝ => z ^ 2) hRad]
        dsimp only [C, bondiMonatomicCriticalFlux]
        field_simp [p.hc.ne']
  rw [hMach, hMass]
  change (4 * C * m * (x * a ^ 2) ^ 2) * (m ^ 2 + 3) ^ 2 = 4 * C * m * (3 * x + 2) ^ 2
  calc
    _ = 4 * C * m * ((x * a ^ 2) * (m ^ 2 + 3)) ^ 2 := by ring
    _ = _ := by rw [hScaledEnergy]

/-- A radial compression envelope for the flux at every positive radius,
with the sharp critical upper bound for a flow on the whole positive axis. -/
theorem bondi_monatomic_global_flux_bound (p : BondiPhysicalParameters) (ρ v : ℝ → ℝ)
    (Mdot : ℝ)
    (hPositive : ∀ r > 0, 0 < ρ r ∧ 0 < v r)
    (hFlux : ∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot)
    (hBern : ∀ r > 0, v r ^ 2 / 2 + 3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) / 2 -
      p.G * p.M / r = 3 * p.c ^ 2 / 2) :
    (∀ r > 0, Mdot ≤ bondiMonatomicCriticalFlux p * (3 * bondiMonatomicRadiusRatio p r + 2) ^ 2 / 4) ∧
      Mdot ≤ bondiMonatomicCriticalFlux p := by
  let C := bondiMonatomicCriticalFlux p
  let envelope (x : ℝ) := C * (3 * x + 2) ^ 2 / 4
  have hC := critical_flux_pos p
  have hEnvelope (r : ℝ) (hr : 0 < r) :
      Mdot ≤ envelope (bondiMonatomicRadiusRatio p r) := by
    let x := bondiMonatomicRadiusRatio p r
    let m := bondiMonatomicFlowMach p ρ v r
    have hPosM : 0 ≤ m := by
      dsimp [m, bondiMonatomicFlowMach]
      exact div_nonneg (hPositive r hr).2.le (Real.sqrt_nonneg _)
    have hNormalized : Mdot * (m ^ 2 + 3) ^ 2 = 4 * C * m * (3 * x + 2) ^ 2 :=
      normalized_monatomic_flux p ρ v Mdot hr (hPositive r hr).1
        (hFlux r hr) (hBern r hr)
    have hPoly : (m ^ 2 + 3) ^ 2 - 16 * m = (m - 1) ^ 2 * (m ^ 2 + 2 * m + 9) := by ring
    have hMax : 16 * m ≤ (m ^ 2 + 3) ^ 2 := by
      have hn : 0 ≤ (m - 1) ^ 2 * (m ^ 2 + 2 * m + 9) := by positivity
      linarith
    have hE : 0 ≤ envelope x := by dsimp [envelope]; positivity
    change Mdot ≤ envelope x
    apply (mul_le_mul_iff_of_pos_right (show 0 < (m ^ 2 + 3) ^ 2 by positivity)).mp
    calc
      _ = 4 * C * m * (3 * x + 2) ^ 2 := hNormalized
      _ = envelope x * (16 * m) := by dsimp [envelope]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMax hE
  refine ⟨hEnvelope, ?_⟩
  have hCont : Continuous envelope := by fun_prop
  have hAt : envelope 0 = C := by dsimp [envelope]; ring
  have hLimit : Tendsto (fun r => envelope (bondiMonatomicRadiusRatio p r)) (𝓝[>] (0 : ℝ)) (𝓝 C) := by
    rw [← hAt]
    exact (hCont.continuousAt (x := 0)).tendsto.comp (radius_ratio_at_zero p)
  have hNear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hEventually : ∀ᶠ r in 𝓝[>] (0 : ℝ), Mdot ≤ envelope (bondiMonatomicRadiusRatio p r) :=
    hNear.mono fun r hr => hEnvelope r hr
  exact ge_of_tendsto hLimit hEventually

/-- Ambient matching and a Mach-one inner limit select the existing unique
classical monatomic critical flow without prescribing its rate. -/
theorem bondi_monatomic_critical_of_mach_one_at_origin
    (p : BondiPhysicalParameters) (ρ v : ℝ → ℝ) (Mdot : ℝ)
    (hDensityFar : Tendsto ρ atTop (𝓝 p.ρinf))
    (hSpeedFar : Tendsto v atTop (𝓝 0))
    (hFields : ∀ r > 0, 0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r)
    (hFlux : ∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot)
    (hBern : ∀ r > 0, v r ^ 2 / 2 + 3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) / 2 -
      p.G * p.M / r = 3 * p.c ^ 2 / 2)
    (hMach : Tendsto (bondiMonatomicFlowMach p ρ v) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Mdot = bondiMonatomicCriticalFlux p ∧ IsBondiMonatomicCriticalFlow p ρ v ∧
      ∀ ρ' v' : ℝ → ℝ, IsBondiMonatomicCriticalFlow p ρ' v' →
        EqOn ρ ρ' (Ioi 0) ∧ EqOn v v' (Ioi 0) := by
  let C := bondiMonatomicCriticalFlux p
  let m := bondiMonatomicFlowMach p ρ v
  let x := bondiMonatomicRadiusRatio p
  have hx : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 0) := radius_ratio_at_zero p
  have hNear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hEq : (fun r => Mdot * (m r ^ 2 + 3) ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun r => 4 * C * m r * (3 * x r + 2) ^ 2) :=
    hNear.mono fun r hr =>
      normalized_monatomic_flux p ρ v Mdot hr (hFields r hr).1
        (hFlux r hr) (hBern r hr)
  have hLeft : Tendsto (fun r => Mdot * (m r ^ 2 + 3) ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (Mdot * ((1 : ℝ) ^ 2 + 3) ^ 2)) :=
    tendsto_const_nhds.mul (((hMach.pow 2).add_const 3).pow 2)
  have hRight : Tendsto (fun r => 4 * C * m r * (3 * x r + 2) ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (4 * C * 1 * (3 * (0 : ℝ) + 2) ^ 2)) :=
    (tendsto_const_nhds.mul hMach).mul (((tendsto_const_nhds.mul hx).add_const 2).pow 2)
  have hRate : Mdot = C := by
    have h := tendsto_nhds_unique (hLeft.congr' hEq) hRight
    norm_num at h
    linarith
  have hCritical : IsBondiMonatomicCriticalFlow p ρ v :=
    ⟨hDensityFar, hSpeedFar, hFields, fun r hr => (hFlux r hr).trans hRate, hBern⟩
  exact ⟨hRate, hCritical, fun ρ' v' h' =>
    bondi_monatomic_critical_positive_axis_unique p ρ v ρ' v' hCritical h'⟩

/-- The critical rate is the maximum among rates of positive flows
satisfying the exact mass and Bernoulli equations on the positive axis. -/
theorem bondi_monatomic_critical_flux_isGreatest (p : BondiPhysicalParameters) :
    IsGreatest {Mdot : ℝ | ∃ ρ v : ℝ → ℝ,
      (∀ r > 0, 0 < ρ r ∧ 0 < v r) ∧
      (∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot) ∧
      (∀ r > 0, v r ^ 2 / 2 + 3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) / 2 -
        p.G * p.M / r = 3 * p.c ^ 2 / 2)} (bondiMonatomicCriticalFlux p) := by
  obtain ⟨ρ, v, _, _, hFields, hFlux, hBern, _, _, _⟩ := bondi_monatomic_classical_global_solution p
  refine ⟨⟨ρ, v, fun r hr => ⟨(hFields r hr).1, (hFields r hr).2.1⟩, hFlux, hBern⟩, ?_⟩
  rintro Mdot ⟨ρ', v', hPositive, hFlux', hBern'⟩
  exact (bondi_monatomic_global_flux_bound p ρ' v' Mdot hPositive hFlux' hBern').2

end Coelestis.Astrophysics
