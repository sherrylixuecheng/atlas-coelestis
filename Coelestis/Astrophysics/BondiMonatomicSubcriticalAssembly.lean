import Coelestis.Astrophysics.BondiMonatomicFluxSelectionAssembly

/-!
# AC-16 · Classical subcritical monatomic Bondi flow

For Newtonian spherical monatomic inflow at `γ = 5/3`, every fixed
fraction `0 < λ < 1` of the critical accretion rate has positive
classical fields on the positive-radius axis, with the prescribed
ambient density and rest limit. The flow is strictly subsonic at
every positive radius and has a strictly subsonic, positive inner
Mach limit. The fields are unique on positive radii in the stated class.

The solution is obtained from the verified critical fields by an
affine change of radius and a corresponding rescaling of density
and speed. These changes preserve the local Mach number and
transform the two steady integrals to the subcritical rate.
The selected inner limit is the critical Mach evaluated at the
positive transformed endpoint. For uniqueness, the local sonic
obstruction and the ambient state force subsonicity, so the
known unique algebraic root at the transformed radius applies.
No solution value or differentiability is assumed at the origin.
Catalogue id: AC-16.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- Classical monatomic physical fields with the stated positive-axis
conservation equations and ambient matching at a fixed inward flux. -/
def IsBondiMonatomicFlowAtRate (p : BondiPhysicalParameters) (Mdot : ℝ)
    (ρ v : ℝ → ℝ) : Prop :=
  Tendsto ρ atTop (𝓝 p.ρinf) ∧ Tendsto v atTop (𝓝 0) ∧
    (∀ r > 0, 0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r) ∧
    (∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot) ∧
    (∀ r > 0, v r ^ 2 / 2 + 3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) / 2 -
      p.G * p.M / r = 3 * p.c ^ 2 / 2)

private lemma monatomic_soundSq_scale (p : BondiPhysicalParameters) {g q : ℝ}
    (hg : 0 < g) (hq : 0 < q) :
    bondiSoundSq (5 / 3) p.c p.ρinf (g ^ 3 * q) =
      g ^ 2 * bondiSoundSq (5 / 3) p.c p.ρinf q := by
  have hγ : (5 / 3 : ℝ) - 1 = 2 / 3 := by norm_num
  have hpow : (g ^ 3) ^ (2 / 3 : ℝ) = g ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
    norm_num
  unfold bondiSoundSq
  rw [hγ, mul_div_assoc, Real.mul_rpow (pow_nonneg hg.le _) (div_nonneg hq.le p.hρinf.le), hpow]
  ring

private lemma monatomic_wind_for_flow (p : BondiPhysicalParameters)
    {ρ v : ℝ → ℝ} {Mdot r : ℝ} (hFlow : IsBondiMonatomicFlowAtRate p Mdot ρ v) (hr : 0 < r) :
    r ^ 2 * (v r ^ 2 - bondiSoundSq (5 / 3) p.c p.ρinf (ρ r)) * deriv v r =
      v r * (2 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) * r - p.G * p.M) := by
  obtain ⟨_, _, hFields, hFlux, hBern⟩ := hFlow
  have hBern' : ∀ y > 0, v y ^ 2 / 2 +
      bondiSoundSq (5 / 3) p.c p.ρinf (ρ y) / (5 / 3 - 1) - p.G * p.M / y =
        p.c ^ 2 / (5 / 3 - 1) := by
    intro y hy
    rw [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]
    linear_combination hBern y hy
  exact bondi_polytropic_wind (show (1 : ℝ) < 5 / 3 by norm_num)
    p.hρinf hFlux hBern' hr (hFields r hr).1
    (hFields r hr).2.2.1.hasDerivAt (hFields r hr).2.2.2.hasDerivAt

private lemma monatomic_soundSq_pos (p : BondiPhysicalParameters) {q : ℝ} (hq : 0 < q) :
    0 < bondiSoundSq (5 / 3) p.c p.ρinf q := by
  unfold bondiSoundSq
  exact mul_pos (pow_pos p.hc _) (Real.rpow_pos_of_pos (div_pos hq p.hρinf) _)

private lemma monatomic_soundSq_continuous (p : BondiPhysicalParameters) :
    Continuous (bondiSoundSq (5 / 3) p.c p.ρinf) := by
  unfold bondiSoundSq
  exact continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp
    (continuous_id.div_const p.ρinf))

/-- Each strictly subcritical fraction of the monatomic Bondi rate
has a classical globally subsonic flow with a strictly subsonic
positive Mach limit at the inner endpoint. -/
theorem bondi_monatomic_subcritical_classical_global_solution (p : BondiPhysicalParameters)
    (fraction : ℝ) (hFraction : 0 < fraction) (hSub : fraction < 1) :
    ∃ ρ v : ℝ → ℝ, ∃ m₀ : ℝ,
      IsBondiMonatomicFlowAtRate p (fraction * bondiMonatomicCriticalFlux p) ρ v ∧
      (∀ r > 0, r ^ 2 * (v r ^ 2 - bondiSoundSq (5 / 3) p.c p.ρinf (ρ r)) * deriv v r =
        v r * (2 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) * r - p.G * p.M)) ∧
      (∀ r > 0, v r ^ 2 < bondiSoundSq (5 / 3) p.c p.ρinf (ρ r)) ∧
      0 < m₀ ∧ m₀ < 1 ∧
      Tendsto (bondiMonatomicFlowMach p ρ v) (𝓝[>] (0 : ℝ)) (𝓝 m₀) := by
  obtain ⟨ρc, vc, hρcInf, hvcInf, hcFields, hcFlux, hcBern, _, hcSub, _⟩ :=
    bondi_monatomic_classical_global_solution p
  let s := Real.sqrt fraction
  let k := 2 * p.G * p.M / (3 * p.c ^ 2)
  let δ := k * (s⁻¹ - 1)
  let R (r : ℝ) := r / s + δ
  let g (r : ℝ) := Real.sqrt (s * R r / r)
  let ρ (r : ℝ) := g r ^ 3 * ρc (R r)
  let v (r : ℝ) := g r * vc (R r)
  have hs : 0 < s := Real.sqrt_pos.2 hFraction
  have hsOne : s < 1 := by simpa [s] using Real.sqrt_lt_sqrt hFraction.le hSub
  have hsSq : s ^ 2 = fraction := Real.sq_sqrt hFraction.le
  have hk : 0 < k := by dsimp [k]; positivity [p.hG, p.hM, p.hc]
  have hδ : 0 < δ := mul_pos hk (sub_pos.mpr ((one_lt_inv₀ hs).2 hsOne))
  have hsδ : s * δ = k * (1 - s) := by
    dsimp only [δ]
    field_simp [hs.ne']
  have hR (r : ℝ) (hr : 0 < r) : 0 < R r := add_pos (div_pos hr hs) hδ
  have hgArg (r : ℝ) (hr : 0 < r) : 0 < s * R r / r :=
    div_pos (mul_pos hs (hR r hr)) hr
  have hg (r : ℝ) (hr : 0 < r) : 0 < g r := Real.sqrt_pos.2 (hgArg r hr)
  have hgSq (r : ℝ) (hr : 0 < r) : g r ^ 2 = s * R r / r :=
    Real.sq_sqrt (hgArg r hr).le
  have hgExpr (r : ℝ) (hr : 0 < r) : s * R r / r = 1 + s * δ / r := by
    dsimp only [R]
    field_simp [hs.ne', hr.ne']
  have hRD (r : ℝ) : DifferentiableAt ℝ R r := (differentiableAt_id.div_const s).add_const δ
  have hgD (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ g r :=
    (((hRD r).const_mul s).div differentiableAt_id hr.ne').sqrt (hgArg r hr).ne'
  have hFields (r : ℝ) (hr : 0 < r) :
      0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r := by
    obtain ⟨hρc, hvc, hρcD, hvcD⟩ := hcFields (R r) (hR r hr)
    exact ⟨mul_pos (pow_pos (hg r hr) _) hρc, mul_pos (hg r hr) hvc,
      ((hgD r hr).pow 3).mul (hρcD.comp r (hRD r)), (hgD r hr).mul (hvcD.comp r (hRD r))⟩
  have hSound (r : ℝ) (hr : 0 < r) :
      bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) =
        g r ^ 2 * bondiSoundSq (5 / 3) p.c p.ρinf (ρc (R r)) :=
    monatomic_soundSq_scale p (hg r hr) (hcFields (R r) (hR r hr)).1
  have hFlux (r : ℝ) (hr : 0 < r) :
      4 * Real.pi * r ^ 2 * ρ r * v r = fraction * bondiMonatomicCriticalFlux p := by
    have hCross : r * g r ^ 2 = s * R r := by
      rw [hgSq r hr, mul_div_cancel₀ _ hr.ne']
    have hRatio : r ^ 2 * g r ^ 4 = fraction * (R r) ^ 2 := by
      calc
        _ = (r * g r ^ 2) ^ 2 := by ring
        _ = _ := by rw [hCross, mul_pow, hsSq]
    calc
      _ = 4 * Real.pi * (r ^ 2 * g r ^ 4) * ρc (R r) * vc (R r) := by dsimp [ρ, v]; ring
      _ = fraction * (4 * Real.pi * (R r) ^ 2 * ρc (R r) * vc (R r)) := by rw [hRatio]; ring
      _ = _ := congrArg (fun rate : ℝ => fraction * rate) (hcFlux (R r) (hR r hr))
  have hBern (r : ℝ) (hr : 0 < r) :
      v r ^ 2 / 2 + 3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) / 2 -
        p.G * p.M / r = 3 * p.c ^ 2 / 2 := by
    have hcEnergy : vc (R r) ^ 2 / 2 +
         3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρc (R r)) / 2 =
         p.G * p.M / R r + 3 * p.c ^ 2 / 2 := by
      linarith [hcBern (R r) (hR r hr)]
    have hPot : g r ^ 2 * (p.G * p.M / R r) = s * p.G * p.M / r := by
      rw [hgSq r hr]
      field_simp [hr.ne', (hR r hr).ne']
    have hCoeff : s * δ * (3 * p.c ^ 2 / 2) = (1 - s) * (p.G * p.M) := by
      rw [hsδ]
      dsimp only [k]
      field_simp [p.hc.ne']
    have hConst : g r ^ 2 * (3 * p.c ^ 2 / 2) = 3 * p.c ^ 2 / 2 + (1 - s) * (p.G * p.M) / r := by
      rw [hgSq r hr, hgExpr r hr, add_mul, one_mul, div_mul_eq_mul_div, hCoeff]
    rw [hSound r hr]
    change (g r * vc (R r)) ^ 2 / 2 +
      3 * (g r ^ 2 * bondiSoundSq (5 / 3) p.c p.ρinf (ρc (R r))) / 2 - p.G * p.M / r = _
    calc
      _ = g r ^ 2 * (vc (R r) ^ 2 / 2 +
          3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρc (R r)) / 2) - p.G * p.M / r := by ring
      _ = _ := by rw [hcEnergy, mul_add, hPot, hConst]; ring
  have hSubsonic (r : ℝ) (hr : 0 < r) :
      v r ^ 2 < bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) := by
    rw [hSound r hr]
    change (g r * vc (R r)) ^ 2 < _
    rw [mul_pow]
    exact mul_lt_mul_of_pos_left (hcSub (R r) (hR r hr)) (pow_pos (hg r hr) 2)
  have hRInf : Tendsto R atTop atTop := by
    refine tendsto_atTop.2 fun b => (eventually_ge_atTop (s * (b - δ))).mono ?_
    intro r hr
    have h : b - δ ≤ r / s := (le_div_iff₀ hs).2
      ((mul_comm (b - δ) s).trans_le hr)
    dsimp only [R]
    linarith
  have hgInf : Tendsto g atTop (𝓝 1) := by
    have hInv : Tendsto (fun r : ℝ => s * δ / r) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (s * δ)
    have hBase : Tendsto (fun r => 1 + s * δ / r) atTop (𝓝 1) := by
      simpa only [add_zero] using hInv.const_add 1
    have hSqrt : Tendsto (fun r => Real.sqrt (1 + s * δ / r)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.sqrt_one] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hBase)
    apply hSqrt.congr'
    exact (eventually_gt_atTop (0 : ℝ)).mono fun r hr => (congrArg Real.sqrt (hgExpr r hr)).symm
  have hρInf : Tendsto ρ atTop (𝓝 p.ρinf) := by
    simpa only [ρ, Function.comp_def, one_pow, one_mul] using (hgInf.pow 3).mul (hρcInf.comp hRInf)
  have hvInf : Tendsto v atTop (𝓝 0) := by
    simpa only [v, Function.comp_def, mul_zero] using hgInf.mul (hvcInf.comp hRInf)
  have hFlow : IsBondiMonatomicFlowAtRate p (fraction * bondiMonatomicCriticalFlux p) ρ v :=
    ⟨hρInf, hvInf, hFields, hFlux, hBern⟩
  have hMachEq (r : ℝ) (hr : 0 < r) :
      bondiMonatomicFlowMach p ρ v r = bondiMonatomicFlowMach p ρc vc (R r) := by
    unfold bondiMonatomicFlowMach
    rw [hSound r hr, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hg r hr).le]
    exact mul_div_mul_left _ _ (hg r hr).ne'
  have hR0 : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 δ) := by
    have hCont : Continuous R := (continuous_id.div_const _).add_const _
    have h := (hCont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    simpa only [R, zero_div, zero_add] using h
  let m₀ := bondiMonatomicFlowMach p ρc vc δ
  have hSoundδ : 0 < bondiSoundSq (5 / 3) p.c p.ρinf (ρc δ) :=
    monatomic_soundSq_pos p (hcFields δ hδ).1
  have hMCont : ContinuousAt (bondiMonatomicFlowMach p ρc vc) δ :=
    (hcFields δ hδ).2.2.2.continuousAt.div
      ((Real.continuous_sqrt.continuousAt.comp
        ((monatomic_soundSq_continuous p).continuousAt.comp
          (hcFields δ hδ).2.2.1.continuousAt))) (Real.sqrt_pos.2 hSoundδ).ne'
  have hMachLimit : Tendsto (bondiMonatomicFlowMach p ρ v) (𝓝[>] (0 : ℝ)) (𝓝 m₀) := by
    have hTrans := hMCont.tendsto.comp hR0
    have hNear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    exact hTrans.congr' (hNear.mono fun r hr => (hMachEq r hr).symm)
  have hm₀ : 0 < m₀ := div_pos (hcFields δ hδ).2.1 (Real.sqrt_pos.2 hSoundδ)
  have hm₀One : m₀ < 1 := by
    apply (div_lt_iff₀ (Real.sqrt_pos.2 hSoundδ)).2
    simpa only [one_mul] using (Real.lt_sqrt (hcFields δ hδ).2.1.le).2 (hcSub δ hδ)
  exact ⟨ρ, v, m₀, hFlow, fun r hr => monatomic_wind_for_flow p hFlow hr, hSubsonic,
    hm₀, hm₀One, hMachLimit⟩

private lemma monatomic_subsonic_of_ambient (p : BondiPhysicalParameters)
    {ρ v : ℝ → ℝ} {Mdot : ℝ} (hFlow : IsBondiMonatomicFlowAtRate p Mdot ρ v)
    (r : ℝ) (hr : 0 < r) : v r ^ 2 < bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) := by
  have hWind (s : ℝ) (hs : 0 < s) := monatomic_wind_for_flow p hFlow hs
  obtain ⟨hDensity, hSpeed, hFields, _, hBern⟩ := hFlow
  let sound (s : ℝ) := bondiSoundSq (5 / 3) p.c p.ρinf (ρ s)
  let speedSq (s : ℝ) := v s ^ 2
  have hNoSonic (s : ℝ) (hs : 0 < s) : speedSq s ≠ sound s :=
    bondi_monatomic_no_positive_sonic_point p.hc hs (hFields s hs).2.1
      (hBern s hs) (hWind s hs)
  have hSoundCont : ContinuousOn sound (Ioi 0) := fun s hs =>
    ((monatomic_soundSq_continuous p).continuousAt.comp
      (hFields s hs).2.2.1.continuousAt).continuousWithinAt
  have hSpeedCont : ContinuousOn speedSq (Ioi 0) := fun s hs =>
    ((hFields s hs).2.2.2.continuousAt.pow 2).continuousWithinAt
  have hSoundFar : Tendsto sound atTop (𝓝 (p.c ^ 2)) := by
    simpa [sound, Function.comp_def, bondiSoundSq, p.hρinf.ne'] using
      ((monatomic_soundSq_continuous p).continuousAt (x := p.ρinf)).tendsto.comp hDensity
  have hSqFar : Tendsto speedSq atTop (𝓝 0) := by simpa [speedSq] using hSpeed.pow 2
  obtain ⟨R, hR, hRSub⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hSqFar.eventually_lt hSoundFar (pow_pos p.hc 2))).exists
  by_contra! hSup
  obtain ⟨s, hs, hEq⟩ := isPreconnected_Ioi.intermediate_value₂
    (mem_Ioi.mpr hR) (mem_Ioi.mpr hr) hSpeedCont hSoundCont hRSub.le hSup
  exact hNoSonic s hs hEq

private lemma recover_subcritical_root
    (p : BondiPhysicalParameters) (fraction : ℝ) (hFraction : 0 < fraction)
    (ρ v : ℝ → ℝ) (hFlow : IsBondiMonatomicFlowAtRate p (fraction * bondiMonatomicCriticalFlux p) ρ v)
    (r : ℝ) (hr : 0 < r) :
    let x := bondiMonatomicRadiusRatio p r
    let x' := ((3 * x + 2) / Real.sqrt fraction - 2) / 3
    ∃ t a : ℝ, IsBondiMonatomicSubsonicRoot x' t ∧ 0 < a ∧
      a ^ 2 = Real.sqrt fraction / (2 * x * t) ∧ ρ r = p.ρinf * a ^ 3 ∧ v r = p.c * a * t ^ 2 := by
  let x := bondiMonatomicRadiusRatio p r
  let s := Real.sqrt fraction
  let x' := ((3 * x + 2) / s - 2) / 3
  let C := bondiMonatomicCriticalFlux p
  have hSubsonic := monatomic_subsonic_of_ambient p hFlow r hr
  obtain ⟨_, _, hFields, hFlux, hBern⟩ := hFlow
  have hx : 0 < x := div_pos (mul_pos hr (pow_pos p.hc 2)) (mul_pos p.hG p.hM)
  have hC : 0 < C := by dsimp [C, bondiMonatomicCriticalFlux]; positivity [p.hG, p.hM, p.hc, p.hρinf]
  have hs : 0 < s := Real.sqrt_pos.2 hFraction
  have hsSq : s ^ 2 = fraction := Real.sq_sqrt hFraction.le
  let q := ρ r / p.ρinf
  let a := q ^ (1 / 3 : ℝ)
  let t := Real.sqrt (v r / (p.c * a))
  have hq : 0 < q := div_pos (hFields r hr).1 p.hρinf
  have ha : 0 < a := Real.rpow_pos_of_pos hq _
  have hca : 0 < p.c * a := mul_pos p.hc ha
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos (hFields r hr).2.1 hca)
  have hRho : ρ r = p.ρinf * a ^ 3 := by
    calc
      ρ r = p.ρinf * q := (mul_div_cancel₀ _ p.hρinf.ne').symm
      _ = _ := by
        congr 1
        dsimp only [a]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
        norm_num
  have hVel : v r = p.c * a * t ^ 2 := by
    dsimp only [t]
    rw [Real.sq_sqrt (div_pos (hFields r hr).2.1 hca).le, mul_div_cancel₀ _ hca.ne']
  have hSound : bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) = p.c ^ 2 * a ^ 2 := by
    have hPow : a ^ 2 = q ^ (2 / 3 : ℝ) := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
      congr 1
      push_cast
      ring
    change p.c ^ 2 * q ^ ((5 / 3 : ℝ) - 1) = _
    rw [hPow, show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]
  have hvSq : v r ^ 2 = (p.c ^ 2 * a ^ 2) * t ^ 4 := by rw [hVel]; ring
  have ht4 : t ^ 4 < 1 := by
    rw [hvSq, hSound] at hSubsonic
    exact (mul_lt_mul_iff_of_pos_left (mul_pos (pow_pos p.hc 2) (pow_pos ha 2))).1
      (by simpa using hSubsonic)
  have htOne : t < 1 := by
    by_contra! h
    exact ht4.not_ge (by simpa using pow_le_pow_left₀ zero_le_one h 4)
  have hRad : r = x * (p.G * p.M) / p.c ^ 2 := by
    dsimp [x, bondiMonatomicRadiusRatio]
    field_simp [p.hG.ne', p.hM.ne', p.hc.ne']
  have hMass : C * (2 * x * t * a ^ 2) ^ 2 = C * s ^ 2 := by
    calc
      _ = 4 * Real.pi * r ^ 2 * ρ r * v r := by
        rw [hRho, hVel, congrArg (fun z : ℝ => z ^ 2) hRad]
        dsimp only [C, bondiMonatomicCriticalFlux]
        field_simp [p.hc.ne']
        ring
      _ = fraction * C := hFlux r hr
      _ = _ := by rw [hsSq, mul_comm]
  have hProd : 2 * x * t * a ^ 2 = s :=
    (sq_eq_sq₀ (by positivity) hs.le).1 (mul_left_cancel₀ hC.ne' hMass)
  have hASq : a ^ 2 = s / (2 * x * t) :=
    (eq_div_iff (mul_pos (mul_pos two_pos hx) ht).ne').2
      (by simpa only [mul_comm (a ^ 2)] using hProd)
  have hGrav : p.G * p.M / r = p.c ^ 2 / x := by
    dsimp [x, bondiMonatomicRadiusRatio]
    field_simp [hr.ne', p.hG.ne', p.hM.ne', p.hc.ne']
  have hEnergy : a ^ 2 * (t ^ 4 + 3) = 2 / x + 3 := by
    have h := hBern r hr
    rw [hvSq, hSound, hGrav] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 p.hc.ne')
    linear_combination 2 * h
  have hScaled : s * (t ^ 4 + 3) = 2 * t * (3 * x + 2) := by
    rw [hASq] at hEnergy
    field_simp [hx.ne', ht.ne'] at hEnergy
    linear_combination hEnergy
  have hShift : s * (1 + 3 * x' / 2) = (3 * x + 2) / 2 := by
    dsimp only [x']
    field_simp [hs.ne']
    ring
  have hRoot : IsBondiMonatomicSubsonicRoot x' t := by
    refine ⟨⟨ht, htOne⟩, ?_⟩
    apply mul_left_cancel₀ hs.ne'
    calc
      _ = 2 * t * (3 * x + 2) := hScaled
      _ = 4 * t * ((3 * x + 2) / 2) := by ring
      _ = 4 * t * (s * (1 + 3 * x' / 2)) := by rw [hShift]
      _ = _ := by ring
  exact ⟨t, a, hRoot, ha, hASq, hRho, hVel⟩

/-- At a given strictly subcritical monatomic accretion rate, classical
flows with the prescribed ambient state agree on positive radii. -/
theorem bondi_monatomic_subcritical_positive_axis_unique (p : BondiPhysicalParameters)
    (fraction : ℝ) (hFraction : 0 < fraction) (hSub : fraction < 1) (ρ₁ v₁ ρ₂ v₂ : ℝ → ℝ)
    (h₁ : IsBondiMonatomicFlowAtRate p (fraction * bondiMonatomicCriticalFlux p) ρ₁ v₁)
    (h₂ : IsBondiMonatomicFlowAtRate p (fraction * bondiMonatomicCriticalFlux p) ρ₂ v₂) :
    EqOn ρ₁ ρ₂ (Ioi 0) ∧ EqOn v₁ v₂ (Ioi 0) := by
  have hs : 0 < Real.sqrt fraction := Real.sqrt_pos.2 hFraction
  have hsOne : Real.sqrt fraction < 1 := by simpa using Real.sqrt_lt_sqrt hFraction.le hSub
  have hEq (r : ℝ) (hr : 0 < r) : ρ₁ r = ρ₂ r ∧ v₁ r = v₂ r := by
    let x := bondiMonatomicRadiusRatio p r
    let x' := ((3 * x + 2) / Real.sqrt fraction - 2) / 3
    have hx : 0 < x := div_pos (mul_pos hr (pow_pos p.hc 2)) (mul_pos p.hG p.hM)
    have hx' : 0 < x' := by
      dsimp only [x']
      apply div_pos _ (by norm_num)
      apply sub_pos.mpr
      exact (lt_div_iff₀ hs).2 (by linarith)
    obtain ⟨t₁, a₁, hRoot₁, ha₁, hSq₁, hρ₁, hv₁⟩ :=
      recover_subcritical_root p fraction hFraction ρ₁ v₁ h₁ r hr
    obtain ⟨t₂, a₂, hRoot₂, ha₂, hSq₂, hρ₂, hv₂⟩ :=
      recover_subcritical_root p fraction hFraction ρ₂ v₂ h₂ r hr
    have ht := (bondi_monatomic_subsonic_root_unique x' hx').unique hRoot₁ hRoot₂
    have ha : a₁ = a₂ := (sq_eq_sq₀ ha₁.le ha₂.le).1 (by rw [hSq₁, hSq₂, ht])
    exact ⟨by rw [hρ₁, hρ₂, ha], by rw [hv₁, hv₂, ha, ht]⟩
  exact ⟨fun r hr => (hEq r hr).1, fun r hr => (hEq r hr).2⟩

end Coelestis.Astrophysics
