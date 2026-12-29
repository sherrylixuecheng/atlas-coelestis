import Coelestis.Astrophysics.BondiMonatomicEndpoint
import Coelestis.Astrophysics.BondiPhysicalFields
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# AC-16 · Classical physical fields for the monatomic Bondi endpoint

The unique normalized subsonic root at γ = 5/3 determines the sound speed,
density and inward speed at every positive radius. Its local inverse is
regular there. The reconstructed fields satisfy critical mass conservation,
the Bernoulli and wind equations, the ambient limits at infinity and the
unit-Mach limit at zero radius approached from above.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

private theorem root_differentiable (t : ℝ → ℝ)
    (hRoot : ∀ x > 0, IsBondiMonatomicSubsonicRoot x (t x)) (x : ℝ) (hx : 0 < x) :
    DifferentiableAt ℝ t x := by
  let F (w : ℝ) := (w ^ 3 + 3 * w⁻¹ - 4) / 6
  have hw := (hRoot x hx).1
  have hEq (y w : ℝ) (h : IsBondiMonatomicSubsonicRoot y w) : F w = y := by
    dsimp [F]
    field_simp [h.1.1.ne']
    linarith only [h.2]
  have hStrict : HasStrictDerivAt F
      ((3 * t x ^ 2 - 3 * ((t x) ^ 2)⁻¹) / 6) (t x) := by
    have hBase : HasStrictDerivAt (fun z : ℝ => z ^ 3 + 3 * z⁻¹)
        (3 * t x ^ 2 - 3 * ((t x) ^ 2)⁻¹) (t x) := by
      apply (((hasStrictDerivAt_id (t x)).pow 3).add
        ((hasStrictDerivAt_inv hw.1.ne').const_mul 3)).congr_deriv
      norm_num
      ring
    simpa only [F, sub_eq_add_neg] using (hBase.add_const (-4)).div_const 6
  have hNonzero : (3 * t x ^ 2 - 3 * ((t x) ^ 2)⁻¹) / 6 ≠ 0 := by
    have hSquare : t x ^ 2 < 1 := by nlinarith [hw.1, hw.2, mul_pos hw.1 (sub_pos.mpr hw.2)]
    have hInv : 1 < ((t x) ^ 2)⁻¹ := (one_lt_inv₀ (sq_pos_of_pos hw.1)).2 hSquare
    linarith
  let inverse := hStrict.localInverse _ _ _ hNonzero
  have hAt : F (t x) = x := hEq x (t x) (hRoot x hx)
  have hInvDiff : DifferentiableAt ℝ inverse x := by
    rw [← hAt]
    exact (hStrict.to_localInverse hNonzero).hasDerivAt.differentiableAt
  have hValue : inverse x = t x := by
    calc
      inverse x = inverse (F (t x)) := congrArg inverse hAt.symm
      _ = t x := (hStrict.eventually_left_inverse hNonzero).self_of_nhds
  have hNear : ∀ᶠ y in 𝓝 x, inverse y ∈ Ioo (0 : ℝ) 1 := by
    apply hInvDiff.continuousAt
    rw [hValue]
    exact Ioo_mem_nhds hw.1 hw.2
  have hRight : ∀ᶠ y in 𝓝 x, F (inverse y) = y := by
    rw [← hAt]
    exact hStrict.eventually_right_inverse hNonzero
  apply hInvDiff.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx, hNear, hRight] with y hy hwy hyEq
  have hCandidate : IsBondiMonatomicSubsonicRoot y (inverse y) := by
    refine ⟨hwy, ?_⟩
    dsimp [F] at hyEq
    field_simp [hwy.1.ne'] at hyEq
    linarith only [hyEq]
  exact (bondi_monatomic_subsonic_root_unique y hy).unique (hRoot y hy) hCandidate

/-- The classical critical monatomic Bondi solution is strictly subsonic at
every positive radius and approaches unit Mach number at zero radius. -/
theorem bondi_monatomic_classical_global_solution (p : BondiPhysicalParameters) :
    ∃ ρ v : ℝ → ℝ,
      Tendsto ρ atTop (𝓝 p.ρinf) ∧ Tendsto v atTop (𝓝 0) ∧
      (∀ r > 0, 0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r) ∧
      (∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r =
        Real.pi * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3) ∧
      (∀ r > 0, v r ^ 2 / 2 + 3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) / 2 -
        p.G * p.M / r = 3 * p.c ^ 2 / 2) ∧
      (∀ r > 0, r ^ 2 * (v r ^ 2 - bondiSoundSq (5 / 3) p.c p.ρinf (ρ r)) * deriv v r =
        v r * (2 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) * r - p.G * p.M)) ∧
      (∀ r > 0, v r ^ 2 < bondiSoundSq (5 / 3) p.c p.ρinf (ρ r)) ∧
      Tendsto (fun r => v r / Real.sqrt (bondiSoundSq (5 / 3) p.c p.ρinf (ρ r)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  obtain ⟨t, hRoot, hZero⟩ := bondi_monatomic_subsonic_mach_at_zero
  let k := p.c ^ 2 / (p.G * p.M)
  let x (r : ℝ) := r * k
  let w (r : ℝ) := t (x r)
  let D (z : ℝ) := z ^ 4 + 3 - 4 * z
  let a (r : ℝ) := Real.sqrt (3 / D (w r))
  let ρ (r : ℝ) := p.ρinf * a r ^ 3
  let v (r : ℝ) := p.c * a r * w r ^ 2
  have hk : 0 < k := div_pos (pow_pos p.hc 2) (mul_pos p.hG p.hM)
  have hX (r : ℝ) (hr : 0 < r) : 0 < x r := mul_pos hr hk
  have hDiffX (r : ℝ) : DifferentiableAt ℝ x r := differentiableAt_id.mul_const _
  have hW (r : ℝ) (hr : 0 < r) : IsBondiMonatomicSubsonicRoot (x r) (w r) :=
    hRoot _ (hX r hr)
  have hDEq (r : ℝ) (hr : 0 < r) : D (w r) = 6 * x r * w r := by
    dsimp only [D]
    linear_combination (hW r hr).2
  have hDPos (r : ℝ) (hr : 0 < r) : 0 < D (w r) := by
    rw [hDEq r hr]
    exact mul_pos (mul_pos (by norm_num) (hX r hr)) (hW r hr).1.1
  have ha (r : ℝ) (hr : 0 < r) : 0 < a r :=
    Real.sqrt_pos.2 (div_pos (by norm_num) (hDPos r hr))
  have hASq (r : ℝ) (hr : 0 < r) : a r ^ 2 = 1 / (2 * x r * w r) := by
    dsimp only [a]
    rw [Real.sq_sqrt (div_pos (by norm_num) (hDPos r hr)).le, hDEq r hr]
    field_simp [(hX r hr).ne', (hW r hr).1.1.ne']
    ring
  have hFields (r : ℝ) (hr : 0 < r) :
      0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r := by
    have hwDiff : DifferentiableAt ℝ w r :=
      (root_differentiable t hRoot _ (hX r hr)).comp r (hDiffX r)
    have hDDiff : DifferentiableAt ℝ (fun r => D (w r)) r := by
      dsimp only [D]
      exact ((hwDiff.pow 4).add_const 3).sub (hwDiff.const_mul 4)
    have haDiff : DifferentiableAt ℝ a r :=
      ((differentiableAt_const (c := (3 : ℝ))).div hDDiff (hDPos r hr).ne').sqrt
        (div_pos (by norm_num) (hDPos r hr)).ne'
    exact ⟨mul_pos p.hρinf (pow_pos (ha r hr) _),
      mul_pos (mul_pos p.hc (ha r hr)) (pow_pos (hW r hr).1.1 _),
      (haDiff.pow 3).const_mul _, (haDiff.const_mul _).mul (hwDiff.pow 2)⟩
  have hSound (r : ℝ) (hr : 0 < r) :
      bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) = p.c ^ 2 * a r ^ 2 := by
    rw [bondiSoundSq, show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]
    have hRho : ρ r / p.ρinf = a r ^ 3 := by
      dsimp only [ρ]
      rw [mul_comm, mul_div_cancel_right₀ _ p.hρinf.ne']
    have hPow : (a r ^ (3 : ℕ)) ^ (2 / 3 : ℝ) = a r ^ (2 : ℕ) := by
      calc
        _ = (a r ^ (3 : ℝ)) ^ (2 / 3 : ℝ) := by norm_num [Real.rpow_natCast]
        _ = a r ^ (3 * (2 / 3) : ℝ) := (Real.rpow_mul (ha r hr).le _ _).symm
        _ = _ := by norm_num [Real.rpow_natCast]
    rw [hRho, hPow]
  have hFlux (r : ℝ) (hr : 0 < r) :
      4 * Real.pi * r ^ 2 * ρ r * v r = Real.pi * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3 := by
    have hRad : r = x r * (p.G * p.M) / p.c ^ 2 := by
      dsimp only [x, k]
      field_simp [p.hG.ne', p.hM.ne', p.hc.ne']
    have hNorm : x r ^ 2 * a r ^ 4 * w r ^ 2 = 1 / 4 := by
      rw [show a r ^ 4 = (a r ^ 2) ^ 2 by ring, hASq r hr]
      field_simp [(hX r hr).ne', (hW r hr).1.1.ne']
      norm_num
    calc
      _ = (4 * Real.pi * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3) *
          (x r ^ 2 * a r ^ 4 * w r ^ 2) := by
        dsimp only [ρ, v]
        rw [congrArg (fun z : ℝ => z ^ 2) hRad]
        field_simp [p.hc.ne']
      _ = _ := by rw [hNorm]; ring
  have hBern (r : ℝ) (hr : 0 < r) :
      v r ^ 2 / 2 + 3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) / 2 -
        p.G * p.M / r = 3 * p.c ^ 2 / 2 := by
    have hGrav : p.G * p.M / r = p.c ^ 2 / x r := by
      dsimp only [x, k]
      field_simp [hr.ne', p.hG.ne', p.hM.ne', p.hc.ne']
    have hNorm : a r ^ 2 * (w r ^ 4 + 3) = 2 / x r + 3 := by
      rw [hASq r hr, (hW r hr).2]
      field_simp [(hX r hr).ne', (hW r hr).1.1.ne']
      ring
    rw [hSound r hr, hGrav]
    dsimp only [v]
    linear_combination (p.c ^ 2 / 2) * hNorm
  have hWind (r : ℝ) (hr : 0 < r) := bondi_polytropic_wind
    (show (1 : ℝ) < 5 / 3 by norm_num) p.hρinf hFlux
    (show ∀ y > 0, v y ^ 2 / 2 + bondiSoundSq (5 / 3) p.c p.ρinf (ρ y) / (5 / 3 - 1) -
        p.G * p.M / y = p.c ^ 2 / (5 / 3 - 1) by
      intro y hy
      rw [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]
      linear_combination hBern y hy)
    hr (hFields r hr).1 (hFields r hr).2.2.1.hasDerivAt (hFields r hr).2.2.2.hasDerivAt
  have hSubsonic (r : ℝ) (hr : 0 < r) :
      v r ^ 2 < bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) := by
    have hw4 : w r ^ 4 < 1 := by
      simpa using pow_lt_pow_left₀ (hW r hr).1.2 (hW r hr).1.1.le (by decide : 4 ≠ 0)
    rw [hSound r hr, show v r ^ 2 = (p.c ^ 2 * a r ^ 2) * w r ^ 4 by dsimp only [v]; ring]
    simpa using mul_lt_mul_of_pos_left hw4 (mul_pos (pow_pos p.hc 2) (pow_pos (ha r hr) 2))
  have htFar : Tendsto t atTop (𝓝 0) := by
    have hBound : ∀ᶠ z in atTop, 0 ≤ t z ∧ t z ≤ 2 / (3 * z) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      have h := hRoot z hz
      have hw4 : t z ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ h.1.1.le h.1.2.le 4
      refine ⟨h.1.1.le, (le_div_iff₀ (mul_pos (by norm_num) hz)).2 ?_⟩
      nlinarith only [h.2, h.1.1, hw4]
    exact squeeze_zero' (hBound.mono fun _ h => h.1) (hBound.mono fun _ h => h.2)
      (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3)))
  have hwFar : Tendsto w atTop (𝓝 0) :=
    htFar.comp (tendsto_id.atTop_mul_const hk)
  have haFar : Tendsto a atTop (𝓝 1) := by
    have hA : ContinuousAt (fun z : ℝ => Real.sqrt (3 / D z)) 0 := by
      have hD : Continuous D := by dsimp only [D]; fun_prop
      exact (continuousAt_const.div hD.continuousAt (by norm_num [D])).sqrt
    simpa [a, Function.comp_def, D] using hA.tendsto.comp hwFar
  have hMachZero :
      Tendsto (fun r => v r / Real.sqrt (bondiSoundSq (5 / 3) p.c p.ρinf (ρ r)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hxZero : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.2
      have hId : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        continuousAt_id.continuousWithinAt
      exact ⟨by simpa [x] using hId.mul_const k,
        eventually_mem_nhdsWithin.mono fun r hr => hX r hr⟩
    apply (hZero.comp hxZero).congr'
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    change w r ^ 2 = v r / Real.sqrt (bondiSoundSq (5 / 3) p.c p.ρinf (ρ r))
    rw [hSound r hr, ← mul_pow, Real.sqrt_sq (mul_pos p.hc (ha r hr)).le]
    exact (mul_div_cancel_left₀ _ (mul_pos p.hc (ha r hr)).ne').symm
  refine ⟨ρ, v, ?_, ?_, hFields, hFlux, hBern, hWind, hSubsonic, hMachZero⟩
  · simpa [ρ] using (haFar.pow 3).const_mul p.ρinf
  · simpa [v] using (haFar.const_mul p.c).mul (hwFar.pow 2)

end Coelestis.Astrophysics
