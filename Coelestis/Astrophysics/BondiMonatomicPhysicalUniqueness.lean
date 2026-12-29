import Coelestis.Astrophysics.BondiMonatomicEndpoint
import Coelestis.Astrophysics.BondiPhysicalFields

/-!
# AC-16 · Physical uniqueness of the monatomic critical Bondi flow

Positive differentiable fields at γ = 5/3 with the critical flux and the
specified ambient state must be strictly subsonic at every positive radius.
The steady integrals recover the unique normalized subsonic root, which
determines density and inward speed. The comparison is on positive radii.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- Positive classical monatomic fields with the critical flux and the
prescribed density and rest state at infinity. -/
def IsBondiMonatomicCriticalFlow (p : BondiPhysicalParameters) (ρ v : ℝ → ℝ) : Prop :=
  Tendsto ρ atTop (𝓝 p.ρinf) ∧ Tendsto v atTop (𝓝 0) ∧
    (∀ r > 0, 0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r) ∧
    (∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r =
      Real.pi * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3) ∧
    (∀ r > 0, v r ^ 2 / 2 + 3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) / 2 -
      p.G * p.M / r = 3 * p.c ^ 2 / 2)

/-- Any two positive classical monatomic flows with the critical flux and
the same ambient parameters have the same fields at every positive radius. -/
theorem bondi_monatomic_critical_positive_axis_unique (p : BondiPhysicalParameters)
    (ρ₁ v₁ ρ₂ v₂ : ℝ → ℝ)
    (h₁ : IsBondiMonatomicCriticalFlow p ρ₁ v₁)
    (h₂ : IsBondiMonatomicCriticalFlow p ρ₂ v₂) :
    EqOn ρ₁ ρ₂ (Ioi 0) ∧ EqOn v₁ v₂ (Ioi 0) := by
  let x (r : ℝ) := r * p.c ^ 2 / (p.G * p.M)
  let C := Real.pi * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3
  have hC : 0 < C := by dsimp [C]; positivity [p.hG, p.hM, p.hc, p.hρinf]
  have hx (r : ℝ) (hr : 0 < r) : 0 < x r :=
    div_pos (mul_pos hr (pow_pos p.hc 2)) (mul_pos p.hG p.hM)
  have recover (ρ v : ℝ → ℝ) (hFlow : IsBondiMonatomicCriticalFlow p ρ v)
      (r : ℝ) (hr : 0 < r) :
      ∃ t A : ℝ, IsBondiMonatomicSubsonicRoot (x r) t ∧ 0 < A ∧
        A ^ 2 = 1 / (2 * x r * t) ∧ ρ r = p.ρinf * A ^ 3 ∧ v r = p.c * A * t ^ 2 := by
    obtain ⟨hDensityFar, hSpeedFar, hFields, hFlux, hBern⟩ := hFlow
    let sound (s : ℝ) := bondiSoundSq (5 / 3) p.c p.ρinf (ρ s)
    let speedSq (s : ℝ) := v s ^ 2
    have hNoSonic (s : ℝ) (hs : 0 < s) : speedSq s ≠ sound s := by
      have hBern' : ∀ y > 0, v y ^ 2 / 2 +
          bondiSoundSq (5 / 3) p.c p.ρinf (ρ y) / (5 / 3 - 1) -
          p.G * p.M / y = p.c ^ 2 / (5 / 3 - 1) := by
        intro y hy
        rw [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]
        linear_combination hBern y hy
      have hWind := bondi_polytropic_wind (show (1 : ℝ) < 5 / 3 by norm_num)
        p.hρinf hFlux hBern' hs (hFields s hs).1
        (hFields s hs).2.2.1.hasDerivAt (hFields s hs).2.2.2.hasDerivAt
      exact bondi_monatomic_no_positive_sonic_point p.hc hs (hFields s hs).2.1 (hBern s hs) hWind
    have hSoundLaw : Continuous (bondiSoundSq (5 / 3) p.c p.ρinf) := by
      unfold bondiSoundSq
      exact continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp
        (continuous_id.div_const p.ρinf))
    have hSoundCont : ContinuousOn sound (Ioi 0) := fun s hs =>
      (hSoundLaw.continuousAt.comp (hFields s hs).2.2.1.continuousAt).continuousWithinAt
    have hSpeedCont : ContinuousOn speedSq (Ioi 0) := fun s hs =>
      ((hFields s hs).2.2.2.continuousAt.pow 2).continuousWithinAt
    have hSoundFar : Tendsto sound atTop (𝓝 (p.c ^ 2)) := by
      simpa [sound, Function.comp_def, bondiSoundSq, p.hρinf.ne'] using
        (hSoundLaw.continuousAt (x := p.ρinf)).tendsto.comp hDensityFar
    have hSqFar : Tendsto speedSq atTop (𝓝 0) := by simpa [speedSq] using hSpeedFar.pow 2
    obtain ⟨R, hR, hRSub⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (hSqFar.eventually_lt hSoundFar (pow_pos p.hc 2))).exists
    have hSub : speedSq r < sound r := by
      by_contra! hSup
      obtain ⟨s, hs, hEq⟩ := isPreconnected_Ioi.intermediate_value₂
        (mem_Ioi.mpr hR) (mem_Ioi.mpr hr) hSpeedCont hSoundCont hRSub.le hSup
      exact hNoSonic s hs hEq
    let q := ρ r / p.ρinf
    let A := q ^ (1 / 3 : ℝ)
    let t := Real.sqrt (v r / (p.c * A))
    have hq : 0 < q := div_pos (hFields r hr).1 p.hρinf
    have hA : 0 < A := Real.rpow_pos_of_pos hq _
    have ht : 0 < t := Real.sqrt_pos.2 (div_pos (hFields r hr).2.1 (mul_pos p.hc hA))
    have hRho : ρ r = p.ρinf * A ^ 3 := by
      calc
        ρ r = p.ρinf * q := (mul_div_cancel₀ _ p.hρinf.ne').symm
        _ = _ := by
          congr 1
          dsimp only [A]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
          norm_num
    have hVel : v r = p.c * A * t ^ 2 := by
      dsimp only [t]
      rw [Real.sq_sqrt (div_pos (hFields r hr).2.1 (mul_pos p.hc hA)).le, mul_div_cancel₀
        _ (mul_pos p.hc hA).ne']
    have hSound : sound r = p.c ^ 2 * A ^ 2 := by
      dsimp only [sound, bondiSoundSq, A]
      have hPow : (q ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = q ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
        congr 1
        push_cast
        ring
      rw [hPow, show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]
    have hvSq : speedSq r = (p.c ^ 2 * A ^ 2) * t ^ 4 := by
      change v r ^ 2 = _
      rw [hVel]
      ring
    have ht4 : t ^ 4 < 1 := by
      rw [hvSq, hSound] at hSub
      exact (mul_lt_mul_iff_of_pos_left (mul_pos (pow_pos p.hc 2) (pow_pos hA 2))).1
        (by simpa using hSub)
    have htOne : t < 1 := by
      by_contra! h
      exact ht4.not_ge (by simpa using pow_le_pow_left₀ zero_le_one h 4)
    have hRad : r = x r * (p.G * p.M) / p.c ^ 2 := by
      dsimp only [x]
      field_simp [p.hG.ne', p.hM.ne', p.hc.ne']
    have hMass : C * (2 * x r * t * A ^ 2) ^ 2 = C * 1 := by
      calc
        _ = 4 * Real.pi * r ^ 2 * ρ r * v r := by
          rw [hRho, hVel, congrArg (fun z : ℝ => z ^ 2) hRad]
          dsimp only [C]
          field_simp [p.hc.ne']
          norm_num
          ring
        _ = C := hFlux r hr
        _ = _ := (mul_one C).symm
    have hProduct : 2 * x r * t * A ^ 2 = 1 :=
      (sq_eq_sq₀ (by positivity [hx r hr]) zero_le_one).1
        (by simpa using mul_left_cancel₀ hC.ne' hMass)
    have hASq : A ^ 2 = 1 / (2 * x r * t) :=
      (eq_div_iff (mul_ne_zero (mul_pos two_pos (hx r hr)).ne' ht.ne')).2
        (by simpa only [mul_comm (A ^ 2)] using hProduct)
    have hGrav : p.G * p.M / r = p.c ^ 2 / x r := by
      dsimp only [x]
      field_simp [hr.ne', p.hG.ne', p.hM.ne', p.hc.ne']
    have hEnergy : A ^ 2 * (t ^ 4 + 3) = 2 / x r + 3 := by
      have hEnergy := hBern r hr
      change speedSq r / 2 + 3 * sound r / 2 - p.G * p.M / r = 3 * p.c ^ 2 / 2 at hEnergy
      rw [hvSq, hSound, hGrav] at hEnergy
      apply mul_left_cancel₀ (pow_ne_zero 2 p.hc.ne')
      linear_combination 2 * hEnergy
    have hRoot : IsBondiMonatomicSubsonicRoot (x r) t := by
      refine ⟨⟨ht, htOne⟩, ?_⟩
      rw [hASq] at hEnergy
      field_simp [(hx r hr).ne', ht.ne'] at hEnergy
      linear_combination hEnergy
    exact ⟨t, A, hRoot, hA, hASq, hRho, hVel⟩
  have hPointwise (r : ℝ) (hr : 0 < r) : ρ₁ r = ρ₂ r ∧ v₁ r = v₂ r := by
    obtain ⟨t₁, A₁, hRoot₁, hPos₁, hSq₁, hRho₁, hVel₁⟩ := recover ρ₁ v₁ h₁ r hr
    obtain ⟨t₂, A₂, hRoot₂, hPos₂, hSq₂, hRho₂, hVel₂⟩ := recover ρ₂ v₂ h₂ r hr
    have ht := (bondi_monatomic_subsonic_root_unique (x r) (hx r hr)).unique hRoot₁ hRoot₂
    have hA : A₁ = A₂ := (sq_eq_sq₀ hPos₁.le hPos₂.le).1 (by rw [hSq₁, hSq₂, ht])
    exact ⟨by rw [hRho₁, hRho₂, hA], by rw [hVel₁, hVel₂, hA, ht]⟩
  exact ⟨fun _ hr => (hPointwise _ hr).1, fun _ hr => (hPointwise _ hr).2⟩

end Coelestis.Astrophysics
