import Coelestis.Astrophysics.BondiMonatomicNormalizedLimit
import Coelestis.Astrophysics.BondiMonatomicClassicalGlobal
import Coelestis.Astrophysics.BondiMonatomicPhysicalUniqueness
import Coelestis.Astrophysics.BondiPolytropicPositiveAxisUniqueness

/-!
# AC-16 · Physical convergence at the monatomic endpoint

At each fixed positive radius, a family of selected critical polytropic
flows converges in density and inward speed to a critical monatomic
flow with the same ambient parameters. The sonic radius tends to zero,
so the fixed radius eventually belongs to the exterior branch.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- At every fixed positive physical radius the selected critical flows
converge in density and inward speed as γ tends to 5/3 from below. -/
theorem bondi_physical_fields_tendsto_monatomic (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun γ => ρ γ r) (𝓝[<] (5 / 3 : ℝ)) (𝓝 (ρ₀ r)) ∧
      Tendsto (fun γ => v γ r) (𝓝[<] (5 / 3 : ℝ)) (𝓝 (v₀ r)) := by
  let l := 𝓝[<] (5 / 3 : ℝ)
  let x := r * p.c ^ 2 / (p.G * p.M)
  let y (γ : ℝ) := ρ γ r / p.ρinf
  let y₀ := ρ₀ r / p.ρinf
  let k (γ : ℝ) := bondiPolytropicLambda γ / x ^ 2
  let k₀ : ℝ := (1 / 4) / x ^ 2
  let scale := 4 * Real.pi * r ^ 2 * p.ρinf * p.c
  have hx : 0 < x := div_pos (mul_pos hr (pow_pos p.hc 2)) (mul_pos p.hG p.hM)
  have hScale : 0 < scale := by dsimp [scale]; positivity [hr, p.hρinf, p.hc]
  have hRelation (γ lam d u : ℝ) (hγ : 1 < γ) (hd : 0 < d)
      (hFlux : 4 * Real.pi * r ^ 2 * d * u =
        4 * Real.pi * lam * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3)
      (hBern : u ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf d / (γ - 1) - p.G * p.M / r =
        p.c ^ 2 / (γ - 1)) :
      let Y := d / p.ρinf
      let U := u / p.c
      let K := lam / x ^ 2
      U * Y = K ∧
        K ^ 2 / 2 + Y ^ (γ + 1) / (γ - 1) = (1 / (γ - 1) + 1 / x) * Y ^ 2 ∧
        (u ^ 2 ≤ bondiSoundSq γ p.c p.ρinf d → K ^ 2 ≤ Y ^ (γ + 1)) := by
    let Y := d / p.ρinf
    let U := u / p.c
    let K := lam / x ^ 2
    have hY : 0 < Y := div_pos hd p.hρinf
    have hMass : U * Y = K := by
      apply mul_left_cancel₀ hScale.ne'
      calc
        _ = 4 * Real.pi * r ^ 2 * d * u := by
          dsimp only [scale, U, Y]
          field_simp [p.hρinf.ne', p.hc.ne']
        _ = _ := hFlux
        _ = _ := by
          dsimp only [scale, K, x]
          field_simp [p.hG.ne', p.hM.ne', p.hc.ne', hr.ne']
    have hU : u = p.c * U := (mul_div_cancel₀ _ p.hc.ne').symm
    have hGrav : p.G * p.M / r = p.c ^ 2 / x := by
      dsimp only [x]
      field_simp [hr.ne', p.hG.ne', p.hM.ne', p.hc.ne']
    have hSound : bondiSoundSq γ p.c p.ρinf d = p.c ^ 2 * Y ^ (γ - 1) := rfl
    have hEnergy : U ^ 2 / 2 + Y ^ (γ - 1) / (γ - 1) = 1 / (γ - 1) + 1 / x := by
      rw [hGrav, hSound, hU] at hBern
      apply mul_left_cancel₀ (pow_ne_zero 2 p.hc.ne')
      linear_combination hBern
    have hExp : Y ^ (γ + 1) = Y ^ (γ - 1) * Y ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hY]
      congr 1
      push_cast
      ring
    refine ⟨hMass, ?_, ?_⟩
    · change K ^ 2 / 2 + Y ^ (γ + 1) / (γ - 1) = _
      rw [← hMass, hExp]
      linear_combination Y ^ 2 * hEnergy
    · intro hSub
      have hSub' : U ^ 2 ≤ Y ^ (γ - 1) := by
        rw [hU, hSound, mul_pow] at hSub
        exact (mul_le_mul_iff_of_pos_left (pow_pos p.hc 2)).1 hSub
      change K ^ 2 ≤ Y ^ (γ + 1)
      rw [← hMass, hExp, mul_pow]
      exact mul_le_mul_of_nonneg_right hSub' (sq_nonneg Y)
  have hId : Tendsto (fun γ : ℝ => γ) l (𝓝 (5 / 3 : ℝ)) := nhdsWithin_le_nhds
  have hBelow : ∀ᶠ γ in l, 1 < γ ∧ γ < 5 / 3 := by
    filter_upwards [hId.eventually (Ioi_mem_nhds (show (1 : ℝ) < 5 / 3 by norm_num)),
      self_mem_nhdsWithin (s := Iio (5 / 3 : ℝ))] with γ hOne hTop
    exact ⟨hOne, hTop⟩
  have hRadius : Tendsto (fun γ : ℝ => p.G * p.M * (5 - 3 * γ) / (4 * p.c ^ 2))
      l (𝓝 0) := by
    simpa only [show (5 : ℝ) - 3 * (5 / 3) = 0 by norm_num, mul_zero, zero_div] using
      (((hId.const_mul 3).const_sub 5).const_mul (p.G * p.M)).div_const (4 * p.c ^ 2)
  have hRelations : ∀ᶠ γ in l,
      (v γ r / p.c) * y γ = k γ ∧ IsBondiNormalizedExteriorDensity x γ (k γ) (y γ) := by
    filter_upwards [hBelow, hRadius.eventually (Iio_mem_nhds hr)] with γ hγ hRadius
    obtain ⟨hPos, hMdot, hBern, _, _, hOuter⟩ := hFamily γ hγ.1 hγ.2
    have hSonic : p.G * p.M / (2 * (2 / (5 - 3 * γ) * p.c ^ 2)) =
        p.G * p.M * (5 - 3 * γ) / (4 * p.c ^ 2) := by
      field_simp [p.hc.ne', show 5 - 3 * γ ≠ 0 by linarith [hγ.2]]
      ring
    have hSub : v γ r ^ 2 ≤ bondiSoundSq γ p.c p.ρinf (ρ γ r) := by
      apply (hOuter r _).le
      rw [hSonic]
      exact hRadius
    obtain ⟨hMass, hEq, hIneq⟩ := hRelation γ (bondiPolytropicLambda γ) (ρ γ r) (v γ r)
      hγ.1 (hPos r hr).1 (hMdot r hr) (hBern r hr)
    exact ⟨hMass, div_pos (hPos r hr).1 p.hρinf, hEq, hIneq hSub⟩
  have hEndSub : v₀ r ^ 2 ≤ bondiSoundSq (5 / 3) p.c p.ρinf (ρ₀ r) := by
    obtain ⟨d, u, hD, hU, hP, hF, hE, _, hS, _⟩ := bondi_monatomic_classical_global_solution p
    have hKnown : IsBondiMonatomicCriticalFlow p d u := ⟨hD, hU, hP, hF, hE⟩
    have hEq := bondi_monatomic_critical_positive_axis_unique p ρ₀ v₀ d u hEndpoint hKnown
    rw [hEq.1 (mem_Ioi.mpr hr), hEq.2 (mem_Ioi.mpr hr)]
    exact (hS r hr).le
  obtain ⟨_, _, hEndPos, hEndFlux, hEndBern⟩ := hEndpoint
  obtain ⟨hEndMass, hEndEq, hEndIneq⟩ := hRelation (5 / 3) (1 / 4) (ρ₀ r) (v₀ r)
    (by norm_num) (hEndPos r hr).1 (by
      convert hEndFlux r hr using 1
      ring) (by
      norm_num
      linear_combination hEndBern r hr)
  have hy₀ : 0 < y₀ := div_pos (hEndPos r hr).1 p.hρinf
  have hy : Tendsto y l (𝓝 y₀) := bondi_normalized_density_tendsto_monatomic x hx y y₀
    (hRelations.mono fun _ h => h.2) ⟨hy₀, hEndEq, hEndIneq hEndSub⟩
  have hK : Tendsto k l (𝓝 k₀) :=
    bondi_polytropic_lambda_tendsto_monatomic.div_const (x ^ 2)
  have hVel : Tendsto (fun γ => p.c * (k γ / y γ)) l (𝓝 (v₀ r)) := by
    have hEnd : p.c * (k₀ / y₀) = v₀ r := by
      change (v₀ r / p.c) * y₀ = k₀ at hEndMass
      rw [← hEndMass, mul_div_cancel_right₀ _ hy₀.ne', mul_div_cancel₀ _ p.hc.ne']
    rw [← hEnd]
    exact (hK.div hy hy₀.ne').const_mul p.c
  refine ⟨?_, hVel.congr' ?_⟩
  · simpa only [y, y₀, mul_div_cancel₀ _ p.hρinf.ne'] using hy.const_mul p.ρinf
  · filter_upwards [hRelations] with γ h
    rw [← h.1, mul_div_cancel_right₀ _ h.2.1.ne', mul_div_cancel₀ _ p.hc.ne']

end Coelestis.Astrophysics
