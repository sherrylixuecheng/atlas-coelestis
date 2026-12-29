import Coelestis.AMOPhysics.FanoBandParentAssembly

/-!
# AM-28 · Two-channel check of the normalized absorption

Take two constant channels on `[0, 1]` with couplings `(1, 0)` and drives `(1, 1)`.
At the midpoint the two shifts vanish by symmetry. With the discrete energy also at
the midpoint and zero direct drive to that state, `q = ε = 0`. The driven uncoupled
channel contributes a background of `π`. Subtracting it leaves zero limiting absorption.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

example :
    let c : Fin 2 → ℝ → ℝ := ![fun _ => 1, fun _ => 0]
    let τ : Fin 2 → ℝ → ℝ := ![fun _ => 1, fun _ => 1]
    ∃ (A : ℝ → ℂ) (ψ : ℝ → Fin 2 → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → (∀ j, Continuous (ψ r j)) ∧
        (((1 / 2 : ℝ) : ℂ) + (r : ℂ) * I - ((1 / 2 : ℝ) : ℂ)) * A r -
          (∑ j, ∫ u in (0 : ℝ)..1, (c j u : ℂ) * ψ r j u) = 0 ∧
        ∀ j (u : ℝ), (((1 / 2 : ℝ) : ℂ) + (r : ℂ) * I - u) * ψ r j u =
          (c j u : ℂ) * A r + τ j u) ∧
      Tendsto (fun r => (-((∑ j, ∫ u in (0 : ℝ)..1, (τ j u : ℂ) * ψ r j u).im) -
        Real.pi) / Real.pi) (𝓝[>] 0) (𝓝 0) := by
  intro c τ
  have hc : ∀ j, Continuous (c j) := fun j => by fin_cases j <;> exact continuous_const
  have hτ : ∀ j, Continuous (τ j) := fun j => by fin_cases j <;> exact continuous_const
  have hK : ∑ j, c j (1 / 2) * τ j (1 / 2) ≠ 0 := by simp [c, τ, Fin.sum_univ_two]
  obtain ⟨_, _, _, A, ψ, hsol, hlim⟩ :=
    fano_several_continua_normalized_band_profile 0 1 (1 / 2) 0 (1 / 2) 0 c τ
      (by norm_num) (by norm_num) hc hτ hK le_rfl
      (fun u _ => by simp [c, Fin.sum_univ_two])
      (fun u _ => by simp [c, τ, Fin.sum_univ_two])
      (fun u _ => by simp [τ, Fin.sum_univ_two])
  refine ⟨A, ψ, ?_, ?_⟩
  · simpa only [Complex.ofReal_zero] using hsol
  · have hMid : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    norm_num [c, τ, Fin.sum_univ_two, fanoBandShift, fanoFlatShift, hMid] at hlim ⊢
    exact hlim

end Coelestis.AMOPhysics
