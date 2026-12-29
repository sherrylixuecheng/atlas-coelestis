import Coelestis.AMOPhysics.FanoSeveralContinua

/-! # AM-28 · Tests for the several-continua Fano profile

Two channels with constant couplings `c = (1, 0)` and drives `τ = (1, 1)` on the band `[0, 1]`
at `x = 1/2` satisfy every hypothesis of the combined theorem; the second channel is driven but
uncoupled, so it adds the non-interfering background `σ_b = π` to the modulated part `σ_a = π`.
For one channel the background vanishes and `σ_a = π τ(x)²` (AM-28's general-drive profile). -/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.AMOPhysics

/-- Known answer: one channel has no non-interfering background, and `σ_a = π τ(x)²`. -/
example (cx τx : ℝ) (hcx : cx ≠ 0) :
    Real.pi * ((∑ _j : Fin 1, τx ^ 2) - (∑ _j : Fin 1, cx * τx) ^ 2 / ∑ _j : Fin 1, cx ^ 2) = 0 ∧
      Real.pi * (∑ _j : Fin 1, cx * τx) ^ 2 / (∑ _j : Fin 1, cx ^ 2) = Real.pi * τx ^ 2 := by
  simp only [Finset.univ_unique, Finset.sum_singleton]
  constructor
  · field_simp
    ring
  · field_simp

/-- Known answer: a driven but uncoupled second channel gives `σ_a = σ_b = π`. -/
example :
    Real.pi * ((∑ j : Fin 2, (![1, 1] : Fin 2 → ℝ) j ^ 2) -
        (∑ j : Fin 2, (![1, 0] : Fin 2 → ℝ) j * (![1, 1] : Fin 2 → ℝ) j) ^ 2 /
          ∑ j : Fin 2, (![1, 0] : Fin 2 → ℝ) j ^ 2) = Real.pi ∧
      Real.pi * (∑ j : Fin 2, (![1, 0] : Fin 2 → ℝ) j * (![1, 1] : Fin 2 → ℝ) j) ^ 2 /
          (∑ j : Fin 2, (![1, 0] : Fin 2 → ℝ) j ^ 2) = Real.pi := by
  simp [Fin.sum_univ_two]

/-- Non-vacuity: the two-channel model satisfies every hypothesis, and its line sits on the
background `π`. -/
example (E d : ℝ) :
    let c : Fin 2 → ℝ → ℝ := ![fun _ => 1, fun _ => 0]
    let τ : Fin 2 → ℝ → ℝ := ![fun _ => 1, fun _ => 1]
    let ε := (1 / 2 - E - fanoBandShift 0 1 (1 / 2) (fun u => ∑ j, c j u ^ 2)) / Real.pi
    let q := (d + fanoBandShift 0 1 (1 / 2) (fun u => ∑ j, c j u * τ j u)) / Real.pi
    ∃ (A : ℝ → ℂ) (ψ : ℝ → Fin 2 → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → (∀ j, Continuous (ψ r j)) ∧
        (((1 / 2 : ℝ) : ℂ) + (r : ℂ) * I - E) * A r -
          (∑ j, ∫ u in (0 : ℝ)..1, (c j u : ℂ) * ψ r j u) = d ∧
        ∀ j (u : ℝ), (((1 / 2 : ℝ) : ℂ) + (r : ℂ) * I - u) * ψ r j u =
          (c j u : ℂ) * A r + τ j u) ∧
      Tendsto (fun r => -(((d : ℂ) * A r + ∑ j, ∫ u in (0 : ℝ)..1, (τ j u : ℂ) * ψ r j u).im))
        (𝓝[>] 0) (𝓝 (Real.pi * ((q + ε) ^ 2 / (1 + ε ^ 2)) + Real.pi)) := by
  intro c τ ε q
  have hc : ∀ j, Continuous (c j) := fun j => by fin_cases j <;> exact continuous_const
  have hτ : ∀ j, Continuous (τ j) := fun j => by fin_cases j <;> exact continuous_const
  have hK : ∑ j, c j (1 / 2) * τ j (1 / 2) ≠ 0 := by simp [c, τ, Fin.sum_univ_two]
  obtain ⟨A, ψ, hsol, hlim⟩ := fano_several_continua_band_profile 0 1 E d (1 / 2) 0 c τ
    (by norm_num) (by norm_num) hc hτ hK le_rfl
    (fun u _ => by simp [c, Fin.sum_univ_two]) (fun u _ => by simp [c, τ, Fin.sum_univ_two])
    (fun u _ => by simp [τ, Fin.sum_univ_two])
  refine ⟨A, ψ, hsol, ?_⟩
  convert hlim using 3 <;> simp [c, τ, ε, q, Fin.sum_univ_two]

end Coelestis.AMOPhysics
