import Coelestis.Microstructure.DiffusionalCreepBVP

/-!
# Tests for MK-18 and MK-19 · diffusional creep from a steady vacancy boundary-value problem

* Non-vacuity: the stress-indexed family of linear profiles on `[0, 1]` with
  `c₀ = Ω = kT = D_v = 1` satisfies every hypothesis of `nabarro_herring_strain_rate` and of
  `coble_strain_rate` (with `δ = 1/2`), and the theorems then give `ε̇(σ) = 2 sinh σ` and
  `ε̇(σ) = sinh σ`.
* Known answers: at zero stress the steady profile is the constant `c₀` and the flux vanishes;
  the profile `x ↦ 3 - 2x` on `[0, 1]` is recovered from its end values.
-/

set_option autoImplicit false

open Filter Topology Set

namespace CoelestisTest.Microstructure.DiffusionalCreepBVP

open Coelestis.Microstructure

/-- The linear vacancy profile on `[0, 1]` at stress `σ` with `c₀ = Ω = kT = 1`. -/
noncomputable def profile (σ : ℝ) : ℝ → ℝ :=
  fun x => Real.exp σ + (Real.exp (-σ) - Real.exp σ) / 1 * x

lemma profile_solves (σ : ℝ) :
    Differentiable ℝ (profile σ) ∧ Differentiable ℝ (deriv (profile σ)) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv (profile σ)) x = 0 := by
  obtain ⟨hDiff, hDiff2, hSteady, -, -⟩ :=
    linear_profile_solves 1 (Real.exp σ) (Real.exp (-σ)) one_pos
  exact ⟨hDiff, hDiff2, hSteady⟩

lemma profile_left (σ : ℝ) : profile σ 0 = 1 * Real.exp (σ * 1 / 1) := by
  simp [profile]

lemma profile_right (σ : ℝ) : profile σ 1 = 1 * Real.exp (-(σ * 1 / 1)) := by
  simp [profile]

/-- Non-vacuity of the Nabarro–Herring hypotheses, and the resulting strain rate. -/
example : ∀ σ : ℝ,
    (fun s => (-1 * deriv (profile s) 0) * 1 / 1) σ = 2 * 1 / 1 ^ 2 * Real.sinh (σ * 1 / 1) :=
  (nabarro_herring_strain_rate profile (fun s => (-1 * deriv (profile s) 0) * 1 / 1)
    1 1 1 1 1 1 0 one_pos zero_le_one zero_le_one one_pos one_pos ⟨le_rfl, zero_le_one⟩
    (fun σ => (profile_solves σ).1) (fun σ => (profile_solves σ).2.1)
    (fun σ => (profile_solves σ).2.2) profile_left profile_right
    (fun _ => rfl) (by norm_num)).1

/-- Non-vacuity of the Coble hypotheses (`δ = 1/2`), and the resulting small-stress law. -/
example : Tendsto
    (fun σ => (fun s => (1 / 2 : ℝ) / 1 * (-1 * deriv (profile s) 0) * 1 / 1) σ / σ)
    (𝓝[≠] 0) (𝓝 (2 * 1 * (1 / 2) * 1 / (1 * 1 ^ 3))) :=
  (coble_strain_rate profile (fun s => (1 / 2 : ℝ) / 1 * (-1 * deriv (profile s) 0) * 1 / 1)
    1 (1 / 2) 1 1 1 1 1 0 one_pos (by norm_num) zero_le_one zero_le_one one_pos one_pos
    ⟨le_rfl, zero_le_one⟩
    (fun σ => (profile_solves σ).1) (fun σ => (profile_solves σ).2.1)
    (fun σ => (profile_solves σ).2.2) profile_left profile_right
    (fun _ => rfl) (by norm_num)).2.2

/-- Known answer: at zero stress both faces sit at `c₀`, so the steady flux vanishes. -/
example (c : ℝ → ℝ) (d Dv c₀ Ω kT : ℝ) (hd : 0 < d)
    (hDiff : Differentiable ℝ c) (hDiff2 : Differentiable ℝ (deriv c))
    (hSteady : ∀ x ∈ Ioo 0 d, deriv (deriv c) x = 0)
    (hTensile : c 0 = c₀ * Real.exp (0 * Ω / kT))
    (hCompressive : c d = c₀ * Real.exp (-(0 * Ω / kT))) :
    ∀ x ∈ Icc 0 d, -Dv * deriv c x = 0 := by
  intro x hx
  rw [(steady_vacancy_flux c d Dv c₀ 0 Ω kT hd hDiff hDiff2 hSteady hTensile hCompressive
    x hx).2]
  simp

/-- Known answer: a solution with end values `3` and `1` on `[0, 1]` is `x ↦ 3 - 2x`. -/
example (c : ℝ → ℝ) (hDiff : Differentiable ℝ c) (hDiff2 : Differentiable ℝ (deriv c))
    (hSteady : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv c) x = 0)
    (hLeft : c 0 = 3) (hRight : c 1 = 1) :
    c (1 / 2) = 2 := by
  rw [steady_profile_eq_linear c 1 3 1 one_pos hDiff hDiff2 hSteady hLeft hRight (1 / 2)
    ⟨by norm_num, by norm_num⟩]
  norm_num

end CoelestisTest.Microstructure.DiffusionalCreepBVP
