import Coelestis.Microstructure.CobleGrainMassBalance

/-!
# Tests for MK-18 · Coble creep from the mass balance of a grain

* Non-vacuity of the mass balance: a unit grain whose length grows and whose width shrinks at
  unit rate satisfies both plating hypotheses with `m = δ = L = J = Ω = 1`.
* Known answer: its strain rate is `1`, its lateral strain rate `-1`.
* Non-vacuity of the Coble hypotheses: the stress-indexed linear vacancy profiles on `[0, 1]`
  with `c₀ = Ω = kT = D_gb,v = 1`, together with a grain that elongates at the rate set by the
  boundary flux, satisfy every hypothesis of `coble_strain_rate_single_channel`; the theorem then
  gives the known answer `ε̇(σ) = 2 sinh σ` for `δ = 1`.
-/

set_option autoImplicit false

open Filter Topology Set

namespace CoelestisTest.Microstructure.CobleGrainMassBalance

open Coelestis.Microstructure

lemma length_hasDerivAt (K : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 + K * s) K t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul K).const_add 1

/-- Non-vacuity and known answer of the plating balance: `ℓ(t) = 1 + t`, `w(t) = 1 - t`. -/
example :
    (1 : ℝ) / (fun s : ℝ => 1 + 1 * s) 0 = 1 * 1 / 1 * 1 * 1 / 1 ∧
      (-1 : ℝ) / (fun s : ℝ => 1 + (-1) * s) 0 = -((1 : ℝ) / (fun s : ℝ => 1 + 1 * s) 0) ∧
      HasDerivAt (fun t => (fun s : ℝ => 1 + 1 * s) t * (fun s : ℝ => 1 + (-1) * s) t * 1) 0 0 :=
  grain_mass_balance_strain_rate (fun s => 1 + 1 * s) (fun s => 1 + (-1) * s) 1 (-1) 0 1 1 1 1 1 1
    one_pos one_pos (by norm_num) (by norm_num) (length_hasDerivAt 1 0) (length_hasDerivAt (-1) 0)
    (by norm_num) (by norm_num)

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

/-- Grain length at stress `σ`: it elongates at the rate `-D_gb,v c'(0)` set by the boundary
flux (all other constants are `1`). -/
noncomputable def grainLength (σ : ℝ) : ℝ → ℝ :=
  fun s => 1 + (-1 * deriv (profile σ) 0) * s

lemma grainLength_deposit (σ : ℝ) :
    deriv (grainLength σ) 0 * (1 * 1) = (1 * 1) * (-1 * deriv (profile σ) 0) * 1 := by
  have hRate : HasDerivAt (grainLength σ) (-1 * deriv (profile σ) 0) 0 :=
    length_hasDerivAt _ 0
  rw [hRate.deriv]
  ring

/-- Non-vacuity of the Coble hypotheses without the strain-rate conversion, and the known
answer `ε̇(σ) = 2 sinh σ`. -/
example : ∀ σ : ℝ, deriv (grainLength σ) 0 / grainLength σ 0 =
    2 * 1 * 1 / 1 ^ 3 * Real.sinh (σ * 1 / 1) :=
  (coble_strain_rate_single_channel profile grainLength (fun _ _ => 1)
    1 1 1 1 1 1 1 1 0 0 one_pos zero_le_one one_pos zero_le_one zero_le_one one_pos one_pos
    ⟨le_rfl, zero_le_one⟩
    (fun σ => (profile_solves σ).1) (fun σ => (profile_solves σ).2.1)
    (fun σ => (profile_solves σ).2.2) profile_left profile_right
    (fun σ => by simp [grainLength]) (fun _ => rfl) grainLength_deposit (by norm_num)).1

end CoelestisTest.Microstructure.CobleGrainMassBalance
