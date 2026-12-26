import EYMStress
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Field strength, stress and field equation of the spherical magnetic ansatz (GR-32)

GR-32 defines `ρ`, `p_r`, `p_T` by formula. Here they are obtained from the SU(2) field strength.
In the orthonormal frame `(dℓ, r dθ, r sin θ dφ)` the static magnetic ansatz has components
`F¹_{ℓθ} = F²_{ℓφ} = W₁/r` and `F³_{θφ} = -(1 - W²)/r²`, where `W₁ = dW/dℓ`. The tensor
`T_{ij} = (1/g²)(F^a_{ik} F^a_{jk} - δ_{ij} F²/4)` is diagonal with entries `p_r, p_T, p_T`, and
`T_{00} = F²/(4 g²)` is `ρ`.

For the metric `-N² dt² + dℓ² + r(ℓ)² dΩ²` the radial divergence of this stress is
`2 W₁/(g² r²)` times the Yang–Mills residual `W₂ + (N₁/N) W₁ - W(W² - 1)/r²`, for any profile.
The cap `W = cos (ℓ/L)`, `r = L sin (ℓ/L)`, `N = 1` and the neck `W = 0` solve the equation.

Setting: smooth profiles at a point with `g, r, N ≠ 0`. The potential-to-field-strength step and
the variation of the action are not formalized, and no coupled Einstein solution is claimed.
Catalogue id: GR-32. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Matrix

namespace Coelestis.GeneralRelativity

/-- Spatial field strength `F^a_{ij}` of the magnetic ansatz in the orthonormal frame. -/
noncomputable def magneticFieldStrength (W W₁ r : ℝ) : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![0, W₁ / r, 0; -(W₁ / r), 0, 0; 0, 0, 0],
    !![0, 0, W₁ / r; 0, 0, 0; -(W₁ / r), 0, 0],
    !![0, 0, 0; 0, 0, -((1 - W ^ 2) / r ^ 2); 0, (1 - W ^ 2) / r ^ 2, 0]]

/-- The invariant `F^a_{ij} F^a_{ij}`. -/
noncomputable def fieldStrengthSq (F : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ a, ∑ i, ∑ j, F a i j ^ 2

/-- Spatial stress `(1/g²)(F^a_{ik} F^a_{jk} - δ_{ij} F²/4)` of a purely magnetic field. -/
noncomputable def magneticStress (g : ℝ) (F : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) : ℝ :=
  1 / g ^ 2 * ((∑ a, ∑ k, F a i k * F a j k) - if i = j then fieldStrengthSq F / 4 else 0)

/-- Yang–Mills residual of the static magnetic ansatz. -/
noncomputable def yangMillsResidual (N N₁ r W W₁ W₂ : ℝ) : ℝ :=
  W₂ + N₁ / N * W₁ - W * (W ^ 2 - 1) / r ^ 2

/-- The energy density of the field-strength tensor is the reduced `ρ`. -/
theorem magnetic_energy_density_eq (g W W₁ r : ℝ) :
    1 / g ^ 2 * (fieldStrengthSq (magneticFieldStrength W W₁ r) / 4) = CFT.EYM.rho g W W₁ r := by
  simp [fieldStrengthSq, magneticFieldStrength, CFT.EYM.rho, Fin.sum_univ_three]
  ring

/-- The stress of the field-strength tensor is diagonal with the reduced pressures. -/
theorem magnetic_stress_eq (g W W₁ r : ℝ) (i j : Fin 3) :
    magneticStress g (magneticFieldStrength W W₁ r) i j =
      Matrix.diagonal ![CFT.EYM.pr g W W₁ r, CFT.EYM.pT g W W₁ r, CFT.EYM.pT g W W₁ r] i j := by
  fin_cases i <;> fin_cases j <;>
    simp [magneticStress, fieldStrengthSq, magneticFieldStrength, CFT.EYM.pr, CFT.EYM.pT,
      Fin.sum_univ_three] <;> ring

/-- Radial balance of the reduced stress equals `2 W₁/(g² r²)` times the Yang–Mills residual. -/
theorem reduced_stress_balance {g N₀ N₁ r₁ W₂ x : ℝ} {W W₁ r : ℝ → ℝ}
    (hg : g ≠ 0) (hr : r x ≠ 0)
    (hW : HasDerivAt W (W₁ x) x) (hW₁ : HasDerivAt W₁ W₂ x) (hRadius : HasDerivAt r r₁ x) :
    ∃ p' : ℝ, HasDerivAt (fun s => CFT.EYM.pr g (W s) (W₁ s) (r s)) p' x ∧
      p' + N₁ / N₀ * (CFT.EYM.rho g (W x) (W₁ x) (r x) + CFT.EYM.pr g (W x) (W₁ x) (r x)) +
          2 * r₁ / r x * (CFT.EYM.pr g (W x) (W₁ x) (r x) - CFT.EYM.pT g (W x) (W₁ x) (r x)) =
        2 * W₁ x / (g ^ 2 * r x ^ 2) * yangMillsResidual N₀ N₁ (r x) (W x) (W₁ x) W₂ := by
  have hWSq : HasDerivAt (fun s => W s ^ 2) (2 * W x * W₁ x) x :=
    (hW.fun_pow 2).congr_deriv (by norm_num)
  have hRadiusSq : HasDerivAt (fun s => r s ^ 2) (2 * r x * r₁) x :=
    (hRadius.fun_pow 2).congr_deriv (by norm_num)
  have hCurvature : HasDerivAt (fun s => (1 - W s ^ 2) / r s ^ 2)
      ((-(2 * W x * W₁ x) * r x ^ 2 - (1 - W x ^ 2) * (2 * r x * r₁)) / (r x ^ 2) ^ 2) x :=
    (hWSq.const_sub 1).fun_div hRadiusSq (pow_ne_zero 2 hr)
  have hCurvatureSq : HasDerivAt (fun s => ((1 - W s ^ 2) / r s ^ 2) ^ 2)
      (2 * ((1 - W x ^ 2) / r x ^ 2) *
        ((-(2 * W x * W₁ x) * r x ^ 2 - (1 - W x ^ 2) * (2 * r x * r₁)) / (r x ^ 2) ^ 2)) x :=
    (hCurvature.fun_pow 2).congr_deriv (by norm_num)
  have hGradientSq : HasDerivAt (fun s => (W₁ s / r s) ^ 2)
      (2 * (W₁ x / r x) * ((W₂ * r x - W₁ x * r₁) / r x ^ 2)) x :=
    ((hW₁.fun_div hRadius hr).fun_pow 2).congr_deriv (by norm_num)
  have hPressure := ((((hCurvatureSq.fun_add (hGradientSq.const_mul 2)).const_mul (1 / 2)).fun_sub
    hCurvatureSq).const_mul (1 / g ^ 2))
  refine ⟨_, hPressure, ?_⟩
  unfold CFT.EYM.rho CFT.EYM.pr CFT.EYM.pT yangMillsResidual
  generalize N₁ / N₀ = ν
  field_simp
  ring

/-- The cap profile solves the Yang–Mills equation on the static round three-sphere. -/
theorem cap_solves_yangMills {L x : ℝ} (hL : L ≠ 0) (hx : Real.sin (x / L) ≠ 0) :
    HasDerivAt (fun s => Real.cos (s / L)) (-(Real.sin (x / L)) / L) x ∧
    HasDerivAt (fun s => -(Real.sin (s / L)) / L) (-(Real.cos (x / L)) / L ^ 2) x ∧
    yangMillsResidual 1 0 (L * Real.sin (x / L)) (Real.cos (x / L)) (-(Real.sin (x / L)) / L)
      (-(Real.cos (x / L)) / L ^ 2) = 0 := by
  have hInner : HasDerivAt (fun s : ℝ => s / L) (1 / L) x := (hasDerivAt_id' x).div_const L
  refine ⟨?_, ?_, ?_⟩
  · refine hInner.cos.congr_deriv ?_
    ring
  · refine (hInner.sin.fun_neg.div_const L).congr_deriv ?_
    ring
  · have hTrig : Real.cos (x / L) ^ 2 - 1 = -(Real.sin (x / L) ^ 2) := by
      linarith [Real.sin_sq_add_cos_sq (x / L)]
    unfold yangMillsResidual
    rw [hTrig]
    field_simp
    ring

/-- The neck profile `W = 0` solves the Yang–Mills equation for every lapse and radius. -/
theorem neck_solves_yangMills (N N₁ r : ℝ) : yangMillsResidual N N₁ r 0 0 0 = 0 := by
  simp [yangMillsResidual]

end Coelestis.GeneralRelativity
