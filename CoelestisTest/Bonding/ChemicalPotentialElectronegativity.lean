import Coelestis.Bonding.ChemicalPotentialElectronegativity
import Coelestis.Bonding.MullikenElectronegativity
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for CB-17 · Electronegativity as minus the electronic chemical potential

1. **Sanderson direction, known answers.** `I_A = 10`, `A_A = 2` (`χ_A = 6`, `μ_A = -6`) and
   `I_B = 6`, `A_B = 0` (`χ_B = 3`, `μ_B = -3`), `η_A = η_B = 1`: `ΔN* = 3/4 > 0`, electrons flow
   to the more electronegative `A`. Equal electronegativities `χ = 3` (`I, A = 5, 1` and `4, 2`)
   give zero transfer.
2. **Equalization, known answer.** `μ_A = -4`, `μ_B = -2`, `η_A = η_B = 1`: `ΔN* = 1/2` and both
   chemical potentials become `-3 = (1·(-4) + 1·(-2))/2`.
3. **The envelope hypotheses can hold together.** Two sites, `F(ρ) = 2(ρ₀ + ρ₁)` (a continuous
   linear map, so `F' = F`), `E(N) = 2N`, `D = univ`, `ρ₀ = (1/2, 1/2)`, `N₀ = 1`; then the
   multiplier is `μ = 2 = E'(1)` and `χ = -2`.
4. **Non-degenerate envelope.** Two sites, the strictly convex `F(ρ) = ρ₀² + ρ₁²`, whose
   minimum on `ρ₀ + ρ₁ = N` is `E(N) = N²/2` at `ρ = (N/2, N/2)`. Here `E ∘ Σ < F` off the
   diagonal, so the upper contact is not an identity. At `ρ₀ = (1/2, 1/2)`, `N₀ = 1` the
   hypotheses hold together and the multiplier produced is the known slope `μ = E'(1) = 1`,
   read off the minimizer rather than supplied.
-/

namespace Coelestis.Bonding.Test

open Coelestis.Bonding

/-- Test 1: electrons flow to the more electronegative system. -/
example : 0 < (chemPotential 6 0 - chemPotential 10 2) / (2 * ((1 : ℝ) + 1)) :=
  (sanderson_flow_direction 10 2 6 0 1 1 (by norm_num)).1.2
    (by norm_num [mullikenElectronegativity])

/-- Test 1: the optimal transfer is `3/4` electron. -/
example : (chemPotential 6 0 - chemPotential 10 2) / (2 * ((1 : ℝ) + 1)) = 3 / 4 := by
  norm_num [chemPotential]

/-- Test 1: equal electronegativities give zero transfer. -/
example : (chemPotential 4 2 - chemPotential 5 1) / (2 * ((1 : ℝ) + 1)) = 0 :=
  (sanderson_flow_direction 5 1 4 2 1 1 (by norm_num)).2.1.2
    (by norm_num [mullikenElectronegativity])

/-- Test 2: the equalized chemical potentials, from the theorem. -/
example : (-4 : ℝ) + 2 * 1 * ((-2 - -4) / (2 * (1 + 1))) =
    -2 + 2 * 1 * (-((-2 - -4) / (2 * (1 + 1)))) :=
  (chemPotential_equalized (-4) 1 (-2) 1 (by norm_num)).2.2.1

/-- Test 2: known value `-3` of the common chemical potential. -/
example : (-4 : ℝ) + 2 * 1 * ((-2 - -4) / (2 * (1 + 1))) = -3 := by norm_num

/-- Test 3: the two-site linear functional `F(ρ) = 2(ρ₀ + ρ₁)`. -/
private noncomputable def linF : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (2 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)

private theorem linF_apply (v : Fin 2 → ℝ) : linF v = 2 * ∑ i, v i := by
  simp [linF, Fin.sum_univ_two, mul_add]

/-- Test 3: the hypotheses of `hasDerivAt_energy_of_lagrange` hold together. -/
example : HasDerivAt (fun N : ℝ => N * 2) 2 1 :=
  hasDerivAt_energy_of_lagrange (ι := Fin 2) linF linF (fun N : ℝ => N * 2) Set.univ
    ![1 / 2, 1 / 2] 1 2 Filter.univ_mem
    (fun ρ _ => le_of_eq (by simp only [linF_apply]; ring))
    (by norm_num [linF_apply, Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two])
    linF.hasFDerivAt linF_apply (hasDerivAt_mul_const (2 : ℝ)).differentiableAt

/-- Test 3: the hypotheses of `electronegativity_eq_neg_multiplier` hold together, and the
multiplier it produces is the known slope `μ = 2`. -/
example : ∃ μ : ℝ, μ = 2 ∧ -deriv (fun N : ℝ => N * 2) 1 = -μ := by
  obtain ⟨μ, -, hμ, hχ⟩ :=
    electronegativity_eq_neg_multiplier (ι := Fin 2) linF linF (fun N : ℝ => N * 2) Set.univ
      ![1 / 2, 1 / 2] 1 Filter.univ_mem
      (fun ρ _ => le_of_eq (by simp only [linF_apply]; ring))
      (by norm_num [linF_apply, Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two])
      linF.hasFDerivAt (hasDerivAt_mul_const (2 : ℝ)).differentiableAt
  exact ⟨μ, hμ.unique (hasDerivAt_mul_const (2 : ℝ)), hχ⟩

/-- Test 4: the energy `E(N) = N²/2` of the two-site quadratic model has slope `1` at `N = 1`. -/
private theorem quadE_hasDerivAt : HasDerivAt (fun N : ℝ => N * N / 2) 1 1 :=
  (((hasDerivAt_id' (1 : ℝ)).fun_mul (hasDerivAt_id' (1 : ℝ))).div_const 2).congr_deriv
    (by norm_num)

/-- Test 4: the quadratic functional `F(ρ) = ρ₀² + ρ₁²` is Fréchet differentiable at
`(1/2, 1/2)`. -/
private theorem quadF_hasFDerivAt :
    ∃ F' : (Fin 2 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun ρ : Fin 2 → ℝ => ρ 0 * ρ 0 + ρ 1 * ρ 1) F' (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
  ⟨_, ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (![1 / 2, 1 / 2] : Fin 2 → ℝ)).fun_mul
      (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (![1 / 2, 1 / 2] : Fin 2 → ℝ))).fun_add
    ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (![1 / 2, 1 / 2] : Fin 2 → ℝ)).fun_mul
      (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (![1 / 2, 1 / 2] : Fin 2 → ℝ)))⟩

/-- Test 4: the hypotheses of `electronegativity_eq_neg_multiplier` hold together for the
strictly convex two-site model, with `E ∘ Σ ≠ F`, and the multiplier is the known `μ = 1`. -/
example : ∃ μ : ℝ, μ = 1 ∧ -deriv (fun N : ℝ => N * N / 2) 1 = -μ := by
  obtain ⟨F', hF⟩ := quadF_hasFDerivAt
  obtain ⟨μ, -, hμ, hχ⟩ :=
    electronegativity_eq_neg_multiplier (ι := Fin 2)
      (fun ρ : Fin 2 → ℝ => ρ 0 * ρ 0 + ρ 1 * ρ 1) F' (fun N : ℝ => N * N / 2) Set.univ
      ![1 / 2, 1 / 2] 1 Filter.univ_mem
      (fun ρ _ => by
        simp only [Fin.sum_univ_two]
        nlinarith [sq_nonneg (ρ 0 - ρ 1)])
      (by norm_num) (by norm_num [Fin.sum_univ_two]) hF quadE_hasDerivAt.differentiableAt
  exact ⟨μ, hμ.unique quadE_hasDerivAt, hχ⟩

/-- Test 4: away from the diagonal the upper contact is strict, `E(Σρ) < F(ρ)`, so the
witness is not the degenerate `E ∘ Σ = F` case. -/
example : (fun N : ℝ => N * N / 2) ((1 : ℝ) + 0) <
    (fun ρ : Fin 2 → ℝ => ρ 0 * ρ 0 + ρ 1 * ρ 1) ![1, 0] := by
  norm_num

/-- The numerical kink has no differentiable upper contact for a one-site model. -/
example (F : (Fin 1 → ℝ) → ℝ)
    (hLower : ∀ ρ, pieceLinEnergy 0 (-10) (-12) (ρ 0) ≤ F ρ)
    (hAttain : F 0 = -10) : ¬ DifferentiableAt ℝ F 0 := by
  intro hF
  exact no_differentiable_upper_contact_at_kink 0 F (fderiv ℝ F 0) Set.univ 0
    0 (-10) (-12) 0 (by norm_num [electronAffinity, ionizationEnergy]) Filter.univ_mem
    (fun ρ _ => by simpa using hLower ρ) hAttain (by simp) hF.hasFDerivAt

end Coelestis.Bonding.Test
