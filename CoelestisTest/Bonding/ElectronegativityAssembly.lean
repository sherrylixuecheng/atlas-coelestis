import Coelestis.Bonding.ElectronegativityAssembly
import Coelestis.Bonding.MullikenElectronegativity
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Tests for CB-06 · Electronegativity as minus the electronic chemical potential (assembly)

1. **The finite-site hypotheses can hold together.** Two sites, `F(ρ) = 2(ρ₀ + ρ₁)` (a
   continuous linear map, so `F' = F`), `E(N) = 2N`, `D = univ`, `ρ₀ = (1/2, 1/2)`, `N₀ = 1`.
   The multiplier is the known slope `μ = 2`, each site derivative is `2`, and `χ = -2`.
2. **Three-point known answer.** `E(N-1) = 0`, `E(N) = -10`, `E(N+1) = -12`: `I = 10`, `A = 2`,
   `μ = -6`, and minus the slope of the model at `N` is `χ = 6`.
-/

namespace Coelestis.Bonding.AssemblyTest

open Coelestis.Bonding Filter Topology

/-- The two-site linear functional `F(ρ) = 2(ρ₀ + ρ₁)`. -/
private noncomputable def linF : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (2 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)

private theorem linF_apply (v : Fin 2 → ℝ) : linF v = 2 * ∑ i, v i := by
  simp [linF, Fin.sum_univ_two, mul_add]

/-- Test 1: the hypotheses hold together and the multiplier is `2`, with `χ = -2`. -/
example : ∃ μ : ℝ, μ = 2 ∧ linF (Pi.single 0 1) = μ ∧
    -deriv (fun N : ℝ => N * 2) 1 = -μ := by
  obtain ⟨μ, hsite, -, hd, hχ⟩ :=
    electronegativity_finiteSite (ι := Fin 2) linF linF (fun N : ℝ => N * 2) Set.univ
      ![1 / 2, 1 / 2] 1 Filter.univ_mem
      (fun ρ _ => le_of_eq (by simp only [linF_apply]; ring))
      (by norm_num [linF_apply, Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two])
      linF.hasFDerivAt (hasDerivAt_mul_const (2 : ℝ)).differentiableAt
  refine ⟨μ, ?_, hsite 0, hχ⟩
  rw [← hd]
  exact (hasDerivAt_mul_const (2 : ℝ)).deriv

/-- Test 2: the three-point model with `I = 10`, `A = 2` gives `χ = 6`. -/
example : -deriv (threePointQuad 0 (-10) (-12)) 0 = 6 := by
  rw [(electronegativity_threePoint 0 (-10) (-12)).2.2.1]
  norm_num [ionizationEnergy, electronAffinity]

/-- Test 2: the slope is the chemical potential `-6`. -/
example : chemPotential (ionizationEnergy 0 (-10)) (electronAffinity (-10) (-12)) = -6 := by
  rw [(electronegativity_threePoint 0 (-10) (-12)).2.1]
  norm_num [ionizationEnergy, electronAffinity]

/-- The supporting slopes for the three-point kink fill the interval `[-10, -2]`. -/
example (μ : ℝ) :
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, -10 + μ * t ≤ pieceLinEnergy 0 (-10) (-12) t) ↔
      μ ∈ Set.Icc (-10 : ℝ) (-2) := by
  constructor
  · intro h
    have hl := h (-1) (by norm_num)
    have hr := h 1 (by norm_num)
    rw [(pieceLinEnergy_interpolates _ _ _).1] at hl
    rw [(pieceLinEnergy_interpolates _ _ _).2.2] at hr
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hr⟩ t _
    by_cases ht : t ≤ 0
    · rw [pieceLinEnergy, ite_eq_left ht]
      norm_num [ionizationEnergy]
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (neg_nonneg.mpr ht)]
    · rw [pieceLinEnergy, ite_eq_right ht]
      norm_num [electronAffinity]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (le_of_lt (lt_of_not_ge ht))]

/-- For the same energies the one-sided slopes and quadratic slope describe distinct models. -/
example :
    HasDerivWithinAt (pieceLinEnergy 0 (-10) (-12)) (-10) (Set.Iic 0) 0 ∧
    HasDerivWithinAt (pieceLinEnergy 0 (-10) (-12)) (-2) (Set.Ici 0) 0 ∧
    ¬ DifferentiableAt ℝ (pieceLinEnergy 0 (-10) (-12)) 0 := by
  obtain ⟨hl, hr⟩ := pieceLinEnergy_hasDerivWithinAt 0 (-10) (-12)
  rw [pieceLinEnergy_differentiableAt_iff]
  norm_num [ionizationEnergy, electronAffinity] at hl hr ⊢
  exact ⟨hl, hr⟩

end Coelestis.Bonding.AssemblyTest
