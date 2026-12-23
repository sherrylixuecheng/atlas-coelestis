import Coelestis.ClassicalDynamics.ThermodynamicIntegration

/-!
# Tests for MD-12 · Thermodynamic integration

Two-state system `X = Bool` with level energies `E false = 0`, `E true = 1`, at `β = 1`, coupled
linearly: `U_λ(x) = λ E(x)` (the linear path from `U₀ = 0` to `U₁ = E`).

1. **The hypotheses can hold together**: this family satisfies the C¹ hypotheses of the
   integrated form on `[0, 1]`, with `∂U/∂λ = E`.
2. **Known answer (differential form)**: at `λ = 0` both states are equally likely, so
   `dF/dλ = ⟨E⟩₀ = 1/2`.
3. **Known answer (integrated form)**: `F(0) = -log 2` and `F(1) = -log(1 + e⁻¹)`, so
   `∫₀¹ ⟨E⟩_λ dλ = log 2 - log(1 + e⁻¹)`.
-/

namespace Coelestis.ClassicalDynamics.Test

open ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
open Coelestis.ClassicalDynamics

/-- Two levels, at energy `0` and `1`. -/
private def E2 : Bool → ℝ := fun b => if b then 1 else 0

/-- Coupling family `U_λ = λ E`. -/
private def U2 : ℝ → Bool → ℝ := fun l x => l * E2 x

private theorem U2_hasDerivAt (l : ℝ) (x : Bool) : HasDerivAt (fun s => U2 s x) (E2 x) l := by
  simpa [U2] using (hasDerivAt_id l).mul_const (E2 x)

/-- Test 1: the hypotheses of `freeEnergy_sub_eq_integral_canonicalAvg` are satisfiable. -/
example : ∃ (U dU : ℝ → Bool → ℝ),
    (∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ x, HasDerivAt (fun s => U s x) (dU l x) l) ∧
      ∀ x, ContinuousOn (fun l => dU l x) (Set.Icc 0 1) :=
  ⟨U2, fun _ => E2, fun l _ x => U2_hasDerivAt l x, fun _ => continuousOn_const⟩

private theorem U2_zero : U2 0 = fun _ => 0 := by funext x; simp [U2]

private theorem U2_one : U2 1 = E2 := by funext x; simp [U2]

/-- At `λ = 0` the canonical average of `E` is `1/2`. -/
private theorem canonicalAvg_U2_zero : canonicalAvg 1 (U2 0) E2 = 1 / 2 := by
  rw [U2_zero]
  simp [canonicalAvg, boltz, Z, E2]

/-- Test 2: `dF/dλ` at `λ = 0` equals `1/2`. -/
example : HasDerivAt (fun s => freeEnergy 1 (U2 s)) (1 / 2) 0 := by
  have h := freeEnergy_hasDerivAt_canonicalAvg 1 one_pos U2 (fun _ => E2) 0
    (fun x => U2_hasDerivAt 0 x)
  rwa [canonicalAvg_U2_zero] at h

private theorem freeEnergy_U2_zero : freeEnergy 1 (U2 0) = -Real.log 2 := by
  rw [U2_zero]
  simp [freeEnergy, Z]

private theorem freeEnergy_U2_one : freeEnergy 1 (U2 1) = -Real.log (1 + Real.exp (-1)) := by
  rw [U2_one]
  simp [freeEnergy, Z, E2, add_comm]

/-- Test 3: `∫₀¹ ⟨E⟩_λ dλ = log 2 - log(1 + e⁻¹)`. -/
example : ∫ l in (0 : ℝ)..1, canonicalAvg 1 (U2 l) E2 =
    Real.log 2 - Real.log (1 + Real.exp (-1)) := by
  have h := freeEnergy_sub_eq_integral_canonicalAvg 1 one_pos U2 (fun _ => E2)
    (fun l _ x => U2_hasDerivAt l x) (fun _ => continuousOn_const)
  rw [← h, freeEnergy_U2_zero, freeEnergy_U2_one]
  ring

end Coelestis.ClassicalDynamics.Test
