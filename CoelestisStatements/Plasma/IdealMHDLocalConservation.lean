import CoelestisStatements.Plasma.InductionMaterialStretching

/-!
# PL-06 · Local conservation of compressible ideal MHD

Use magnetic units with permeability one. At a point, the supplied
first jets satisfy the mass, material momentum, internal-energy and
ideal induction equations, with solenoidal magnetic field. The Newton
stress and magnetic pressure combine into conservative momentum flux.
The kinetic, magnetic and internal energy transfers cancel into the
standard total-energy flux. These are local balance laws for smooth
fields. The domain and boundary conditions for integrated balances are
separate.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Matrix Coelestis.ContinuumMechanics
open scoped BigOperators Matrix

/-- Total energy per unit volume, with magnetic permeability normalized to one. -/
noncomputable def idealMHDEnergy (ρ e : ℝ) (u B : Fin 3 → ℝ) : ℝ :=
  e + ρ * (u ⬝ᵥ u) / 2 + (B ⬝ᵥ B) / 2

/-- Differential of total energy on a directional primitive-state jet. -/
noncomputable def idealMHDEnergyVariation (ρ dρ de : ℝ) (u B du dB : Fin 3 → ℝ) : ℝ :=
  de + dρ * (u ⬝ᵥ u) / 2 + ρ * (u ⬝ᵥ du) + B ⬝ᵥ dB

/-- Conservative total-energy flux in permeability-one magnetic units. -/
noncomputable def idealMHDEnergyFlux (ρ p e : ℝ) (u B : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  (idealMHDEnergy ρ e u B + p + (B ⬝ᵥ B) / 2) * u j - (u ⬝ᵥ B) * B j

/-- The energy differential follows from the ordinary product rule. -/
theorem ideal_mhd_energy_derivative
    (ρ e : ℝ → ℝ) (u B : ℝ → Fin 3 → ℝ) (s dρ de : ℝ) (du dB : Fin 3 → ℝ)
    (hρ : HasDerivAt ρ dρ s) (he : HasDerivAt e de s)
    (hu : ∀ j, HasDerivAt (fun x => u x j) (du j) s)
    (hB : ∀ j, HasDerivAt (fun x => B x j) (dB j) s) :
    HasDerivAt (fun x => idealMHDEnergy (ρ x) (e x) (u x) (B x))
      (idealMHDEnergyVariation (ρ s) dρ de (u s) (B s) du dB) s := by
  sorry

/-- The directional derivative of the energy flux uses the same energy
differential and the stretching contribution in the Poynting product. -/
theorem ideal_mhd_energy_flux_derivative
    (ρ p e : ℝ → ℝ) (u B : ℝ → Fin 3 → ℝ) (s dρ dp de : ℝ)
    (du dB : Fin 3 → ℝ) (j : Fin 3)
    (hρ : HasDerivAt ρ dρ s) (hp : HasDerivAt p dp s) (he : HasDerivAt e de s)
    (hu : ∀ k, HasDerivAt (fun x => u x k) (du k) s)
    (hB : ∀ k, HasDerivAt (fun x => B x k) (dB k) s) :
    HasDerivAt (fun x => idealMHDEnergyFlux (ρ x) (p x) (e x) (u x) (B x) j)
      ((idealMHDEnergyVariation (ρ s) dρ de (u s) (B s) du dB + dp + B s ⬝ᵥ dB) * u s j +
        (idealMHDEnergy (ρ s) (e s) (u s) (B s) + p s + (B s ⬝ᵥ B s) / 2) * du j -
        ((du ⬝ᵥ B s + u s ⬝ᵥ dB) * B s j + (u s ⬝ᵥ B s) * dB j)) s := by
  sorry

/-- Local conservative momentum and total energy from the compressible
ideal-MHD equations. Matrices A and C are the gradients of u and B,
with component index first and derivative direction second. -/
theorem ideal_mhd_local_momentum_energy
    (ρ p e ρt et : ℝ) (u B ut Bt gρ gp ge : Fin 3 → ℝ)
    (A C : Matrix (Fin 3) (Fin 3) ℝ)
    (hMass : ρt + u ⬝ᵥ gρ + ρ * A.trace = 0)
    (hInternal : et + u ⬝ᵥ ge + (e + p) * A.trace = 0)
    (hSolenoidal : C.trace = 0)
    (hMomentum : ∀ i, ρ * (ut i + (A *ᵥ u) i) + gp i =
      (cartesianCurl C ⨯₃ B) i)
    (hInduction : Bt = cartesianCurl (inductionCrossGradient u B A C)) :
    (∀ i, ρt * u i + ρ * ut i +
      (∑ j, (gρ j * u i * u j + ρ * A i j * u j + ρ * u i * A j j -
        (C i j * B j + B i * C j j))) +
      (gp i + ∑ j, B j * C j i) = 0) ∧
    idealMHDEnergyVariation ρ ρt et u B ut Bt +
      (∑ j,
        ((idealMHDEnergyVariation ρ (gρ j) (ge j) u B (fun i => A i j) (fun i => C i j)
          + gp j + (B ⬝ᵥ (fun i => C i j))) * u j +
          (idealMHDEnergy ρ e u B + p + (B ⬝ᵥ B) / 2) * A j j -
          ((((fun i => A i j) ⬝ᵥ B) + (u ⬝ᵥ (fun i => C i j))) * B j +
            (u ⬝ᵥ B) * C j j))) = 0 := by
  sorry

end Coelestis.Plasma
