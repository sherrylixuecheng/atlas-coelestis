import CoelestisStatements.Plasma.IdealMHDWholeSpaceConservation
import CoelestisStatements.Plasma.IdealMHDInitialFluxAssembly
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# PL-06 · Decaying whole-space ideal MHD and material magnetic flux

For smooth compressible ideal MHD in units of magnetic permeability one,
normal components of the physical fluxes bounded by K/R³ on the faces of
cubes of radius R give a net outward flux bounded by 24K/R. The box
balances and exhaustion then identify the whole-space mass, momentum
and total energy at two times, assuming integrable endpoint densities.
The same Eulerian velocity and magnetic field give frozen magnetic flux
on transported patches from the initial divergence constraint.

The smooth fields and flow map are given. The result concerns the
listed spatial decay regime and material parametrizations.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Set Filter Matrix Coelestis.ContinuumMechanics
open scoped BigOperators Matrix Topology

local notation "R3" => (Fin 3 → ℝ)

/-- The signed flux across a cube of radius R is bounded by 24K/R when
each normal flux component on the six faces is bounded by K/R³. -/
theorem mhd_cube_flux_bound (F : R3 → R3) (R K : ℝ) (hR : 0 < R)
    (hF : ∀ x j, |x j| = R → |F x j| ≤ K / R ^ 3) :
    |mhdBoxFlux (fun _ => -R) (fun _ => R) F| ≤ 24 * K / R := by
  sorry

/-- Decaying classical compressible ideal MHD conserves whole-space mass,
momentum, and energy and the flux through the transported material patch. -/
theorem ideal_mhd_decaying_conservation_and_frozen_flux
    (ρ p e : ℝ → R3 → ℝ) (u B : ℝ → R3 → R3)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hp : ContDiff ℝ 1 (Function.uncurry p))
    (he : ContDiff ℝ 1 (Function.uncurry e))
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hB : ContDiff ℝ 2 (Function.uncurry B))
    (ρt et : ℝ → R3 → ℝ) (ut Bt : ℝ → R3 → R3)
    (gρ gp ge : ℝ → R3 → R3) (A C : ℝ → R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hTime : ∀ t x,
      HasDerivAt (fun s => ρ s x) (ρt t x) t ∧
      HasDerivAt (fun s => e s x) (et t x) t ∧
      (∀ j, HasDerivAt (fun s => u s x j) (ut t x j) t) ∧
      (∀ j, HasDerivAt (fun s => B s x j) (Bt t x j) t))
    (hSpace : ∀ t x, ∀ j : Fin 3,
      HasDerivAt (fun s : ℝ => ρ t (x + s • Pi.single j 1)) (gρ t x j) 0 ∧
      HasDerivAt (fun s : ℝ => p t (x + s • Pi.single j 1)) (gp t x j) 0 ∧
      HasDerivAt (fun s : ℝ => e t (x + s • Pi.single j 1)) (ge t x j) 0 ∧
      (∀ i, HasDerivAt (fun s : ℝ => u t (x + s • Pi.single j 1) i) (A t x i j) 0) ∧
      (∀ i, HasDerivAt (fun s : ℝ => B t (x + s • Pi.single j 1) i) (C t x i j) 0))
    (hPDE : ∀ t x,
      ρt t x + u t x ⬝ᵥ gρ t x + ρ t x * (A t x).trace = 0 ∧
      et t x + u t x ⬝ᵥ ge t x + (e t x + p t x) * (A t x).trace = 0 ∧
      (∀ i, ρ t x * (ut t x i + (A t x *ᵥ u t x) i) + gp t x i =
        (cartesianCurl (C t x) ⨯₃ B t x) i) ∧
      Bt t x = cartesianCurl (inductionCrossGradient (u t x) (B t x) (A t x) (C t x)))
    (hInductionFlux : ∀ t, ContDiff ℝ 2 (fun y => u t y ⨯₃ B t y))
    (t₀ : ℝ) (hInitial : ∀ x, (C t₀ x).trace = 0)
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hFlow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = u t (X (t, a)))
    (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S)
    (m : Measure (ℝ × ℝ)) (s t : ℝ)
    (hIntegrable : ∀ τ ∈ ({s, t} : Set ℝ), Integrable (ρ τ) ∧
      (∀ i, Integrable (fun x => ρ τ x * u τ x i)) ∧
      Integrable (fun x => idealMHDEnergy (ρ τ x) (e τ x) (u τ x) (B τ x)))
    (K : ℝ)
    (hDecay : ∀ τ ∈ uIcc s t, ∀ x j, 1 ≤ |x j| →
      |ρ τ x * u τ x j| ≤ K / |x j| ^ 3 ∧
      (∀ i, |idealMHDMomentumFlux (ρ τ x) (p τ x) (u τ x) (B τ x) i j| ≤ K / |x j| ^ 3) ∧
      |idealMHDEnergyFlux (ρ τ x) (p τ x) (e τ x) (u τ x) (B τ x) j| ≤ K / |x j| ^ 3) :
    (∫ x, ρ t x) = (∫ x, ρ s x) ∧
    (∀ i : Fin 3, (∫ x, ρ t x * u t x i) = ∫ x, ρ s x * u s x i) ∧
    (∫ x, idealMHDEnergy (ρ t x) (e t x) (u t x) (B t x)) =
      (∫ x, idealMHDEnergy (ρ s x) (e s x) (u s x) (B s x)) ∧
    (∫ z, (materialFluxFrame (B t (X (t, S z)))
      (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det ∂m) =
    ∫ z, (materialFluxFrame (B s (X (s, S z)))
      (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m := by
  sorry

end Coelestis.Plasma
