import CoelestisStatements.Plasma.IdealMHDLocalConservation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# PL-06 · Momentum and energy balances on fixed Cartesian boxes

For compressible ideal MHD with permeability one, the local energy
identities give the derivatives of momentum and total energy in a fixed
box as minus their outward surface fluxes. The conservative densities and fluxes are built
from the primitive variables. Their actual component derivatives are tied
to the first jets in the mass, internal-energy, momentum and induction
equations.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Set Matrix Coelestis.ContinuumMechanics
open scoped BigOperators Matrix Topology

local notation "R3" => (Fin 3 → ℝ)

/-- Signed outward flux through the six faces. -/
noncomputable def mhdBoxFlux (a b : R3) (F : R3 → Fin 3 → ℝ) : ℝ :=
  ∑ j, ((∫ y in Icc (a ∘ j.succAbove) (b ∘ j.succAbove), F (j.insertNth (b j) y) j) -
    (∫ y in Icc (a ∘ j.succAbove) (b ∘ j.succAbove), F (j.insertNth (a j) y) j))

/-- Transfer a local conservation law of a scalar density to the integrated
balance, differentiating the density under the volume integral. -/
theorem mhd_box_balance (a b : R3) (hab : a ≤ b) (t : ℝ)
    (q : ℝ → R3 → ℝ) (F : R3 → Fin 3 → ℝ)
    (hq : ContDiff ℝ 1 (Function.uncurry q)) (hF : Differentiable ℝ F)
    (hlocal : ∀ x ∈ Icc a b,
      (fderiv ℝ (fun s => q s x) t) 1 +
        ∑ j, fderiv ℝ F x (Pi.single j 1) j = 0) :
    HasDerivAt (fun s => ∫ x in Icc a b, q s x) (-mhdBoxFlux a b F) t := by
  sorry

/-- Momentum flux in direction `j` for component `i`, including magnetic stress. -/
noncomputable def idealMHDMomentumFlux (ρ p : ℝ) (u B : R3) (i j : Fin 3) : ℝ :=
  ρ * u i * u j - B i * B j + if i = j then p + (B ⬝ᵥ B) / 2 else 0

/-- Conservative momentum and total energy on a fixed box. The hypotheses
on the primitive jets are pointwise and the time slice is arbitrary. -/
theorem ideal_mhd_momentum_energy_box_balance
    (a b : R3) (hab : a ≤ b) (t : ℝ)
    (ρ p e : ℝ → R3 → ℝ) (u B : ℝ → R3 → R3)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hp : ContDiff ℝ 1 (Function.uncurry p))
    (he : ContDiff ℝ 1 (Function.uncurry e))
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hB : ContDiff ℝ 1 (Function.uncurry B))
    (ρt et : R3 → ℝ) (ut Bt : R3 → R3)
    (gρ gp ge : R3 → R3) (A C : R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hTime : ∀ x ∈ Icc a b,
      HasDerivAt (fun s => ρ s x) (ρt x) t ∧
      HasDerivAt (fun s => e s x) (et x) t ∧
      (∀ j, HasDerivAt (fun s => u s x j) (ut x j) t) ∧
      (∀ j, HasDerivAt (fun s => B s x j) (Bt x j) t))
    (hSpace : ∀ x ∈ Icc a b, ∀ j : Fin 3,
      HasDerivAt (fun s : ℝ => ρ t (x + s • Pi.single j 1)) (gρ x j) 0 ∧
      HasDerivAt (fun s : ℝ => p t (x + s • Pi.single j 1)) (gp x j) 0 ∧
      HasDerivAt (fun s : ℝ => e t (x + s • Pi.single j 1)) (ge x j) 0 ∧
      (∀ i, HasDerivAt (fun s : ℝ => u t (x + s • Pi.single j 1) i) (A x i j) 0) ∧
      (∀ i, HasDerivAt (fun s : ℝ => B t (x + s • Pi.single j 1) i) (C x i j) 0))
    (hPDE : ∀ x ∈ Icc a b,
      ρt x + u t x ⬝ᵥ gρ x + ρ t x * (A x).trace = 0 ∧
      et x + u t x ⬝ᵥ ge x + (e t x + p t x) * (A x).trace = 0 ∧
      (C x).trace = 0 ∧
      (∀ i, ρ t x * (ut x i + (A x *ᵥ u t x) i) + gp x i =
        (cartesianCurl (C x) ⨯₃ B t x) i) ∧
      Bt x = cartesianCurl (inductionCrossGradient (u t x) (B t x) (A x) (C x))) :
    (∀ i : Fin 3, HasDerivAt (fun s => ∫ x in Icc a b, ρ s x * u s x i)
      (-mhdBoxFlux a b (fun x j => idealMHDMomentumFlux (ρ t x) (p t x) (u t x) (B t x) i j)) t) ∧
    HasDerivAt (fun s => ∫ x in Icc a b, idealMHDEnergy (ρ s x) (e s x) (u s x) (B s x))
      (-mhdBoxFlux a b (fun x j => idealMHDEnergyFlux (ρ t x) (p t x) (e t x) (u t x) (B t x) j)) t := by
  sorry

end Coelestis.Plasma
