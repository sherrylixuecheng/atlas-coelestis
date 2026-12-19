import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# TH-27 · Differential Kirchhoff law

For a finite set of species at fixed pressure, reaction enthalpy is the signed
stoichiometric sum of species enthalpies. Each molar heat capacity is the
temperature derivative of its species enthalpy. Differentiating the finite sum
gives the reaction heat-capacity change, without any temperature-profile ansatz.
Phase transitions and temperature-dependent reaction coefficients are excluded.
-/

namespace Coelestis.Thermodynamics

/-- Differential Kirchhoff law for fixed stoichiometry and arbitrary species heat capacities. -/
theorem kirchhoff_reaction_hasDerivAt {ι : Type*} [Fintype ι]
    (ν : ι → ℤ) (H : ι → ℝ → ℝ) (Cp : ι → ℝ) (T : ℝ)
    (hSpecies : ∀ i, HasDerivAt (H i) (Cp i) T) :
    HasDerivAt (fun t => ∑ i, (ν i : ℝ) * H i t) (∑ i, (ν i : ℝ) * Cp i) T := by
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hSpecies i).const_mul (ν i : ℝ))

end Coelestis.Thermodynamics
