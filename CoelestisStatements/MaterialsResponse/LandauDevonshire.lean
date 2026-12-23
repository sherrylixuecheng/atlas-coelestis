import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import CoelestisShared.RealElementary

/-!
# MR-31 · Landau–Devonshire ferroelectric susceptibility (statement)

**Theory.** Landau–Devonshire theory of a uniaxial ferroelectric. The free-energy density of a
polarization `P` in an applied field `E` at temperature `T` is

`F(P) = a(T − T₀)P²/2 + bP⁴/4 + cP⁶/6 − EP`,

with Curie–Weiss temperature `T₀` and `a > 0`. Equilibrium states are global minimizers of `F`;
stationarity gives the equation of state `E = a(T − T₀)P + bP³ + cP⁵`, and the inverse dielectric
susceptibility at an equilibrium `P` is `χ⁻¹ = dE/dP = a(T − T₀) + 3bP² + 5cP⁴`.

* **Susceptibility.** Every global minimizer satisfies the equation of state. If `P_eq(E)` is a
  branch of global minimizers that is continuous at `E = 0` and `χ⁻¹(P_eq(0)) ≠ 0`, then
  `dP_eq/dE (0) = χ⁻¹(P_eq(0))⁻¹`: the susceptibility is the reciprocal of `F''`.
* **Second-order transition** (`c = 0`, `b > 0`). In zero field, `P = 0` is the only equilibrium
  for `T ≥ T₀`; for `T < T₀` the equilibria are exactly `±P_s`, `P_s = √(a(T₀ − T)/b)`. The inverse
  susceptibility is `a(T − T₀)` above `T₀` (Curie–Weiss law) and `2a(T₀ − T)` below, so at equal
  distance `ΔT` from `T₀` the inverse susceptibility below is twice the one above. Below `T₀`,
  global equilibrium branches on the positive and negative field half-lines start at `+P_s`
  and `−P_s` and have the same one-sided zero-field susceptibility.
* **First-order transition** (`b < 0`, `c > 0`). With `T_c = T₀ + 3b²/(16ac)`: above `T_c` the only
  equilibrium is `P = 0`; at `T_c` the equilibria are `0` and `±√(−3b/(4c))`, with equal free
  energy; below `T_c` every equilibrium has `P² > −3b/(4c)`. Hence no choice of equilibrium polarization
  is continuous at `T_c` (a jump of `√(−3b/(4c))`). At `T_c` the paraelectric inverse
  susceptibility is `3b²/(16c) > 0`, and the ferroelectric one is four times larger.

**Setting.** Scalar order parameter (one polarization component, field along it), real
coefficients, finite-dimensional (`P ∈ ℝ`). `a > 0` and the signs of `b`, `c` are explicit
hypotheses; `T` and `T₀` are any real numbers (the linear temperature dependence of the quadratic
coefficient is the Landau–Devonshire assumption, built into the definition). The zero-field free
energies are, after rescaling the coefficients, the quartic and sextic Landau expansions of PT-07
and PT-16; the proofs reuse those results.

**Not covered.** Multi-component polarization and anisotropy (tetragonal/rhombohedral phases of
perovskites); elastic coupling and electrostriction; depolarizing fields and domains; metastability,
thermal hysteresis and the superheating/supercooling limits of the first-order transition; the
latent heat; fluctuations beyond mean field; the derivation of the coefficients from a microscopic
model. The two-sided inverse-branch result assumes continuity at zero field. The quartic result
below `T₀` constructs separate branches on the two field half-lines.

Catalogue id MR-31. This file is a statement only: the proofs are `sorry` and it is never part of
the default build.
-/

namespace Coelestis.MaterialsResponse

open Real Set Filter Topology

/-- Landau–Devonshire free-energy density `a(T − T₀)P²/2 + bP⁴/4 + cP⁶/6 − EP`. -/
noncomputable def landauDevonshireFreeEnergy (a T₀ b c E T P : ℝ) : ℝ :=
  a * (T - T₀) * P ^ 2 / 2 + b * P ^ 4 / 4 + c * P ^ 6 / 6 - E * P

/-- Equation of state: the field `E = a(T − T₀)P + bP³ + cP⁵` in which `P` is stationary. -/
noncomputable def landauDevonshireField (a T₀ b c T P : ℝ) : ℝ :=
  a * (T - T₀) * P + b * P ^ 3 + c * P ^ 5

/-- Inverse susceptibility `χ⁻¹ = dE/dP = a(T − T₀) + 3bP² + 5cP⁴`. -/
noncomputable def landauDevonshireInvSusceptibility (a T₀ b c T P : ℝ) : ℝ :=
  a * (T - T₀) + 3 * b * P ^ 2 + 5 * c * P ^ 4

/-- First-order transition temperature `T_c = T₀ + 3b²/(16ac)`. -/
noncomputable def landauDevonshireTc (a T₀ b c : ℝ) : ℝ :=
  T₀ + 3 * b ^ 2 / (16 * a * c)

/-! ### Equation of state and susceptibility -/

/-- `∂F/∂P = E(P) − E`. -/
theorem hasDerivAt_landauDevonshireFreeEnergy (a T₀ b c E T P : ℝ) :
    HasDerivAt (landauDevonshireFreeEnergy a T₀ b c E T)
      (landauDevonshireField a T₀ b c T P - E) P := by
  sorry

/-- `dE/dP = χ⁻¹`. -/
theorem hasDerivAt_landauDevonshireField (a T₀ b c T P : ℝ) :
    HasDerivAt (landauDevonshireField a T₀ b c T)
      (landauDevonshireInvSusceptibility a T₀ b c T P) P := by
  sorry

/-- **Equation of state.** Every global minimizer of `F` in the field `E` satisfies
`a(T − T₀)P + bP³ + cP⁵ = E`. -/
theorem landauDevonshireField_eq_of_isMinOn {a T₀ b c E T P : ℝ}
    (hmin : IsMinOn (landauDevonshireFreeEnergy a T₀ b c E T) univ P) :
    landauDevonshireField a T₀ b c T P = E := by
  sorry

/-- **Susceptibility.** For a branch `P_eq(E)` of global minimizers, continuous at `E = 0`, with
`χ⁻¹(P_eq(0)) ≠ 0`, the zero-field susceptibility `dP_eq/dE` is `χ⁻¹(P_eq(0))⁻¹`. -/
theorem hasDerivAt_equilibriumPolarization {a T₀ b c T : ℝ} {Peq : ℝ → ℝ}
    (hmin : ∀ E, IsMinOn (landauDevonshireFreeEnergy a T₀ b c E T) univ (Peq E))
    (hcont : ContinuousAt Peq 0)
    (hstable : landauDevonshireInvSusceptibility a T₀ b c T (Peq 0) ≠ 0) :
    HasDerivAt Peq (landauDevonshireInvSusceptibility a T₀ b c T (Peq 0))⁻¹ 0 := by
  sorry

/-! ### Second-order transition, `c = 0`, `b > 0` -/

/-- **Paraelectric phase.** For `a, b > 0`, `c = 0` and `T ≥ T₀`, the only zero-field equilibrium
is `P = 0`. -/
theorem landauDevonshire_isMinOn_iff_of_ge {a T₀ b T P : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hT : T₀ ≤ T) :
    IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 0 T) univ P ↔ P = 0 := by
  sorry

/-- **Spontaneous polarization.** For `a, b > 0`, `c = 0` and `T < T₀`, the zero-field equilibria
are exactly `P = ±√(a(T₀ − T)/b)`. -/
theorem landauDevonshire_isMinOn_iff_of_lt {a T₀ b T P : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hT : T < T₀) :
    IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 0 T) univ P ↔
      P = √(a * (T₀ - T) / b) ∨ P = -√(a * (T₀ - T) / b) := by
  sorry

/-- Inverse susceptibility of the paraelectric state `P = 0`: `a(T − T₀)`. -/
theorem landauDevonshireInvSusceptibility_zero (a T₀ b c T : ℝ) :
    landauDevonshireInvSusceptibility a T₀ b c T 0 = a * (T - T₀) := by
  sorry

/-- **Inverse susceptibility below `T₀`.** At every zero-field equilibrium with `T < T₀`
(`c = 0`, `a, b > 0`), `χ⁻¹ = 2a(T₀ − T)`. -/
theorem landauDevonshire_invSusceptibility_of_isMinOn_lt {a T₀ b T P : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hT : T < T₀)
    (hmin : IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 0 T) univ P) :
    landauDevonshireInvSusceptibility a T₀ b 0 T P = 2 * a * (T₀ - T) := by
  sorry

/-- **Factor-2 ratio.** For `ΔT > 0`, the inverse susceptibility of any zero-field equilibrium at
`T₀ − ΔT` is twice that of any zero-field equilibrium at `T₀ + ΔT` (`c = 0`, `a, b > 0`). -/
theorem landauDevonshire_invSusceptibility_ratio {a T₀ b ΔT P Q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hΔT : 0 < ΔT)
    (hP : IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 0 (T₀ - ΔT)) univ P)
    (hQ : IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 0 (T₀ + ΔT)) univ Q) :
    landauDevonshireInvSusceptibility a T₀ b 0 (T₀ - ΔT) P =
      2 * landauDevonshireInvSusceptibility a T₀ b 0 (T₀ + ΔT) Q := by
  sorry

/-- **Curie–Weiss law.** For `T > T₀` (`c = 0`, `a, b > 0`), every equilibrium branch `P_eq(E)`
continuous at `E = 0` has zero-field susceptibility `χ = 1/(a(T − T₀))`. -/
theorem curieWeiss_landauDevonshire {a T₀ b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : T₀ < T)
    {Peq : ℝ → ℝ} (hmin : ∀ E, IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 E T) univ (Peq E))
    (hcont : ContinuousAt Peq 0) :
    HasDerivAt Peq (a * (T - T₀))⁻¹ 0 := by
  sorry

/-- **(MR-31.19) No continuous global quartic selection below the transition.** At fixed
`T < T₀` with `a, b > 0` and `c = 0`, every selection of global minimizers is discontinuous
at zero field. A nonzero field fixes the allowed sign of the polarization, while neither
of the two zero-field minimizers vanishes. -/
theorem no_continuous_global_quartic_selection {a T₀ b T : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hT : T < T₀) (P : ℝ → ℝ)
    (hmin : ∀ E, IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 E T) univ (P E)) :
    ¬ ContinuousAt P 0 := by
  sorry

/-- **One-sided susceptibility below `T₀`.** For `T < T₀` (`c = 0`, `a, b > 0`), there
are global equilibrium branches on the nonnegative and nonpositive field half-lines. They
start at the positive and negative spontaneous polarizations, respectively, and both have
one-sided zero-field susceptibility `χ = 1/(2a(T₀ − T))`. -/
theorem susceptibility_landauDevonshire_below {a T₀ b T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hT : T < T₀) :
    ∃ Pplus Pminus : ℝ → ℝ,
      Pplus 0 = √(a * (T₀ - T) / b) ∧
      Pminus 0 = -√(a * (T₀ - T) / b) ∧
      (∀ E, 0 ≤ E → IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 E T) univ (Pplus E)) ∧
      (∀ E, E ≤ 0 → IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 E T) univ (Pminus E)) ∧
      HasDerivWithinAt Pplus (2 * a * (T₀ - T))⁻¹ (Ici 0) 0 ∧
      HasDerivWithinAt Pminus (2 * a * (T₀ - T))⁻¹ (Iic 0) 0 := by
  sorry

/-! ### First-order transition, `b < 0`, `c > 0` -/

/-- **Above `T_c`.** For `a, c > 0` and `T > T₀ + 3b²/(16ac)`, the only zero-field equilibrium is
`P = 0`. -/
theorem landauDevonshire_firstOrder_isMinOn_iff_of_gt {a T₀ b c T P : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hT : landauDevonshireTc a T₀ b c < T) :
    IsMinOn (landauDevonshireFreeEnergy a T₀ b c 0 T) univ P ↔ P = 0 := by
  sorry

/-- **Coexistence at `T_c`.** For `a > 0`, `b < 0`, `c > 0`, the zero-field equilibria at
`T_c = T₀ + 3b²/(16ac)` are exactly `P = 0` and `P = ±√(−3b/(4c))`. -/
theorem landauDevonshire_firstOrder_isMinOn_iff_at_Tc {a T₀ b c P : ℝ} (ha : 0 < a)
    (hb : b < 0) (hc : 0 < c) :
    IsMinOn (landauDevonshireFreeEnergy a T₀ b c 0 (landauDevonshireTc a T₀ b c)) univ P ↔
      P = 0 ∨ P = √(-3 * b / (4 * c)) ∨ P = -√(-3 * b / (4 * c)) := by
  sorry

/-- **Jump at `T_c`.** The ferroelectric state `√(−3b/(4c))` at `T_c` is nonzero and has the same
free energy as the paraelectric state `P = 0`. -/
theorem landauDevonshire_firstOrder_jump {a T₀ b c : ℝ} (ha : 0 < a) (hb : b < 0) (hc : 0 < c) :
    0 < √(-3 * b / (4 * c)) ∧
      landauDevonshireFreeEnergy a T₀ b c 0 (landauDevonshireTc a T₀ b c) (√(-3 * b / (4 * c))) =
        landauDevonshireFreeEnergy a T₀ b c 0 (landauDevonshireTc a T₀ b c) 0 := by
  sorry

/-- **Below `T_c`.** For `a > 0`, `b < 0`, `c > 0` and `T < T_c`, every zero-field equilibrium
satisfies `P² > −3b/(4c)`. -/
theorem landauDevonshire_firstOrder_sq_gt_of_lt {a T₀ b c T P : ℝ} (ha : 0 < a) (hb : b < 0)
    (hc : 0 < c) (hT : T < landauDevonshireTc a T₀ b c)
    (hmin : IsMinOn (landauDevonshireFreeEnergy a T₀ b c 0 T) univ P) :
    -3 * b / (4 * c) < P ^ 2 := by
  sorry

/-- **First-order transition.** For `a > 0`, `b < 0`, `c > 0`, no choice `P*(T)` of zero-field
equilibria is continuous at `T_c = T₀ + 3b²/(16ac)`. -/
theorem not_continuousAt_landauDevonshire_polarization {a T₀ b c : ℝ} (ha : 0 < a) (hb : b < 0)
    (hc : 0 < c) (Pstar : ℝ → ℝ)
    (hmin : ∀ T, IsMinOn (landauDevonshireFreeEnergy a T₀ b c 0 T) univ (Pstar T)) :
    ¬ ContinuousAt Pstar (landauDevonshireTc a T₀ b c) := by
  sorry

/-- **Paraelectric susceptibility at `T_c`.** `χ⁻¹(P = 0)` at `T_c` is `3b²/(16c)`. -/
theorem landauDevonshire_invSusceptibility_zero_at_Tc {a T₀ b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    landauDevonshireInvSusceptibility a T₀ b c (landauDevonshireTc a T₀ b c) 0 =
      3 * b ^ 2 / (16 * c) := by
  sorry

/-- **Ferroelectric susceptibility at `T_c`.** At `T_c` the inverse susceptibility of the
ferroelectric state `√(−3b/(4c))` is four times that of the paraelectric state. -/
theorem landauDevonshire_firstOrder_invSusceptibility_ratio_at_Tc {a T₀ b c : ℝ} (ha : 0 < a)
    (hb : b < 0) (hc : 0 < c) :
    landauDevonshireInvSusceptibility a T₀ b c (landauDevonshireTc a T₀ b c)
        (√(-3 * b / (4 * c))) =
      4 * landauDevonshireInvSusceptibility a T₀ b c (landauDevonshireTc a T₀ b c) 0 := by
  sorry

end Coelestis.MaterialsResponse
