import CoelestisStatements.Intermolecular.HamakerPlates
import CoelestisStatements.Electrochemistry.PlanarPBProfile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# PS-09 · DLVO theory of colloid stability: plate–plate interaction potential (statement)

**Theory.** In the theory of Derjaguin and Landau (1941) and Verwey and Overbeek (1948), the
interaction energy between two charged colloidal surfaces in an electrolyte is the sum of a van der
Waals attraction and a screened electrostatic (electrical double-layer) repulsion. For two parallel
flat plates at separation `D`, per unit area,

  `V(D) = −A/(12πD²) + Z e^{−κD}`,

with `A > 0` the Hamaker constant, `κ > 0` the inverse Debye screening length and `Z > 0` the
double-layer prefactor (in the weak-overlap approximation `Z` is set by the surface potentials and
the electrolyte). The shape of `V` decides colloid stability: a positive maximum (energy barrier)
keeps particles apart, its disappearance means rapid coagulation. The *critical coagulation*
condition is that the barrier height is exactly zero, i.e. `V = 0` and `V' = 0` at the same `D`:

* `A/(12πD²) = Z e^{−κD}` and `A/(6πD³) = κ Z e^{−κD}`; dividing gives `κD = 2`;
* substituting `D = 2/κ` gives `Z = Z_c = A κ² e² / (48π)` (here `e = exp 1`).

This is the relation behind the Schulze–Hardy rule; the row's formula `Z = A κ² e²/(48π)` was
checked and is correct.

**Setting.** `V` is the real function `dlvoPotential A Z κ` of `D`, defined for all real `D` (it is
only physical for `D > 0`; at `D = 0` Lean's `x / 0 = 0` convention applies and is never used).
Derivatives are Mathlib's `HasDerivAt` / `deriv`. The statements are:

* `dlvoPotential_hasDerivAt`: `V'(D) = A/(6πD³) − κZ e^{−κD}` for `D ≠ 0`.
* `dlvoPotential_tendsto_atBot_zero`: `V(D) → −∞` as `D → 0⁺` (primary minimum, `A > 0`).
* `dlvoPotential_neg_of_large`: there is `D₀ > 0` with `V(D) < 0` for all `D ≥ D₀` (attraction wins
  at long range: the secondary-minimum region).
* `dlvoPotential_tendsto_zero_atTop`: `V(D) → 0` as `D → ∞`.
* `dlvo_critical_iff`: for `D > 0`, `V(D) = 0 ∧ V'(D) = 0 ↔ κD = 2 ∧ Z = Z_c`.
* `dlvo_exists_critical_iff`: such a double zero exists at some `D > 0` iff `Z = Z_c`.
* `dlvo_barrier_of_gt`: `Z > Z_c` gives `V(D) > 0` at some `D > 0` (a positive barrier).
* `dlvo_noBarrier_of_lt`: `0 < Z < Z_c` gives `V(D) < 0` for every `D > 0` (no barrier).
* `dlvo_critical_nonpos`: at `Z = Z_c`, `V ≤ 0` on `D > 0` with `V(2/κ) = 0`.

**Origin of the two terms (PS-09.10–PS-09.13, appended section below).** In PS-09.1–PS-09.9 the
two functional forms are inputs. The appended section derives them: the Hamaker `−A/(12πD²)` law
with `A = π² C₆ ρ₁ ρ₂` is the IM-03 London sheet energy integrated over two half-spaces (IM-15),
and `Z e^{−κD}` with `Z = 64 n k_B T g²/κ` is the weak-overlap energy built on the far field
`4 g e^{−κx}` of the exact EC-24 Gouy–Chapman profile, whose distance from the profile is bounded.

**Not covered here.** The superposition and linearization steps of the weak-overlap approximation
are modelling steps taken as a definition (no error bound for the two-plate Poisson–Boltzmann
problem); the nonretarded Lifshitz route to `A`. The Debye length itself is not computed here (`κ` is a free positive
parameter; stoodfast-lean's `Stoodfast.Chemistry.DebyeHuckel.kappa` gives it for an electrolyte).
Sphere–sphere (Derjaguin approximation) geometry, retardation, Born repulsion, constant-charge
versus constant-potential boundary conditions, the explicit Schulze–Hardy `z⁻⁶` scaling, the
location and depth of the secondary minimum, and coagulation kinetics (Fuchs stability ratio) are
not covered.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SoftMatter/DLVO.lean` under the same names, and `lake comparator`
checks that they prove exactly these statements. Catalogue id PS-09 (propositions
PS-09.1–PS-09.13).
-/

namespace Coelestis.SoftMatter

open Real Filter Topology

/-- The DLVO plate–plate interaction energy per unit area at separation `D`:
`V(D) = −A/(12πD²) + Z e^{−κD}` (Hamaker constant `A`, double-layer prefactor `Z`, inverse Debye
length `κ`). -/
noncomputable def dlvoPotential (A Z κ D : ℝ) : ℝ :=
  -A / (12 * π * D ^ 2) + Z * exp (-(κ * D))

/-- The critical double-layer prefactor `Z_c = A κ² e² / (48π)` at which the barrier height is
exactly zero (critical coagulation). -/
noncomputable def dlvoCriticalZ (A κ : ℝ) : ℝ :=
  A * κ ^ 2 * exp 2 / (48 * π)

/-- PS-09.1: the derivative `V'(D) = A/(6πD³) − κ Z e^{−κD}` for `D ≠ 0`. -/
theorem dlvoPotential_hasDerivAt (A Z κ : ℝ) {D : ℝ} (hD : D ≠ 0) :
    HasDerivAt (dlvoPotential A Z κ) (A / (6 * π * D ^ 3) - κ * Z * exp (-(κ * D))) D := by
  sorry

/-- PS-09.2: `V(D) → −∞` as `D → 0⁺` (van der Waals attraction dominates at contact). -/
theorem dlvoPotential_tendsto_atBot_zero {A : ℝ} (Z κ : ℝ) (hA : 0 < A) :
    Tendsto (dlvoPotential A Z κ) (𝓝[>] 0) atBot := by
  sorry

/-- PS-09.3: `V(D) < 0` for all sufficiently large `D` (attraction wins at long range, the region
of the secondary minimum). -/
theorem dlvoPotential_neg_of_large {A κ : ℝ} (Z : ℝ) (hA : 0 < A) (hκ : 0 < κ) :
    ∃ D₀ > 0, ∀ D ≥ D₀, dlvoPotential A Z κ D < 0 := by
  sorry

/-- PS-09.4: `V(D) → 0` as `D → ∞`. -/
theorem dlvoPotential_tendsto_zero_atTop (A Z : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (dlvoPotential A Z κ) atTop (𝓝 0) := by
  sorry

/-- PS-09.5: critical coagulation condition. At a separation `D > 0`, `V(D) = 0` and `V'(D) = 0`
hold together if and only if `κD = 2` and `Z = Z_c = A κ² e²/(48π)`. -/
theorem dlvo_critical_iff {A Z κ D : ℝ} (hA : 0 < A) (hκ : 0 < κ) (hD : 0 < D) :
    (dlvoPotential A Z κ D = 0 ∧ deriv (dlvoPotential A Z κ) D = 0) ↔
      (κ * D = 2 ∧ Z = dlvoCriticalZ A κ) := by
  sorry

/-- PS-09.6: the potential has a double zero (`V = V' = 0` at some `D > 0`) exactly when
`Z = Z_c`. -/
theorem dlvo_exists_critical_iff {A Z κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) :
    (∃ D > 0, dlvoPotential A Z κ D = 0 ∧ deriv (dlvoPotential A Z κ) D = 0) ↔
      Z = dlvoCriticalZ A κ := by
  sorry

/-- PS-09.7: above the critical prefactor (`Z > Z_c`) there is a positive energy barrier. -/
theorem dlvo_barrier_of_gt {A Z κ : ℝ} (hκ : 0 < κ) (hZ : dlvoCriticalZ A κ < Z) :
    ∃ D > 0, 0 < dlvoPotential A Z κ D := by
  sorry

/-- PS-09.8: below the critical prefactor (`Z < Z_c`) there is no barrier: `V(D) < 0` for every
`D > 0` (rapid coagulation). -/
theorem dlvo_noBarrier_of_lt {A Z κ : ℝ} (hA : 0 < A) (hZ : 0 < Z) (hκ : 0 < κ)
    (hZc : Z < dlvoCriticalZ A κ) :
    ∀ D > 0, dlvoPotential A Z κ D < 0 := by
  sorry

/-- PS-09.9: at the critical prefactor (`Z = Z_c`) the potential is `≤ 0` for every `D > 0`, and
its maximum `0` is attained at `D = 2/κ`. -/
theorem dlvo_critical_nonpos {A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) :
    (∀ D > 0, dlvoPotential A (dlvoCriticalZ A κ) κ D ≤ 0) ∧
      dlvoPotential A (dlvoCriticalZ A κ) κ (2 / κ) = 0 := by
  sorry

-- ==== appended: R-PS09 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
### PS-09.10–PS-09.13 · Both DLVO terms from IM-03 (via IM-15) and EC-08 (via EC-24)

**Van der Waals term.** `Coelestis.Intermolecular.halfSpaceEnergyPerArea C6 ρ₁ ρ₂ D` is the energy
per area of two half-spaces obtained by integrating the IM-03 London sheet energies
(`QM.Dispersion.sheetEnergyPerArea`) over both depths (IM-15). For `D > 0` it equals the DLVO
attraction `−A/(12πD²)` with `A = hamakerConstant C6 ρ₁ ρ₂ = π² C₆ ρ₁ ρ₂`.

**Double-layer term.** EC-24 (`Coelestis.Electrochemistry.planarPBPotential κ g`) is the exact
dimensionless Gouy–Chapman profile `ψ(x) = 2 log((1 + q)/(1 − q))`, `q = g e^{−κx}`, of a single
wall in a symmetric electrolyte, with wall parameter `g = tanh(ψ₀/4)`, `|g| < 1`. Its far field is
`ψ_far(x) = 4 g e^{−κx}`, with the explicit error `|ψ − ψ_far| ≤ 4g² e^{−2κx}/(1 − |g|)` for
`x ≥ 0` (PS-09.10). The weak-overlap approximation is a modelling step and is taken as the
definition `weakOverlapEnergy`: at separation `s` the midplane potential is the superposition
`ψ_m = 2 ψ_far(s/2)` of the two far fields, the excess osmotic pressure is its linearization
`n k_B T ψ_m²` (of `2 n k_B T (cosh ψ_m − 1)`), and the energy per area is `∫_D^∞` of that pressure.
`nkT` is `n k_B T`, with `n` the bulk number density of each ion species; `ψ` is
`z e φ/(k_B T)`. The integral is `Z e^{−κD}` with `Z = 64 n k_B T g²/κ` (PS-09.12).

**DLVO.** Hence the PS-09 potential with `A` and `Z` given by these two constructions is the sum of
the two energies (PS-09.13). Not covered: the superposition and linearization steps themselves (no
error bound for the exact two-plate Poisson–Boltzmann problem), constant-charge boundary
conditions, and nonretarded-versus-retarded corrections.
-/

open MeasureTheory Set

/-- Gouy–Chapman far field `ψ_far(x) = 4 g e^{−κx}` of the EC-24 profile with wall parameter `g`. -/
noncomputable def gouyChapmanFarField (κ g x : ℝ) : ℝ :=
  4 * g * exp (-(κ * x))

/-- Weak-overlap double-layer energy per area at separation `D`: superposed midplane potential
`2 ψ_far(s/2)`, linearized osmotic pressure `nkT · (2 ψ_far(s/2))²`, integrated over `s ∈ (D, ∞)`. -/
noncomputable def weakOverlapEnergy (nkT κ g D : ℝ) : ℝ :=
  ∫ s in Ioi D, nkT * (2 * gouyChapmanFarField κ g (s / 2)) ^ 2

/-- Weak-overlap double-layer prefactor `Z = 64 n k_B T g² / κ`. -/
noncomputable def weakOverlapPrefactor (nkT κ g : ℝ) : ℝ :=
  64 * nkT * g ^ 2 / κ

/-- PS-09.10: the EC-24 Gouy–Chapman profile approaches its far field `4 g e^{−κx}` with error at
most `4 g² e^{−2κx}/(1 − |g|)` for `x ≥ 0`. -/
theorem planarPB_farField_bound {κ g x : ℝ} (hκ : 0 < κ) (hg : |g| < 1) (hx : 0 ≤ x) :
    |Coelestis.Electrochemistry.planarPBPotential κ g x - gouyChapmanFarField κ g x| ≤
      4 * g ^ 2 * exp (-(2 * κ * x)) / (1 - |g|) := by
  sorry

/-- PS-09.11: the far-field amplitude of the EC-24 profile is `4g`:
`e^{κx} ψ(x) → 4 g` as `x → ∞`. -/
theorem planarPB_farField_amplitude {κ g : ℝ} (hκ : 0 < κ) (hg : |g| < 1) :
    Tendsto (fun x => exp (κ * x) * Coelestis.Electrochemistry.planarPBPotential κ g x) atTop
      (𝓝 (4 * g)) := by
  sorry

/-- PS-09.12: the weak-overlap double-layer energy is `Z e^{−κD}` with `Z = 64 n k_B T g²/κ`. -/
theorem weakOverlapEnergy_eq (nkT g D : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    weakOverlapEnergy nkT κ g D = weakOverlapPrefactor nkT κ g * exp (-(κ * D)) := by
  sorry

/-- PS-09.13: for `D > 0` the DLVO plate–plate potential with Hamaker constant
`A = π² C₆ ρ₁ ρ₂` and prefactor `Z = 64 n k_B T g²/κ` is the IM-03 half-space London energy plus
the weak-overlap double-layer energy built on the EC-24 far field. -/
theorem dlvoPotential_eq_halfSpace_add_weakOverlap (C6 ρ₁ ρ₂ nkT g : ℝ) {κ D : ℝ} (hκ : 0 < κ)
    (hD : 0 < D) :
    dlvoPotential (Coelestis.Intermolecular.hamakerConstant C6 ρ₁ ρ₂)
        (weakOverlapPrefactor nkT κ g) κ D =
      Coelestis.Intermolecular.halfSpaceEnergyPerArea C6 ρ₁ ρ₂ D + weakOverlapEnergy nkT κ g D := by
  sorry

end Coelestis.SoftMatter
