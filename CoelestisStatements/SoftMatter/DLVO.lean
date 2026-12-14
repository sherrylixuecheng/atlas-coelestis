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

**Not covered here.** The functional forms of both terms are model inputs, not derived: the
Hamaker `−A/(12πD²)` law (pairwise summation of London `C₆/r⁶` forces over two half-spaces,
IM-03, or the nonretarded Lifshitz theory) and the exponential double-layer repulsion (linearized
Poisson–Boltzmann / weak overlap, EC-08) with its prefactor `Z` in terms of surface potential and
salt concentration. The Debye length itself is not computed here (`κ` is a free positive
parameter; stoodfast-lean's `Stoodfast.Chemistry.DebyeHuckel.kappa` gives it for an electrolyte).
Sphere–sphere (Derjaguin approximation) geometry, retardation, Born repulsion, constant-charge
versus constant-potential boundary conditions, the explicit Schulze–Hardy `z⁻⁶` scaling, the
location and depth of the secondary minimum, and coagulation kinetics (Fuchs stability ratio) are
not covered.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SoftMatter/DLVO.lean` under the same names, and `lake comparator`
checks that they prove exactly these statements. Catalogue id PS-09 (propositions
PS-09.1–PS-09.9).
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

end Coelestis.SoftMatter
