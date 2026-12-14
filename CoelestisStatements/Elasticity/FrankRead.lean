import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# EA-12 · Frank–Read source: critical stress from line tension (statement)

**Theory.** A dislocation segment pinned at two points a distance `L` apart in its slip plane
(Frank and Read, 1950) bows out under a resolved shear stress `τ`. With a constant line tension
`T`, the glide force `τ b` per unit length is balanced by the line-tension restoring force `T/R`
of a circular arc of radius `R`, so the equilibrium shape is an arc with `R = T/(τ b)`. A circle
through two points a distance `L` apart must have `R ≥ L/2` (equality: the semicircle). Hence
a bowed equilibrium exists iff `τ ≤ τ_c = 2T/(bL)`; above `τ_c` there is no static bowed
equilibrium in this model. Calling this the operating regime requires the separate dynamical
instability and loop-emission analysis listed below. With the line-tension estimate `T ≈ μ b²/2` this gives
`τ_c = μ b / L`. Below `τ_c` the bow height (sagitta) `h = R − √(R² − L²/4)` of the arc grows
strictly with `τ`, reaching `h = L/2` at the semicircle.

**Setting and assumptions.** Assumption-based. The slip plane is `EuclideanSpace ℝ (Fin 2)` with
pins at `(∓L/2, 0)`. The line tension `T` is a given constant independent of orientation and
curvature; the force balance `τ b R = T` on the arc is the model input (it is not derived from the
Peach–Koehler force, EA-11, which is not formalized yet). A configuration is a circle (centre `c`,
radius `R > 0`) through both pins; positivity of `T`, `b`, `L` and `τ` is an explicit hypothesis.
`IsEquilibriumArc` admits both arcs of the circle: for `τ < τ_c` the minor arc is the stable
equilibrium and the major arc of the same circle the unstable one; the sagitta refers to the minor
arc.

**Not covered here.** The dynamic bowing, the inference from no static equilibrium to source
operation, and the instability analysis beyond the static
existence criterion; the wrap-around, annihilation of the opposite segments and regeneration of
the loop that make the source a multiplication mechanism; the orientation dependence of the line
tension (edge vs screw) and the logarithmic factor `ln(R/r₀)` in `T`, which turn `T ≈ μ b²/2` into
an estimate; lattice friction, image forces, cross-slip and interaction with other dislocations.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Elasticity/FrankRead.lean` under the same names.
-/

namespace Coelestis.Elasticity

/-- Left pinning point `(−L/2, 0)` of the source segment in the slip plane. -/
noncomputable def leftPin (L : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[-(L / 2), 0]

/-- Right pinning point `(L/2, 0)` of the source segment in the slip plane. -/
noncomputable def rightPin (L : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[L / 2, 0]

/-- Centre `(0, √(R² − L²/4))` of a circle of radius `R` through both pins (for `R ≥ L/2`). -/
noncomputable def arcCentre (R L : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, Real.sqrt (R ^ 2 - (L / 2) ^ 2)]

/-- Bow height (sagitta) `h = R − √(R² − L²/4)` of the minor circular arc of radius `R` on the
chord of length `L` between the pins. -/
noncomputable def sagitta (R L : ℝ) : ℝ := R - Real.sqrt (R ^ 2 - (L / 2) ^ 2)

/-- Apex `(0, −h)` of the bowed minor arc, a distance `h` (the sagitta) below the chord. -/
noncomputable def bowApex (R L : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[0, -sagitta R L]

/-- Equilibrium radius `R = T/(τ b)` of a dislocation segment with line tension `T` under the
resolved shear stress `τ` (Burgers vector magnitude `b`). -/
noncomputable def bowRadius (T τ b : ℝ) : ℝ := T / (τ * b)

/-- Frank–Read critical stress `τ_c = 2T/(bL)` for a source of length `L`. -/
noncomputable def criticalStress (T b L : ℝ) : ℝ := 2 * T / (b * L)

/-- Standard estimate `T ≈ μ b² / 2` of the dislocation line tension (shear modulus `μ`). -/
noncomputable def lineTensionEstimate (μ b : ℝ) : ℝ := μ * b ^ 2 / 2

/-- An equilibrium bowed configuration of the pinned segment: a circular arc of radius `R > 0` with
centre `c` through both pins, whose line-tension restoring force balances the glide force,
`τ b R = T` (the model input). -/
def IsEquilibriumArc (T τ b L R : ℝ) (c : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < R ∧ dist c (leftPin L) = R ∧ dist c (rightPin L) = R ∧ τ * b * R = T

/-- The pins are a distance `L` apart. -/
theorem dist_leftPin_rightPin {L : ℝ} (hL : 0 ≤ L) : dist (leftPin L) (rightPin L) = L := by
  sorry

/-- The circle of radius `R ≥ L/2` about `arcCentre R L` passes through the left pin. -/
theorem dist_arcCentre_leftPin {R L : ℝ} (hL : 0 ≤ L) (hRL : L / 2 ≤ R) :
    dist (arcCentre R L) (leftPin L) = R := by
  sorry

/-- The circle of radius `R ≥ L/2` about `arcCentre R L` passes through the right pin. -/
theorem dist_arcCentre_rightPin {R L : ℝ} (hL : 0 ≤ L) (hRL : L / 2 ≤ R) :
    dist (arcCentre R L) (rightPin L) = R := by
  sorry

/-- The bow apex `(0, −h)` lies on the same circle, so `h` is the height of the arc above the
chord. -/
theorem dist_arcCentre_bowApex {R L : ℝ} (hR : 0 ≤ R) :
    dist (arcCentre R L) (bowApex R L) = R := by
  sorry

/-- **Chord geometry.** A circle of radius `R` passes through two pins a distance `L` apart iff
`R ≥ L/2` (equality: the semicircle). -/
theorem exists_arc_through_pins_iff {R L : ℝ} (hL : 0 ≤ L) :
    (∃ c : EuclideanSpace ℝ (Fin 2), dist c (leftPin L) = R ∧ dist c (rightPin L) = R) ↔
      L / 2 ≤ R := by
  sorry

/-- **Force balance fixes the radius.** An equilibrium arc has radius `R = T/(τ b)`. -/
theorem isEquilibriumArc_radius {T τ b L R : ℝ} {c : EuclideanSpace ℝ (Fin 2)}
    (hτ : τ ≠ 0) (hb : b ≠ 0) (h : IsEquilibriumArc T τ b L R c) : R = bowRadius T τ b := by
  sorry

/-- `τ ≤ τ_c = 2T/(bL)` iff the equilibrium radius `T/(τ b)` is at least `L/2`. -/
theorem le_criticalStress_iff {T τ b L : ℝ} (hb : 0 < b) (hL : 0 < L) (hτ : 0 < τ) :
    τ ≤ criticalStress T b L ↔ L / 2 ≤ bowRadius T τ b := by
  sorry

/-- **Frank–Read equilibrium criterion.** For positive line tension, Burgers vector, source
length and stress, a bowed equilibrium arc between the pins exists iff `τ ≤ τ_c = 2T/(bL)`. -/
theorem exists_equilibriumArc_iff {T τ b L : ℝ} (hT : 0 < T) (hb : 0 < b) (hL : 0 < L)
    (hτ : 0 < τ) :
    (∃ (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)), IsEquilibriumArc T τ b L R c) ↔
      τ ≤ criticalStress T b L := by
  sorry

/-- **No static bowed equilibrium** (the model's operating-regime criterion) holds iff
`τ > τ_c = 2T/(bL)`. This does not prove dynamical loop emission. -/
theorem frankRead_operates_iff {T τ b L : ℝ} (hT : 0 < T) (hb : 0 < b) (hL : 0 < L)
    (hτ : 0 < τ) :
    (¬ ∃ (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)), IsEquilibriumArc T τ b L R c) ↔
      criticalStress T b L < τ := by
  sorry

/-- **`τ_c = μ b / L`** for the line-tension estimate `T = μ b² / 2`. -/
theorem criticalStress_lineTensionEstimate (μ : ℝ) {b L : ℝ} (hb : b ≠ 0) (hL : L ≠ 0) :
    criticalStress (lineTensionEstimate μ b) b L = μ * b / L := by
  sorry

/-- At the critical stress the equilibrium radius is `L/2`: the semicircle. -/
theorem bowRadius_criticalStress {T b L : ℝ} (hT : 0 < T) (hb : 0 < b) (hL : 0 < L) :
    bowRadius T (criticalStress T b L) b = L / 2 := by
  sorry

/-- The semicircle (`R = L/2`) has bow height `L/2`. -/
theorem sagitta_semicircle (L : ℝ) : sagitta (L / 2) L = L / 2 := by
  sorry

/-- For `R ≥ L/2` the bow height lies between `0` and `L/2`. -/
theorem sagitta_nonneg_le {R L : ℝ} (hRL : L / 2 ≤ R) (hL : 0 ≤ L) :
    0 ≤ sagitta R L ∧ sagitta R L ≤ L / 2 := by
  sorry

/-- The bow height decreases strictly with the radius for `R ≥ L/2`. -/
theorem sagitta_strictAntiOn {L : ℝ} (hL : 0 < L) :
    StrictAntiOn (fun R => sagitta R L) (Set.Ici (L / 2)) := by
  sorry

/-- **The bow grows with the stress.** The equilibrium bow height `h(T/(τ b))` increases strictly
with `τ` on `0 < τ ≤ τ_c`, from the straight line towards the semicircle. -/
theorem sagitta_bowRadius_strictMonoOn {T b L : ℝ} (hT : 0 < T) (hb : 0 < b) (hL : 0 < L) :
    StrictMonoOn (fun τ => sagitta (bowRadius T τ b) L) (Set.Ioc 0 (criticalStress T b L)) := by
  sorry

end Coelestis.Elasticity
