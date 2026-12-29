import CoelestisStatements.CriticalPhenomena.MerminWagnerRingPressureLimitParent

/-!
# CP-11 · Thermodynamic pressure on periodic Heisenberg rectangles

For a finite set of weighted integer displacements, splitting a uniformly
sourced rectangle changes only bonds whose target moves at a cut. A product
partition and the Gibbs retargeting bound control the two seam costs.
Comparing rectangles at common multiples proves the pressure limit.
-/

set_option autoImplicit false
open Filter Matrix Set
open scoped BigOperators Topology

namespace Coelestis.CriticalPhenomena

/-- The total log partition of the periodic rectangle, extended by zero
if either side length is zero. -/
noncomputable def mwPeriodicRectangleLogPartition {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) (m n : ℕ) : ℝ :=
  if hm : m = 0 then 0 else if hn : n = 0 then 0 else
    letI : NeZero m := ⟨hm⟩
    letI : NeZero n := ⟨hn⟩
    Real.log (mwQuantumPartition
      (mw_finite_range_hermitian q
        (fun (x : ZMod m × ZMod n) a => (x.1 + ((r a).1 : ZMod m), x.2 + ((r a).2 : ZMod n)))
        J (fun _ => 1) b) β)

/-- Seam cost per transverse site for a prescribed coordinate displacement. -/
noncomputable def mwPeriodicRectangleSeamCost {D : Type*} [Fintype D] (q : ℕ)
    (J : D → ℝ) (r : D → ℤ) (β : ℝ) : ℝ :=
  (2 * |β| * mwHigherSpinCasimir q) * ∑ a, |J a| * (2 * (r a).natAbs : ℕ)

/-- The log partition defect from splitting a periodic rectangle is
controlled by the transverse length and the cut-direction exchange range. -/
theorem mw_periodic_rectangle_log_partition_defects {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ)
    (u v w : ℕ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    let L := mwPeriodicRectangleLogPartition q J r β b
    |L (u + v) w - (L u w + L v w)| ≤
      mwPeriodicRectangleSeamCost q J (fun a => (r a).1) β * (w : ℝ) ∧
    |L w (u + v) - (L w u + L w v)| ≤
      mwPeriodicRectangleSeamCost q J (fun a => (r a).2) β * (w : ℝ) := by
  sorry

/-- At fixed uniform field the periodic rectangular pressures have a
common thermodynamic limit, with explicit seam errors in both lengths. -/
theorem mw_periodic_rectangle_pressure_bound {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) :
    ∃ p : ℝ, ∀ m n : ℕ, 0 < m → 0 < n →
      |mwPeriodicRectangleLogPartition q J r β b m n / ((m : ℝ) * (n : ℝ)) - p| ≤
        mwPeriodicRectangleSeamCost q J (fun a => (r a).1) β / (m : ℝ) +
        mwPeriodicRectangleSeamCost q J (fun a => (r a).2) β / (n : ℝ) := by
  sorry

/-- The periodic square-torus pressure exists at each fixed uniform field. -/
theorem mw_periodic_square_pressure_exists {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => mwFiniteRangePressure q
      (fun (x : ZMod (n + 1) × ZMod (n + 1)) a => mwFiniteRangeSquareShift (r a) x)
      J (fun _ => 1) β b) atTop (𝓝 p) := by
  sorry

/-- The thermodynamic pressure of the uniformly sourced finite-range
square torus is differentiable at zero field, with zero derivative. -/
theorem mw_periodic_square_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ P : ℝ → ℝ, (∀ b, Tendsto (fun n : ℕ => mwFiniteRangePressure q
      (fun (x : ZMod (n + 1) × ZMod (n + 1)) a => mwFiniteRangeSquareShift (r a) x)
      J (fun _ => 1) β b) atTop (𝓝 (P b))) ∧ HasDerivAt P 0 0 := by
  sorry

end Coelestis.CriticalPhenomena
