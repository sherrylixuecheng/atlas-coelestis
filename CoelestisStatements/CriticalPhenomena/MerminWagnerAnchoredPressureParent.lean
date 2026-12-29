import CoelestisStatements.CriticalPhenomena.MerminWagnerRectangleVectorParent

/-!
# CP-11 · Anchored alternating sources at arbitrary side lengths

The source is the parity of the integer representatives. Its restriction
to the initial block agrees with the source on that block. Padding a positive
side by at most one site or one strip to reach an even period changes the
pressure by a vanishing seam-and-strip cost. Odd periodic boxes are used
only as reference Hamiltonians.
-/

set_option autoImplicit false
open Filter Set Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace Coelestis.CriticalPhenomena

/-- The anchored alternating source in representatives from zero to the
period minus one. -/
def mwAnchoredRingSign {m : ℕ} (x : ZMod m) : ℝ :=
  if (x.val : ZMod 2) = 0 then 1 else -1

/-- The checkerboard source in the anchored integer representatives of a rectangle. -/
def mwAnchoredRectangleSign {m n : ℕ} (x : ZMod m × ZMod n) : ℝ :=
  if (x.1.val : ZMod 2) + (x.2.val : ZMod 2) = 0 then 1 else -1

/-- A single isotropic spin bond has a uniform Euclidean operator norm bound. -/
theorem mw_open_bond_operator_norm_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (q : ℕ) (x y : V) : ‖mwOpenBoundaryBond q x y‖ ≤ 3 * mwHigherSpinCasimir q := by
  sorry

/-- The fixed anchored alternating pressure on periods of arbitrary parity
agrees with the even-ring pressure and has derivative zero at zero field. -/
theorem mw_anchored_ring_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ F : ℝ → ℝ, HasDerivAt F 0 0 ∧
      ∀ b (L : ℕ → ℕ), Tendsto L atTop atTop →
        Tendsto (fun n => mwFiniteRangePressure q
          (fun (x : ZMod (L n + 1)) a => x + (r a : ZMod (L n + 1)))
          J mwAnchoredRingSign β b) atTop (𝓝 (F b)) := by
  sorry

/-- The fixed anchored checkerboard pressure on rectangles of arbitrary
parities agrees with the even-rectangle pressure along independently
diverging sides and has derivative zero at zero field. -/
theorem mw_anchored_rectangle_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ F : ℝ → ℝ, HasDerivAt F 0 0 ∧
      ∀ b (L W : ℕ → ℕ), Tendsto L atTop atTop → Tendsto W atTop atTop →
        Tendsto (fun n => mwFiniteRangePressure q
          (fun (x : ZMod (L n + 1) × ZMod (W n + 1)) a => mwFiniteRangeRectangleShift (r a) x)
          J mwAnchoredRectangleSign β b) atTop (𝓝 (F b)) := by
  sorry

end Coelestis.CriticalPhenomena
