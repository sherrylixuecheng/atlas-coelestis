import CoelestisStatements.CriticalPhenomena.MerminWagnerSquarePressureLimitParent

/-!
# CP-11 · Thermodynamic pressure in a fixed staggered field

Even cuts preserve the checkerboard source under embedding of each fragment.
The disconnected Gibbs partition factors with the restricted profiles.
The uniform exchange seam costs then give the pressure limits on the
even ring and square torus. The previous signed infrared bounds give
zero derivative at zero field at positive inverse temperature.
-/

set_option autoImplicit false
open Filter Matrix Set
open scoped BigOperators ComplexConjugate Kronecker Topology

namespace Coelestis.CriticalPhenomena

/-- A disjoint finite Heisenberg system has the product partition using
the restrictions of its longitudinal profile on the two components. -/
theorem mw_signed_split_partition {V W S : Type} {D : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype S] [DecidableEq S] [Fintype D]
    (e : V ⊕ W ≃ S) (q : ℕ) (s : V → D → V) (t : W → D → W) (J : D → ℝ)
    (σ : S → ℝ) (β b : ℝ) :
    mwQuantumPartition (mw_finite_range_hermitian q (mwSplitRingShift e s t) J σ b) β =
      mwQuantumPartition (mw_finite_range_hermitian q s J (fun x => σ (e (Sum.inl x))) b) β *
      mwQuantumPartition (mw_finite_range_hermitian q t J (fun y => σ (e (Sum.inr y))) b) β := by
  sorry

/-- Fixed staggered field on the even periodic ring has a pressure limit. -/
theorem mw_even_ring_staggered_pressure_exists {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β b : ℝ) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => mwFiniteRangePressure q
      (fun (x : ZMod (2 * (n + 1))) a => x + (r a : ZMod (2 * (n + 1)))) J
      (mwEvenRingSign ⟨n + 1, rfl⟩) β b) atTop (𝓝 p) := by
  sorry

/-- Fixed checkerboard field on the even square torus has a pressure limit. -/
theorem mw_even_square_staggered_pressure_exists {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => mwFiniteRangePressure q
      (fun (x : ZMod (2 * (n + 1)) × ZMod (2 * (n + 1))) a =>
        mwFiniteRangeSquareShift (r a) x) J
      (mwEvenSquareSign ⟨n + 1, rfl⟩) β b) atTop (𝓝 p) := by
  sorry

/-- The actual even-ring staggered pressure has zero derivative at zero field. -/
theorem mw_even_ring_staggered_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ P : ℝ → ℝ, (∀ b, Tendsto (fun n : ℕ => mwFiniteRangePressure q
      (fun (x : ZMod (2 * (n + 1))) a => x + (r a : ZMod (2 * (n + 1)))) J
      (mwEvenRingSign ⟨n + 1, rfl⟩) β b) atTop (𝓝 (P b))) ∧ HasDerivAt P 0 0 := by
  sorry

/-- The actual even-square staggered pressure has zero derivative at zero field. -/
theorem mw_even_square_staggered_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ P : ℝ → ℝ, (∀ b, Tendsto (fun n : ℕ => mwFiniteRangePressure q
      (fun (x : ZMod (2 * (n + 1)) × ZMod (2 * (n + 1))) a =>
        mwFiniteRangeSquareShift (r a) x) J
      (mwEvenSquareSign ⟨n + 1, rfl⟩) β b) atTop (𝓝 (P b))) ∧ HasDerivAt P 0 0 := by
  sorry

end Coelestis.CriticalPhenomena
