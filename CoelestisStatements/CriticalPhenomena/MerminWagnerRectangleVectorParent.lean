import CoelestisStatements.CriticalPhenomena.MerminWagnerVectorResponseParent

/-!
# CP-11 · Shape-independent rectangular vector magnetization

A pressure error controlled separately by the reciprocals of the two sides
identifies the rectangular limit with the diagonal square-torus limit.
For checkerboard fields the cuts are even, so both fragments inherit the
same signed source. The general vector response then applies when both
sides independently diverge.
-/

set_option autoImplicit false
open Filter Set Matrix
open scoped BigOperators Topology

namespace Coelestis.CriticalPhenomena

/-- A weighted displacement on a rectangle with two independent periods. -/
def mwFiniteRangeRectangleShift {m n : ℕ} (r : ℤ × ℤ) (x : ZMod m × ZMod n) :
    ZMod m × ZMod n :=
  (x.1 + (r.1 : ZMod m), x.2 + (r.2 : ZMod n))

/-- Checkerboard parity on a periodic rectangle with two even periods. -/
def mwEvenRectangleSign {m n : ℕ} (hm : 2 ∣ m) (hn : 2 ∣ n)
    (x : ZMod m × ZMod n) : ℝ :=
  if ZMod.castHom hm (ZMod 2) x.1 + ZMod.castHom hn (ZMod 2) x.2 = 0 then 1 else -1

/-- The uniform rectangular thermodynamic pressure agrees with the square
pressure along any pair of independently diverging side lengths. -/
theorem mw_uniform_rectangle_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ F : ℝ → ℝ, HasDerivAt F 0 0 ∧
      ∀ b (L W : ℕ → ℕ), Tendsto L atTop atTop → Tendsto W atTop atTop →
        Tendsto (fun n => mwFiniteRangePressure q
          (fun (x : ZMod (L n + 1) × ZMod (W n + 1)) a => mwFiniteRangeRectangleShift (r a) x)
          J (fun _ => 1) β b) atTop (𝓝 (F b)) := by
  sorry

/-- The even checkerboard rectangular thermodynamic pressure agrees with
the even checkerboard square pressure for independently diverging sides. -/
theorem mw_staggered_rectangle_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ F : ℝ → ℝ, HasDerivAt F 0 0 ∧
      ∀ b (L W : ℕ → ℕ), Tendsto L atTop atTop → Tendsto W atTop atTop →
        Tendsto (fun n => mwFiniteRangePressure q
          (fun (x : ZMod (2 * (L n + 1)) × ZMod (2 * (W n + 1))) a => mwFiniteRangeRectangleShift (r a) x)
          J (mwEvenRectangleSign ⟨L n + 1, rfl⟩ ⟨W n + 1, rfl⟩) β b) atTop (𝓝 (F b)) := by
  sorry

/-- Full uniform-source vector magnetization vanishes on rectangles
with both sides independently diverging and subextensive boundary terms. -/
theorem mw_uniform_rectangle_vector_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β)
    (L W : ℕ → ℕ) (hL : Tendsto L atTop atTop) (hW : Tendsto W atTop atTop) :
    mwVectorStableResponse (V := fun n => ZMod (L n + 1) × ZMod (W n + 1)) q
      (fun _ x a => mwFiniteRangeRectangleShift (r a) x) J (fun _ _ => 1) β := by
  sorry

/-- Full checkerboard vector magnetization vanishes on even rectangles
with both sides independently diverging and subextensive boundary terms. -/
theorem mw_staggered_rectangle_vector_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β)
    (L W : ℕ → ℕ) (hL : Tendsto L atTop atTop) (hW : Tendsto W atTop atTop) :
    mwVectorStableResponse (V := fun n => ZMod (2 * (L n + 1)) × ZMod (2 * (W n + 1))) q
      (fun _ x a => mwFiniteRangeRectangleShift (r a) x) J
      (fun n => mwEvenRectangleSign ⟨L n + 1, rfl⟩ ⟨W n + 1, rfl⟩) β := by
  sorry

end Coelestis.CriticalPhenomena
