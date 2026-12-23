import Coelestis.ClassicalMechanics.ProductDarboux

/-!
Tests for CM-62: two planes with the non-constant densities
ρᵢ(q, p) = i + 1 + q², which vary within each plane and never vanish.
-/

set_option autoImplicit false

open scoped ContDiff BigOperators

namespace Coelestis.ClassicalMechanics

/-- Plane-dependent, position-dependent area densities. -/
private def ρEx (i : Fin 2) (p : ℝ × ℝ) : ℝ := ((i : ℕ) : ℝ) + 1 + p.1 ^ 2

/-- Reference point: (1, 2) in the first plane and (2, 2) in the second. -/
private def aEx : Fin 2 → ℝ × ℝ := fun i => (((i : ℕ) : ℝ) + 1, 2)

/-- The tangent vector ∂_p in the first plane (zero in the second). -/
private def vEx : Fin 2 → ℝ × ℝ := fun i => (0, 1 - ((i : ℕ) : ℝ))

/-- The tangent vector ∂_q in the first plane (zero in the second). -/
private def wEx : Fin 2 → ℝ × ℝ := fun i => (1 - ((i : ℕ) : ℝ), 0)

private lemma ρEx_smooth : ∀ i, ContDiff ℝ ∞ (ρEx i) := fun i => by
  show ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((i : ℕ) : ℝ) + 1 + p.1 ^ 2)
  exact contDiff_const.add (contDiff_fst.pow 2)

private lemma ρEx_ne (i : Fin 2) : ρEx i (aEx i) ≠ 0 := by
  unfold ρEx
  positivity

/-- Known answer: the first density at the reference point is 0 + 1 + 1² = 2. -/
example : ρEx 0 (aEx 0) = 2 := by
  norm_num [ρEx, aEx]

/-- Non-vacuity of `product_planar_darboux` with every hypothesis discharged, together
with the value of the pulled-back canonical form on (∂_p, ∂_q) in the first plane,
which the theorem forces to equal ρ₀(1, 2) = 2. -/
example : ∃ e : OpenPartialHomeomorph (Fin 2 → ℝ × ℝ) (Fin 2 → ℝ × ℝ),
    aEx ∈ e.source ∧
      (∑ i, ((fderiv ℝ e aEx vEx i).2 * (fderiv ℝ e aEx wEx i).1 -
        (fderiv ℝ e aEx vEx i).1 * (fderiv ℝ e aEx wEx i).2)) = 2 := by
  obtain ⟨e, ha, -, -, hOmega⟩ := product_planar_darboux ρEx ρEx_smooth aEx ρEx_ne
  refine ⟨e, ha, ?_⟩
  rw [hOmega aEx vEx wEx]
  norm_num [ρEx, aEx, vEx, wEx, Fin.sum_univ_two]

end Coelestis.ClassicalMechanics
