import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Polyhedral Gaussian curvature (PS-20)

For a closed triangulated polyhedral membrane, Gaussian curvature is the
angle defect at each vertex. Sum all corners first by vertex, then by face.
Euclidean triangle angle sums and double counting edge incidences give the
Euler characteristic. The smooth intrinsic curvature theorem and passage
from a smooth embedding to a triangulation are separate.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.SoftMatter

open Finset in
/-- Discrete Gauss–Bonnet for a closed triangulation, with `3F = 2E`
representing the two incidences of each edge. -/
theorem polyhedral_gauss_bonnet {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] (vertex : F → Fin 3 → V) (angle : F → Fin 3 → ℝ) (edges : ℕ)
    (hAngle : ∀ f, ∑ j, angle f j = Real.pi) (hIncidence : 3 * Fintype.card F = 2 * edges) :
    (∑ v : V, (2 * Real.pi - ∑ f : F, ∑ j : Fin 3,
      if vertex f j = v then angle f j else 0)) =
    2 * Real.pi * ((Fintype.card V : ℝ) - edges + Fintype.card F) := by
  rw [sum_sub_distrib]
  have hCount : (∑ v : V, ∑ f : F, ∑ j : Fin 3, if vertex f j = v then angle f j else 0) =
      (Fintype.card F : ℝ) * Real.pi := by
    rw [sum_comm]
    apply Eq.trans _ (show (∑ _ : F, Real.pi) = _ by simp)
    apply sum_congr rfl
    intro f hf
    rw [sum_comm]
    simpa using hAngle f
  rw [hCount]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hEdges : (3 : ℝ) * Fintype.card F = 2 * edges := by exact_mod_cast hIncidence
  linear_combination -Real.pi * hEdges

end Coelestis.SoftMatter
