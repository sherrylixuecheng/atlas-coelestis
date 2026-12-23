import CoelestisStatements.SoftMatter.HelfrichClosedAtlas

/-!
# PS-20 · Edge transport and vertex fans

For unit-speed sides, the tangential component of the derivative of the
unit tangent is the signed turn times the inward unit conormal. The
remaining normal component need not vanish. Matching the oriented frames
on a shared side gives cancellation without assuming an identity of turns.
At a vertex the lifted consecutive directions of a single fan telescope.
This requires a supplied regular atlas, compatible parametrizations
(extended across endpoints), and winding one at each vertex.
-/

set_option autoImplicit false
open Finset
open scoped InnerProductSpace
namespace Coelestis.SoftMatter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem helfrich_reverse_tangent (u v : ℝ → H) (hrev : ∀ t, v t = -u (1-t))
    (hd : Differentiable ℝ u) (t : ℝ) : deriv v t = deriv u (1-t) := by
  sorry

theorem helfrich_read_turn {u : ℝ → H} {t r : ℝ} {ν N : H}
    (hd : HasDerivAt u (r • ν + N) t) (hν : ‖ν‖ = 1) (hn : ⟪N,ν⟫_ℝ = 0) :
    ⟪deriv u t,ν⟫_ℝ = r := by
  sorry

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V]

/-- The incident corners are enumerated once, with a lift of their ray angles. -/
structure HelfrichVertexFan (p : F → HelfrichPatch) (vertex : F → Fin 4 → V) (v : V) where
  n : ℕ
  atIndex : ℕ → F × Fin 4
  cover : Set.BijOn atIndex ↑(range n) {z | vertex z.1 z.2 = v}
  angle : ℕ → ℝ
  gap : ∀ i < n, (p (atIndex i).1).corner (atIndex i).2 = angle (i+1) - angle i
  winding : angle n = angle 0 + 2 * Real.pi

theorem helfrich_fan_total {p : F → HelfrichPatch} {vertex : F → Fin 4 → V}
    {v : V} (fan : HelfrichVertexFan p vertex v) :
    (∑ f, ∑ j, if vertex f j = v then (p f).corner j else 0) = 2 * Real.pi := by
  sorry

theorem helfrich_frame_energy (p : F → HelfrichPatch)
    (vertex : F → Fin 4 → V) (side : (E × Fin 2) ≃ (F × Fin 4))
    (hp : ∀ f, (p f).Regular) (fans : ∀ v, HelfrichVertexFan p vertex v)
    (τ ν N : F × Fin 4 → ℝ → H)
    (hd : ∀ z t, HasDerivAt (τ z) ((p z.1).turn z.2 t • ν z t + N z t) t)
    (hν : ∀ z t, ‖ν z t‖ = 1) (hn : ∀ z t, ⟪N z t,ν z t⟫_ℝ = 0)
    (ht : ∀ e t, τ (side (e,1)) t = -τ (side (e,0)) (1-t))
    (hc : ∀ e t, ν (side (e,1)) t = -ν (side (e,0)) (1-t)) (κ : ℝ) :
    (∑ f, κ * (p f).total) =
      κ * (2 * Real.pi * ((Fintype.card V : ℝ) - Fintype.card E + Fintype.card F)) := by
  sorry

end Coelestis.SoftMatter
