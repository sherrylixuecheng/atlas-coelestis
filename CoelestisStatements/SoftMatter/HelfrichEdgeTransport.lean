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
  have reverse_time : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
    (hasDerivAt_id t).const_sub 1
  have chain := ((hd (1-t)).hasDerivAt.scomp t reverse_time).neg
  have hv : v = fun s => -u (1-s) := funext hrev
  simpa [hv, Function.comp_def] using chain.deriv

theorem helfrich_read_turn {u : ℝ → H} {t r : ℝ} {ν N : H}
    (hd : HasDerivAt u (r • ν + N) t) (hν : ‖ν‖ = 1) (hn : ⟪N,ν⟫_ℝ = 0) :
    ⟪deriv u t,ν⟫_ℝ = r := by
  have unit : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  calc
    ⟪deriv u t, ν⟫_ℝ = r * ⟪ν, ν⟫_ℝ + ⟪N, ν⟫_ℝ := by
      rw [hd.deriv, inner_add_left, real_inner_smul_left]
    _ = r := by rw [unit, hn, mul_one, add_zero]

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
  classical
  let corner (z : F × Fin 4) := (p z.1).corner z.2
  let corners := univ.filter (fun z : F × Fin 4 => vertex z.1 z.2 = v)
  have image_eq : (range fan.n).image fan.atIndex = corners := by
    ext z
    constructor
    · rintro hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _, fan.cover.1 hi⟩
    · intro hz
      obtain ⟨i, hi, heq⟩ := fan.cover.2.2 (mem_filter.mp hz).2
      exact mem_image.mpr ⟨i, hi, heq⟩
  calc
    _ = ∑ z ∈ corners, corner z := by rw [show corners = _ from rfl, sum_filter, Fintype.sum_prod_type]
    _ = ∑ i ∈ range fan.n, corner (fan.atIndex i) := by
      rw [← image_eq, sum_image]
      exact fun _ hi _ hj hij => fan.cover.2.1 hi hj hij
    _ = ∑ i ∈ range fan.n, (fan.angle (i+1) - fan.angle i) :=
      sum_congr rfl fun i hi => fan.gap i (mem_range.mp hi)
    _ = _ := by rw [sum_range_sub, fan.winding, add_sub_cancel_left]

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
  have deriv_rev (e : E) (t : ℝ) :
      deriv (τ (side (e,1))) t = deriv (τ (side (e,0))) (1-t) :=
    helfrich_reverse_tangent _ _ (ht e) (fun s => (hd _ s).differentiableAt) t
  have turn (z : F × Fin 4) (t : ℝ) :
      (p z.1).turn z.2 t = ⟪deriv (τ z) t, ν z t⟫_ℝ :=
    (helfrich_read_turn (hd z t) (hν z t) (hn z t)).symm
  have glue (e : E) (t : ℝ) :
      (p (side (e,1)).1).turn (side (e,1)).2 t =
        -(p (side (e,0)).1).turn (side (e,0)).2 (1-t) := by
    calc
      _ = ⟪deriv (τ (side (e,0))) (1-t), -ν (side (e,0)) (1-t)⟫_ℝ := by
        rw [turn, deriv_rev, hc]
      _ = _ := by rw [inner_neg_right, turn]
  exact helfrich_closed_patch_energy p vertex side hp
    (fun v => helfrich_fan_total (fans v)) glue κ

end Coelestis.SoftMatter
