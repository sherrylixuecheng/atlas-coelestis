import CoelestisStatements.Surface.WulffTensionShape

/-!
# SF-09 · Equality case of the polygonal Minkowski inequality; support numbers of the Wulff polygon

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffPolygonMinkowski` (admissible
edge directions `dᵢ = (cos φᵢ, sin φᵢ)`, consecutive gaps including the wrap-around gap in `(0, π)`,
closed length vectors `x`, `y`, area form `Q`, mixed form `B`) and `Surface.WulffTensionShape`
(prescribed tensions `γᵢ > 0`, Wulff set `W = {p : ⟨p, nᵢ⟩ ≤ γᵢ}`).

**Results.**
* `wulff_polygon_minkowski_eq`: if `Q(y) > 0` and `Q(x) Q(y) = B(x,y)²`, then `x = λ y` for some
  real `λ` (equality case of Minkowski's mixed-area inequality; no sign condition on the lengths).
* `wulff_polygon_minimizer_unique`: a polygon with the same area and the same crystalline energy
  (measured with the support numbers of `W`) as the Wulff polygon has the same edge lengths, so it is
  a translate of `W`.
* `wulff_tension_support_attained`: the Wulff polygon of `wulff_tension_shape` has all its vertices
  in `W`, and each of its support numbers `hᵢ` is the maximum of `⟨p, nᵢ⟩` over `W`, i.e. the support
  function of `W` at `nᵢ`.

**Not covered.** Non-convex competitors (convex-hull reduction), curved convex bodies, dimension
three.

**Proof sketch.** Equality: repeat the corner-cutting induction of `wulff_polygon_minkowski`. For a
strict cut (`k = αβ sin(φₖ₊₁ − φₖ₋₁) > 0`) the identity
`Y'(B² − XY) = (B'² − X'Y') Y + k (Y' xₖ − yₖ B')²` forces `B'² = X'Y'` and `Y' xₖ = yₖ B'`; the
induction hypothesis gives `x' = λ y'`, hence `B' = λ Y'`, `xₖ = λ yₖ` and then the neighbouring
lengths. Base cases: the triangle (one-dimensional closure space) and the parallelogram
(`B² − XY = c² (x₁y₀ − x₀y₁)²`). Vertices: for vertex `vᵢ` and edge `j`, `(vᵢ − vⱼ) × dⱼ` is a sum
of `yₖ sin(φⱼ − φₖ)` over the edges from `j` to `i`, or minus the same sum over the edges from `i`
to `j`; since all angles lie in a window of length `< 2π`, one of the two sums has only
nonpositive terms.

Catalogue: SF-09 (proposed SF-09.6–SF-09.7).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffPolygonEquality.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- **Equality in Minkowski's mixed-area inequality for polygons.** For closed length vectors `x`,
`y` on admissible directions with `Q(y) > 0`, equality `Q(x) Q(y) = B(x,y)²` forces `x = λ y`. No
sign condition on the lengths is needed. -/
theorem wulff_polygon_minkowski_eq (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hX : wulffPolyXSum T = 0)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyMixed (wulffPolyDiagY T))
    (hEq : wulffPolyMixed (wulffPolyDiagX T) * wulffPolyMixed (wulffPolyDiagY T) =
      wulffPolyMixed T ^ 2) :
    ∃ lam : ℝ, ∀ t ∈ T, t.2.1 = lam * t.2.2 := by
  sorry

/-- **Uniqueness of the Wulff polygon.** A closed polygon with the same edge directions, the same
area and the same crystalline energy (with the support numbers of `W`) as the Wulff polygon `W` has
the same edge lengths as `W`, so it is a translate of `W`. -/
theorem wulff_polygon_minimizer_unique (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hX : wulffPolyXSum T = 0)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hArea : wulffPolyShoelace v (wulffPolyEdgesX T) = wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hE : wulffPolyEnergy w T = wulffPolyEnergy w (wulffPolyDiagY T)) :
    ∀ t ∈ T, t.2.1 = t.2.2 := by
  sorry

/-- **Support numbers of the Wulff polygon.** The polygon of `wulff_tension_shape` can be chosen
with every vertex in the Wulff set `W`, and each support number `hᵢ` is the maximum of `⟨p, nᵢ⟩`
over `W` (the support function of `W` at `nᵢ`). -/
theorem wulff_tension_support_attained (G : List (ℝ × ℝ)) (hA : WulffPolyAngles (G.map Prod.fst))
    (hγ : ∀ g ∈ G, 0 < g.2) :
    ∃ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)),
      K.map (fun k => (k.1, k.2.1)) = G ∧ (∀ k ∈ K, 0 ≤ k.2.2) ∧ wulffPolyYSum K = 0 ∧
      0 < wulffPolyShoelace w (wulffPolyEdgesY K) ∧
      List.Forall₂ (fun h k => 0 ≤ h ∧ h ≤ k.2.1 ∧ (0 < k.2.2 → h = k.2.1))
        (wulffPolySupport w K) K ∧
      (∀ P Q : List (ℝ × ℝ × ℝ), K = P ++ Q → w + wulffPolyYSum P ∈ wulffTensionSet G) ∧
      List.Forall₂ (fun h k => IsGreatest
          ((fun p => wulffPolyCross p (wulffPolyDir k.1)) '' wulffTensionSet G) h)
        (wulffPolySupport w K) K := by
  sorry

end Coelestis.Surface
