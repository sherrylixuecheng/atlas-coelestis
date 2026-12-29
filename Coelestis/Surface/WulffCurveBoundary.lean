import Coelestis.Surface.WulffCurveStability
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# SF-09 · Wulff stability for curves: explicit dilation, boundary form, exact equality case

**Theory.** Planar crystalline Wulff construction (rounds 1–26). `W` is the convex Wulff polygon
(vertex hull of an admissible closed facet polygon `T`, positive area `|W| = Q(y)/2`, positive
support numbers at the facet normals, so `0 ∈ interior W`). For a closed walk or curve `E_W` is the
anisotropic energy, `2A` twice the signed area, `D = E_W² − 2A·2|W| ≥ 0` the Wulff deficit and
`λ = E_W/(2|W|)`.

**Results.**
* `wulff_general_walk_boundary_stable`: for closed walks with arbitrary edge directions
  (setting of `wulff_general_walk_hull_stable`), besides the Hausdorff closeness of the vertex hull to `c + λW`, every vertex
  is within `K₂ √D` of a point `c + λq` with `q ∈ ∂W`. Path: `wulff_general_walk_hull_stable` gives `c`; the facet reduction
  `L'` of `L` (round 26, vertices of `L` stay vertices) has rearrangement deficit
  `δ' ≤ D/2|W|` (Minkowski SF-09.1); `wulff_walk_runfree_vertex_slack` at a vertex `u` with `η = √(D/2|W|) + θ/8` either puts
  every vertex of `L'` within `η` of `u`, or gives `b` with `(x − u) × b ≤ 3η‖b‖` on the hull of `L'`;
  via the hull closeness this is a supporting-line bound for `c + λW` near `u`, and a segment from
  `c + λq₀` in the normal direction leaves `c + λW` and crosses `c + λ∂W` (`wcb_frontier_near`);
  compactness of `∂W` removes `θ`.
* `wulff_curve_boundary_stable_eps`: closed curves with absolutely continuous
  coordinates, with the explicit factor `λ = E_W(γ)/(2|W|)`: within `K √D + ε`, the curve is near
  `c + λW` and near `c + λ∂W`, and `c + λW` is near the convex hull of the curve. Path as in
  `wulff_curve_hull_stable` with `wulff_general_walk_boundary_stable` for one fine inscribed polygon `Pₙ`; the dilation changes by
  `(E_W(γ) − E_W(Pₙ))/2|W| ≤ (√D + √τ)/2|W|`, since `0 ≤ E_W(Pₙ) ≤ E_W(γ)`,
  `E_W(Pₙ)² ≥ 2A(Pₙ)·2|W|` (Wulff for walks) and `2A(Pₙ) → 2A(γ)`.
* `wulff_curve_boundary_stable`: the same with no `ε`. The translations `c_m` for
  `ε = 1/(m+1)` are bounded; a convergent subsequence and compactness of `W`, `∂W` and of the convex
  hull of the curve (`wcb_hull_compact`, Carathéodory) give the bounds `K √D` exactly.
* `wulff_curve_equality` (SF-09.18): equality case. If `E_W(γ)² ≤ 2A(γ)·2|W|` (so `D = 0`) and
  `2A(γ) > 0`, the convex hull of `γ([0,1])` equals `c + λW` and the whole curve lies on
  `c + λ∂W = ∂(c + λW)`.
* `wulff_curve_boundary_stable_lipschitz`, `wulff_curve_equality_lipschitz` (`wulff_curve_boundary_stable_lipschitz`, `wulff_curve_equality_lipschitz`):
  the same for closed Lipschitz (in particular piecewise C¹) curves.

**Assumptions.** As `wulff_general_walk_hull_stable`/`wulff_curve_hull_stable`: admissible `T`, `y ≥ 0`, positive area, positive support numbers;
energy bound `E₀` and area floor `σ > 0` (`S(L) ≥ σ`, resp. `2A(γ) > σ`) for the stability results,
`2A(γ) > 0` for the equality case. Sup norm on `ℝ × ℝ`.

**Not covered.** The tangent statement (a.e. `γ'` a nonnegative multiple of an edge direction of
`W` in the equality case); a rate better than `√D` for the boundary form (the expected rate is
`O(D)`); rectifiable (BV) parametrizations; non-polygonal `W`; dimension three; dropping
`0 ∈ interior W`.

Proof file. Helpers `wcb_*` are public and unnumbered.

Catalogue: SF-09.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory Filter Topology Pointwise

/-! ### Part A: planar helpers -/

/-- `‖b‖² ≤ b₁² + b₂²` for the sup norm. -/
theorem wcb_norm_sq_le (b : ℝ × ℝ) : ‖b‖ ^ 2 ≤ b.1 ^ 2 + b.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |b.1| |b.2| with h | h
  · rw [max_eq_right h, sq_abs]; nlinarith [sq_nonneg b.1]
  · rw [max_eq_left h, sq_abs]; nlinarith [sq_nonneg b.2]

/-- The rotated vector `(b₂, −b₁)` has the sup norm of `b`. -/
theorem wcb_rot_norm (b : ℝ × ℝ) : ‖((b.2, -b.1) : ℝ × ℝ)‖ = ‖b‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  show max ‖b.2‖ ‖-b.1‖ = max ‖b.1‖ ‖b.2‖
  rw [norm_neg, max_comm]

/-- Half-planes `{x | (x − u) × b ≤ C}` are convex. -/
theorem wcb_half_convex (u b : ℝ × ℝ) (C : ℝ) :
    Convex ℝ {x : ℝ × ℝ | wulffPolyCross (x - u) b ≤ C} := by
  intro x hx y hy a a' ha ha' hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have e : wulffPolyCross (a • x + a' • y - u) b =
      a * wulffPolyCross (x - u) b + a' * wulffPolyCross (y - u) b := by
    simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (u.1 * b.2 - u.2 * b.1) * hab
  rw [e]
  calc a * wulffPolyCross (x - u) b + a' * wulffPolyCross (y - u) b ≤ a * C + a' * C :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy ha')
    _ = C := by rw [← add_mul, hab, one_mul]

/-- The image of a convex set under `q ↦ c + λ q` is convex. -/
theorem wcb_affine_convex {W : Set (ℝ × ℝ)} (hW : Convex ℝ W) (c : ℝ × ℝ) (lam : ℝ) :
    Convex ℝ ((fun q => c + lam • q) '' W) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hW hx hy ha hb hab, ?_⟩
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination (-c.1) * hab
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination (-c.2) * hab

/-- A segment from a point of `W` to a point outside `W` meets the frontier of `W`. -/
theorem wcb_seg_frontier (W : Set (ℝ × ℝ)) (a z : ℝ × ℝ) (ha : a ∈ W) (hz : z ∉ W) :
    ∃ q ∈ segment ℝ a z, q ∈ frontier W := by
  by_contra hcon
  push Not at hcon
  have hpc : IsPreconnected (segment ℝ a z) := (convex_segment a z).isPreconnected
  have hsub : segment ℝ a z ⊆ interior W ∪ (closure W)ᶜ := by
    intro x hx
    by_cases hc : x ∈ closure W
    · left
      by_contra hi
      exact hcon x hx ⟨hc, hi⟩
    · right; exact hc
  have hai : a ∈ interior W := by
    by_contra hi
    exact hcon a (left_mem_segment ℝ a z) ⟨subset_closure ha, hi⟩
  have hzc : z ∈ (closure W)ᶜ := by
    intro hzc
    exact hcon z (right_mem_segment ℝ a z) ⟨hzc, fun hi => hz (interior_subset hi)⟩
  obtain ⟨x, -, hx1, hx2⟩ := hpc _ _ isOpen_interior isClosed_closure.isOpen_compl hsub
    ⟨a, left_mem_segment ℝ a z, hai⟩ ⟨z, right_mem_segment ℝ a z, hzc⟩
  exact hx2 (interior_subset_closure hx1)

/-- **Near a supporting line, hence near the frontier.** If `p = c + λq₀` lies in `c + λW` and
every point of `c + λW` satisfies `(x − u) × b ≤ t‖b‖`, then some `c + λq`, `q ∈ ∂W`, lies within
`3‖u − p‖ + t + θ` of `u`. -/
theorem wcb_frontier_near (W : Set (ℝ × ℝ)) (c u q₀ b : ℝ × ℝ) (lam t θ : ℝ) (hlam : lam ≠ 0)
    (hq₀ : q₀ ∈ W) (hb : 0 < ‖b‖) (hθ : 0 < θ)
    (hsupp : ∀ q ∈ W, wulffPolyCross (c + lam • q - u) b ≤ t * ‖b‖) :
    ∃ q ∈ frontier W, ‖u - (c + lam • q)‖ ≤ 3 * ‖u - (c + lam • q₀)‖ + t + θ := by
  obtain ⟨p, hp⟩ : ∃ x : ℝ × ℝ, x = c + lam • q₀ := ⟨_, rfl⟩
  rw [← hp]
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = ‖u - p‖ := ⟨_, rfl⟩
  rw [← hρ]
  obtain ⟨N, hN⟩ : ∃ x : ℝ, x = b.1 ^ 2 + b.2 ^ 2 := ⟨_, rfl⟩
  have hbN : ‖b‖ ^ 2 ≤ N := hN ▸ wcb_norm_sq_le b
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hbN
  have hcr0 : -(2 * ρ * ‖b‖) ≤ wulffPolyCross (p - u) b := by
    have := wcv_cross_abs_le (p - u) b
    rw [norm_sub_rev, ← hρ] at this
    exact (abs_le.1 this).1
  have ht : -(2 * ρ) ≤ t := by
    have h := hsupp q₀ hq₀
    rw [← hp] at h
    have : -(2 * ρ) * ‖b‖ ≤ t * ‖b‖ := by linarith
    exact le_of_mul_le_mul_right this hb
  obtain ⟨s, hs⟩ : ∃ x : ℝ, x = (t + 2 * ρ + θ) * ‖b‖ / N := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact div_nonneg (mul_nonneg (by linarith) hb.le) hN0.le
  have hsN : s * N = (t + 2 * ρ + θ) * ‖b‖ := by
    rw [hs]; exact div_mul_cancel₀ _ hN0.ne'
  obtain ⟨n, hn⟩ : ∃ x : ℝ × ℝ, x = (b.2, -b.1) := ⟨_, rfl⟩
  have hnb : wulffPolyCross n b = N := by
    rw [hn, hN]
    show b.2 * b.2 - (-b.1) * b.1 = b.1 ^ 2 + b.2 ^ 2
    ring
  have hnn : ‖n‖ = ‖b‖ := hn ▸ wcb_rot_norm b
  have hcross_lin : ∀ (x : ℝ × ℝ) (μ : ℝ),
      wulffPolyCross (x + μ • n) b = wulffPolyCross x b + μ * N := by
    intro x μ
    rw [← hnb]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  obtain ⟨z, hz⟩ : ∃ x : ℝ × ℝ, x = q₀ + (s / lam) • n := ⟨_, rfl⟩
  have hcz : c + lam • z = p + s • n := by
    rw [hz, hp, smul_add, smul_smul, mul_div_cancel₀ s hlam, add_assoc]
  have hzW : z ∉ W := by
    intro hzW
    have h := hsupp z hzW
    rw [hcz, show p + s • n - u = (p - u) + s • n by abel, hcross_lin, hsN] at h
    nlinarith [mul_pos hθ hb]
  obtain ⟨qs, hseg, hfr⟩ := wcb_seg_frontier W q₀ z hq₀ hzW
  rw [segment_eq_image'] at hseg
  obtain ⟨μ, ⟨hμ0, hμ1⟩, rfl⟩ := hseg
  have hpt : c + lam • (q₀ + μ • (z - q₀)) = p + (μ * s) • n := by
    rw [hz, add_sub_cancel_left, smul_smul, smul_add, smul_smul, hp, add_assoc,
      show lam * (μ * (s / lam)) = μ * s by rw [mul_left_comm, mul_div_cancel₀ s hlam]]
  have hsb : s * ‖b‖ ≤ t + 2 * ρ + θ := by
    have h1 : s * ‖b‖ * N = (t + 2 * ρ + θ) * ‖b‖ ^ 2 := by
      rw [mul_right_comm, hsN]; ring
    have h2 : (t + 2 * ρ + θ) * ‖b‖ ^ 2 ≤ (t + 2 * ρ + θ) * N :=
      mul_le_mul_of_nonneg_left hbN (by linarith)
    exact le_of_mul_le_mul_right (h1.trans_le h2) hN0
  refine ⟨q₀ + μ • (z - q₀), hfr, ?_⟩
  rw [hpt]
  calc ‖u - (p + (μ * s) • n)‖ = ‖(u - p) - (μ * s) • n‖ := by congr 1; abel
    _ ≤ ‖u - p‖ + ‖(μ * s) • n‖ := norm_sub_le _ _
    _ = ρ + μ * s * ‖b‖ := by
        rw [← hρ, norm_smul, hnn, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hμ0 hs0)]
    _ ≤ ρ + s * ‖b‖ := by
        nlinarith [mul_nonneg (sub_nonneg.2 hμ1) (mul_nonneg hs0 hb.le)]
    _ ≤ 3 * ρ + t + θ := by linarith

/-- On a compact set a continuous function that comes within every `θ > 0` of `R` attains a value
`≤ R`. -/
theorem wcb_attain {α : Type*} [TopologicalSpace α] {F : Set α} (hF : IsCompact F) (g : α → ℝ)
    (hg : Continuous g) (R : ℝ) (h : ∀ θ > 0, ∃ x ∈ F, g x ≤ R + θ) : ∃ x ∈ F, g x ≤ R := by
  obtain ⟨x₁, hx₁, -⟩ := h 1 one_pos
  obtain ⟨x, hx, hmin⟩ := hF.exists_isMinOn ⟨x₁, hx₁⟩ hg.continuousOn
  refine ⟨x, hx, le_of_forall_pos_le_add fun θ hθ => ?_⟩
  obtain ⟨y, hy, hgy⟩ := h θ hθ
  exact (isMinOn_iff.1 hmin y hy).trans hgy

/-- Reindexing a sum over `Fin 3` along an embedding when the terms vanish off its range. -/
theorem wcb_sum_extend {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M] (e : ι ↪ Fin 3)
    (g : Fin 3 → M) (h0 : ∀ j, (¬ ∃ i, e i = j) → g j = 0) : ∑ j, g j = ∑ i, g (e i) := by
  classical
  rw [← Finset.sum_map Finset.univ e g]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  apply h0
  rintro ⟨i, rfl⟩
  exact hj (Finset.mem_map_of_mem e (Finset.mem_univ i))

/-- The convex hull of a compact planar set is compact (Carathéodory: three points suffice). -/
theorem wcb_hull_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  obtain ⟨Δ, hΔ⟩ : ∃ S : Set (Fin 3 → ℝ), S = {a | (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1} := ⟨_, rfl⟩
  have hΔc : IsCompact Δ := by
    have hcl : IsClosed Δ := by
      rw [hΔ, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    refine (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      hcl fun a ha i _ => ?_
    rw [hΔ] at ha
    refine ⟨ha.1 i, ?_⟩
    rw [← ha.2]
    exact Finset.single_le_sum (fun j _ => ha.1 j) (Finset.mem_univ i)
  have hP : IsCompact (Δ ×ˢ Set.univ.pi fun _ : Fin 3 => K) :=
    hΔc.prod (isCompact_univ_pi fun _ => hK)
  have hF : Continuous fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ × ℝ) => ∑ i, z.1 i • z.2 i :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have heq : convexHull ℝ K = (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ × ℝ) => ∑ i, z.1 i • z.2 i) ''
      (Δ ×ˢ Set.univ.pi fun _ : Fin 3 => K) := by
    rw [hΔ]
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hzs, hai, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ Fintype.card (Fin 3) := by
        have h1 := AffineIndependent.card_le_finrank_succ hai
        have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ (ℝ × ℝ) :=
          Submodule.finrank_le _
        have h3 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
        rw [Fintype.card_fin]; omega
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      refine ⟨(Function.extend e w 0, Function.extend e z fun _ => z₀),
        ⟨⟨fun j => ?_, ?_⟩, fun j _ => ?_⟩, ?_⟩
      · show 0 ≤ Function.extend e w 0 j
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [e.injective.extend_apply]; exact (hw i).le
        · rw [Function.extend_apply' _ _ _ hj]; exact le_rfl
      · show ∑ j, Function.extend e w 0 j = 1
        rw [wcb_sum_extend e _ fun j hj => by rw [Function.extend_apply' _ _ _ hj]; rfl]
        simp only [e.injective.extend_apply]
        exact hw1
      · show Function.extend e z (fun _ => z₀) j ∈ K
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [e.injective.extend_apply]; exact hzs ⟨i, rfl⟩
        · rw [Function.extend_apply' _ _ _ hj]; exact hz₀
      · show ∑ j, Function.extend e w 0 j • Function.extend e z (fun _ => z₀) j = x
        rw [wcb_sum_extend e _ fun j hj => by
          rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_smul]]
        simp only [e.injective.extend_apply]
        exact hx
    · rintro _ ⟨⟨a, p⟩, ⟨ha, hp⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => ha.1 i) ha.2
        (fun i _ => subset_convexHull ℝ K (hp i (Set.mem_univ i)))
  rw [heq]
  exact hP.image hF

/-- A subsequence of `c` converging to `c₀`: some index brings both `‖c (φ m) − c₀‖` and
`1/(φ m + 1)` below any `θ > 0`. -/
theorem wcb_close (c : ℕ → ℝ × ℝ) (c₀ : ℝ × ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : Tendsto (c ∘ φ) atTop (𝓝 c₀)) :
    ∀ θ > 0, ∃ m, ‖c (φ m) - c₀‖ + 1 / ((φ m : ℝ) + 1) ≤ θ := by
  intro θ hθ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (θ / 2) (by positivity)
  obtain ⟨N', hN'⟩ := exists_nat_one_div_lt (show 0 < θ / 2 by positivity)
  refine ⟨max N N', ?_⟩
  have h1 := hN (max N N') (le_max_left _ _)
  rw [Function.comp_apply, dist_eq_norm] at h1
  have h2 : (N' : ℝ) ≤ φ (max N N') := by
    exact_mod_cast (le_max_right N N').trans (hφ.id_le _)
  have h3 : 1 / ((φ (max N N') : ℝ) + 1) ≤ 1 / ((N' : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- Scalar part of `wulff_general_walk_boundary_stable`. -/
theorem wcb_eta (Qy D δ' a sD θ : ℝ) (hQy : 0 < Qy) (hD : 0 ≤ D)
    (ha : a = Real.sqrt (1 / Qy)) (hsD : sD = Real.sqrt D) (hδ : δ' * Qy ≤ D) (hθ : 0 < θ) :
    δ' ≤ (a * sD + θ / 8) ^ 2 ∧ 0 < a * sD + θ / 8 ∧ 0 ≤ a * sD := by
  have h1 : δ' ≤ D / Qy := by rw [le_div_iff₀ hQy]; linarith
  have h2 : D / Qy = (a * sD) ^ 2 := by
    rw [mul_pow, ha, hsD, Real.sq_sqrt (by positivity), Real.sq_sqrt hD]; ring
  have h3 : 0 ≤ a * sD :=
    mul_nonneg (ha ▸ Real.sqrt_nonneg _) (hsD ▸ Real.sqrt_nonneg _)
  refine ⟨?_, by linarith, h3⟩
  nlinarith

/-- Scalar part of `wulff_general_walk_boundary_stable` (final bound). -/
theorem wcb_walk_arith (K₁ a sD θ ρ t r : ℝ) (hsD : 0 ≤ sD) (hθ : 0 ≤ θ) (hr : r = K₁ * sD)
    (hρ : ρ ≤ r) (ht : t ≤ 3 * (a * sD + θ / 8) + 2 * r) :
    3 * ρ + t + θ / 2 ≤ (5 * K₁ + 3 * a + 1) * sD + θ := by
  subst hr
  nlinarith

/-- Scalar part of `wulff_curve_boundary_stable_eps` (final bound). -/
theorem wcb_fin_arith (K₂ β sD sτ sDn x y ε : ℝ) (hK₂ : 0 ≤ K₂) (hroot : sDn ≤ sD + sτ)
    (hsτ : (K₂ + β) * sτ = ε / 2) (hx : x ≤ K₂ * sDn) (hy : y ≤ β * (sD + sτ)) :
    x + y ≤ (K₂ + β) * sD + ε / 2 := by
  have := mul_le_mul_of_nonneg_left hroot hK₂
  nlinarith

/-- Change of the dilation factor: `‖(Eₙ/Q − E/Q) q‖ ≤ (R/Q)(√D + √τ)` when `0 ≤ E − Eₙ ≤ √D + √τ`
and `‖q‖ ≤ R`. -/
theorem wcb_dil (E En Qy R sD sτ : ℝ) (q : ℝ × ℝ) (hQy : 0 < Qy) (hq : ‖q‖ ≤ R)
    (hEn : En ≤ E) (hgap : E - En ≤ sD + sτ) :
    ‖(En / Qy - E / Qy) • q‖ ≤ R / Qy * (sD + sτ) := by
  rw [norm_smul, Real.norm_eq_abs, show En / Qy - E / Qy = -((E - En) / Qy) by ring, abs_neg,
    abs_of_nonneg (div_nonneg (by linarith) hQy.le)]
  have hR : 0 ≤ R := (norm_nonneg q).trans hq
  calc (E - En) / Qy * ‖q‖ ≤ (sD + sτ) / Qy * R :=
        mul_le_mul (div_le_div_of_nonneg_right hgap hQy.le) hq (norm_nonneg _)
          (div_nonneg ((by linarith : (0 : ℝ) ≤ E - En).trans hgap) hQy.le)
    _ = R / Qy * (sD + sτ) := by ring

/-! ### Part B: closed walks, boundary form -/

/-- **Wulff stability for closed walks in boundary form (`wulff_general_walk_boundary_stable`).** Setting of `wulff_general_walk_hull_stable`. There is
`K₂ > 0` such that every closed walk `L` (any edge directions, `ℓ ≥ 0`) with `E_W(L) ≤ E₀` and
`S(L) ≥ σ` has, for `λ = E_W(L)/(2|W|)` and some `c`, its vertex hull `K` and `c + λW` within
Hausdorff distance `K₂ √D`, and moreover every vertex of `L` within `K₂ √D` of a point `c + λq`
with `q` on the frontier of `W` (so within `K₂ √D` of `∂(c + λW)`), `D = E_W(L)² − S(L)·2|W|`
(sup norm). -/
theorem wulff_general_walk_boundary_stable (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (E₀ σ : ℝ) (hσ : 0 < σ) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      wulffWalkSum L = 0 → wulffWalkCrystEnergy w T L ≤ E₀ →
      σ ≤ wulffPolyShoelace v (wulffWalkEdges L) →
      ∃ c : ℝ × ℝ,
        (∀ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
          ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
            ‖k - (c + (wulffWalkCrystEnergy w T L /
                wulffPolyShoelace w (wulffPolyEdgesY T)) • q)‖ ≤
              K₂ * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
                wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace w (wulffPolyEdgesY T))) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ∃ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
            ‖k - (c + (wulffWalkCrystEnergy w T L /
                wulffPolyShoelace w (wulffPolyEdgesY T)) • q)‖ ≤
              K₂ * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
                wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace w (wulffPolyEdgesY T))) ∧
        (∀ u ∈ wulffWalkVerts v L,
          ∃ q ∈ frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T}),
            ‖u - (c + (wulffWalkCrystEnergy w T L /
                wulffPolyShoelace w (wulffPolyEdgesY T)) • q)‖ ≤
              K₂ * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
                wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace w (wulffPolyEdgesY T))) := by
  obtain ⟨K₁, hK₁, h81⟩ := wulff_general_walk_hull_stable w T hA hy hY hW hγ E₀ σ hσ
  obtain ⟨κ, hκ0, hκ⟩ := whq_kappa T
  have hQyM := whq_shoelace_Y w T hY
  have hWm : 0 < wulffPolyMixed (wulffPolyDiagY T) := hQyM ▸ hW
  obtain ⟨Qy, hQy⟩ : ∃ x : ℝ, x = wulffPolyShoelace w (wulffPolyEdgesY T) := ⟨_, rfl⟩
  have hQy0 : 0 < Qy := hQy ▸ hW
  obtain ⟨a, ha⟩ : ∃ x : ℝ, x = Real.sqrt (1 / Qy) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ Real.sqrt_nonneg _
  obtain ⟨Wc, hWc⟩ : ∃ S : Set (ℝ × ℝ), S = convexHull ℝ {u | u ∈ wulffPolyVerts w T} :=
    ⟨_, rfl⟩
  have hWcpt : IsCompact Wc := by
    rw [hWc]; exact (List.finite_toSet (wulffPolyVerts w T)).isCompact_convexHull (𝕜 := ℝ)
  have hFcpt : IsCompact (frontier Wc) :=
    hWcpt.of_isClosed_subset isClosed_frontier hWcpt.isClosed.frontier_subset
  refine ⟨5 * K₁ + 3 * a + 1, by positivity, ?_⟩
  intro v L hL hcl hE hσS
  obtain ⟨c, h1, h2⟩ := h81 v L hL hcl hE hσS
  rw [← hQy, ← hWc] at h1 h2
  rw [← hQy, ← hWc]
  have hWulff := wulff_general_walk_energy_sq v w w T L hA hy hY hW hL hcl
  rw [← hQy] at hWulff
  obtain ⟨E, hEdef⟩ : ∃ x : ℝ, x = wulffWalkCrystEnergy w T L := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ x : ℝ, x = wulffPolyShoelace v (wulffWalkEdges L) := ⟨_, rfl⟩
  rw [← hEdef, ← hSdef] at h1 h2 hWulff
  rw [← hEdef, ← hSdef]
  have hS0 : 0 < S * Qy := mul_pos (hσ.trans_le (by rw [hSdef]; exact hσS)) hQy0
  have hE0 : E ≠ 0 := by
    intro h
    rw [h] at hWulff
    nlinarith
  have hlam : E / Qy ≠ 0 := div_ne_zero hE0 hQy0.ne'
  obtain ⟨D, hDdef⟩ : ∃ x : ℝ, x = E ^ 2 - S * Qy := ⟨_, rfl⟩
  rw [← hDdef] at h1 h2 ⊢
  have hD0 : 0 ≤ D := by rw [hDdef]; linarith
  obtain ⟨sD, hsD⟩ : ∃ x : ℝ, x = Real.sqrt D := ⟨_, rfl⟩
  rw [← hsD] at h1 h2 ⊢
  have hsD0 : 0 ≤ sD := hsD ▸ Real.sqrt_nonneg _
  have hK12 : K₁ * sD ≤ (5 * K₁ + 3 * a + 1) * sD :=
    mul_le_mul_of_nonneg_right (by linarith) hsD0
  -- the facet reduction of `L` (as in `wulff_general_walk_hull_stable`)
  obtain ⟨L', hdirT, hnn', hsum', hshS, henE, hsubV, -⟩ :=
    whq_facet_reduce w T hA hy hY κ hκ0 hκ L v hL
  obtain ⟨T₁, hT₁⟩ : ∃ U : List (ℝ × ℝ × ℝ),
      U = T.map (fun t => (t.1, wulffWalkLength L' t.1, t.2.2)) := ⟨_, rfl⟩
  have hfst : T₁.map Prod.fst = T.map Prod.fst := by
    rw [hT₁]; simp [List.map_map, Function.comp_def]
  have hfy : T₁.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) := by
    rw [hT₁]; simp [List.map_map, Function.comp_def]
  have hA₁ : WulffPolyAngles (T₁.map Prod.fst) := hfst ▸ hA
  have hdir₁ : ∀ e ∈ L', ∃ t ∈ T₁, wulffPolyDir e.1 = wulffPolyDir t.1 := by
    intro e he
    obtain ⟨t, ht, h⟩ := hdirT e he
    exact ⟨(t.1, wulffWalkLength L' t.1, t.2.2), by rw [hT₁]; exact List.mem_map.2 ⟨t, ht, rfl⟩,
      by rw [h]⟩
  have hlen₁ : ∀ t ∈ T₁, wulffWalkLength L' t.1 = t.2.1 := by
    rw [hT₁]; intro t ht
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
    rfl
  have hcl' : wulffWalkSum L' = 0 := hsum'.trans hcl
  obtain ⟨hX₁, hSQ⟩ := wulff_walk_area_le v v T₁ L' hA₁ hnn' hdir₁ hlen₁ hcl'
  have hQx := wulffPolyShoelace_eq_mixed v T₁ hX₁
  have hY₁ : wulffPolyYSum T₁ = 0 := by
    rw [← hY, hT₁]; simp [wulffPolyYSum, List.map_map, Function.comp_def]
  have hdiagY : wulffPolyDiagY T₁ = wulffPolyDiagY T := by
    rw [hT₁]; simp [wulffPolyDiagY, List.map_map, Function.comp_def]
  have hEB : wulffWalkCrystEnergy w T L = wulffPolyMixed T₁ := by
    have e1 := wulff_walk_cryst_energy_facet w T hA hy hY L' (fun e he => by
      obtain ⟨t, ht, h⟩ := hdirT e he; exact ⟨t, ht, by rw [h]⟩)
    have e2 : wulffWalkEnergy w T L' = wulffPolyEnergy w T₁ := by
      simp only [wulffWalkEnergy, wulffPolyEnergy]
      rw [whq_support_congr T₁ T w hfy]
      congr 2
      rw [hT₁]; simp [List.map_map, Function.comp_def]
    rw [← henE, e1, e2, wulffPolyEnergy_eq_mixed w T₁ hX₁ hY₁]
  have hMk := wulff_polygon_minkowski T₁ hA₁ hX₁ hY₁ (by rw [hdiagY]; exact hWm)
  rw [hdiagY, ← hQyM, ← hQy, ← hEB, ← hEdef] at hMk
  rw [← hSdef] at hshS
  -- the deficit of the reduced walk is at most `D / Qy`
  have hδ : (wulffPolyShoelace v (wulffPolyEdgesX T₁) - wulffPolyShoelace v (wulffWalkEdges L')) *
      Qy ≤ D := by
    rw [hQx, hDdef]
    nlinarith [mul_le_mul_of_nonneg_right hshS hQy0.le]
  -- every vertex is near the frontier, up to `θ`
  have hθ : ∀ u ∈ wulffWalkVerts v L, ∀ θ > 0, ∃ q ∈ frontier Wc,
      ‖u - (c + (E / Qy) • q)‖ ≤ (5 * K₁ + 3 * a + 1) * sD + θ := by
    intro u hu θ hθ
    obtain ⟨q₀, hq₀, hu0⟩ := h1 u (subset_convexHull ℝ _ hu)
    obtain ⟨hηsq, hη0, haD⟩ := wcb_eta Qy D _ a sD θ hQy0 hD0 ha hsD hδ hθ
    rcases wulff_walk_runfree_vertex_slack v v T₁ L' hA₁ hnn' hdir₁ hlen₁ hcl'
        (a * sD + θ / 8) hη0 u (hsubV u hu) with hall | ⟨b, hb, hbw⟩
    · -- all vertices of the reduced walk are near `u`
      have hball : convexHull ℝ {u | u ∈ wulffWalkVerts v L} ⊆
          Metric.closedBall u (a * sD + θ / 8) :=
        convexHull_min (fun x hx => by
          rw [Metric.mem_closedBall, dist_eq_norm]; exact hall x (hsubV x hx))
          (convex_closedBall u _)
      have hb1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      obtain ⟨q, hq, hqu⟩ := wcb_frontier_near Wc c u q₀ (1, 0) (E / Qy)
        (2 * (K₁ * sD + (a * sD + θ / 8))) (θ / 2) hlam hq₀ (by rw [hb1]; exact one_pos)
        (by positivity) (fun q hq => by
          obtain ⟨k, hk, hkq⟩ := h2 q hq
          have hku := hball hk
          rw [Metric.mem_closedBall, dist_eq_norm] at hku
          have hcr := wcv_cross_abs_le (c + (E / Qy) • q - u) (1, 0)
          rw [hb1] at hcr ⊢
          have hn : ‖c + (E / Qy) • q - u‖ ≤ K₁ * sD + (a * sD + θ / 8) := by
            calc ‖c + (E / Qy) • q - u‖ = ‖(k - u) - (k - (c + (E / Qy) • q))‖ := by
                  congr 1; abel
              _ ≤ ‖k - u‖ + ‖k - (c + (E / Qy) • q)‖ := norm_sub_le _ _
              _ ≤ _ := by linarith
          linarith [(abs_le.1 hcr).2])
      refine ⟨q, hq, hqu.trans ?_⟩
      exact wcb_walk_arith K₁ a sD θ _ _ (K₁ * sD) hsD0 hθ.le rfl hu0 (by linarith)
    · -- `u` is near a supporting line of the reduced walk
      have hb0 : 0 < ‖b‖ := hη0.trans hb
      have hsl : ∀ x ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
          wulffPolyCross (x - u) b ≤ 3 * (a * sD + θ / 8) * ‖b‖ := by
        have hδb : wulffPolyShoelace v (wulffPolyEdgesX T₁) -
            wulffPolyShoelace v (wulffWalkEdges L') ≤ (a * sD + θ / 8) * ‖b‖ :=
          hηsq.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hb.le hη0.le)
        refine convexHull_min (fun x hx => ?_) (wcb_half_convex u b _)
        have := hbw x (hsubV x hx)
        show wulffPolyCross (x - u) b ≤ 3 * (a * sD + θ / 8) * ‖b‖
        nlinarith [mul_pos hη0 hb0]
      obtain ⟨q, hq, hqu⟩ := wcb_frontier_near Wc c u q₀ b (E / Qy)
        (3 * (a * sD + θ / 8) + 2 * (K₁ * sD)) (θ / 2) hlam hq₀ hb0 (by positivity)
        (fun q hq => by
          obtain ⟨k, hk, hkq⟩ := h2 q hq
          have e : wulffPolyCross (c + (E / Qy) • q - u) b =
              wulffPolyCross (k - u) b + wulffPolyCross (c + (E / Qy) • q - k) b := by
            simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          have hcr := wcv_cross_abs_le (c + (E / Qy) • q - k) b
          rw [norm_sub_rev] at hcr
          have h3 := hsl k hk
          have h4 : 2 * ‖k - (c + (E / Qy) • q)‖ * ‖b‖ ≤ 2 * (K₁ * sD) * ‖b‖ :=
            mul_le_mul_of_nonneg_right (by linarith) hb0.le
          rw [e]
          nlinarith [(abs_le.1 hcr).2])
      refine ⟨q, hq, hqu.trans ?_⟩
      exact wcb_walk_arith K₁ a sD θ _ _ (K₁ * sD) hsD0 hθ.le rfl hu0 le_rfl
  refine ⟨c, fun k hk => ?_, fun q hq => ?_, fun u hu => ?_⟩
  · obtain ⟨q, hq, h⟩ := h1 k hk
    exact ⟨q, hq, h.trans hK12⟩
  · obtain ⟨k, hk, h⟩ := h2 q hq
    exact ⟨k, hk, h.trans hK12⟩
  · exact wcb_attain hFcpt (fun q => ‖u - (c + (E / Qy) • q)‖) (by fun_prop) _ (hθ u hu)

/-! ### Part C: closed curves -/

/-- **Wulff stability for closed curves with explicit dilation, boundary form included, up to
`ε` (`wulff_curve_boundary_stable_eps`).** Setting of `wulff_curve_hull_stable`. There is `K > 0` such that for every closed curve `γ` with
absolutely continuous coordinates on `[0,1]`, `E_W(γ) ≤ E₀`, `2A(γ) > σ`, and every `ε > 0`, with
the explicit factor `λ = E_W(γ)/(2|W|)` and some translation `c`: every point of `γ([0,1])` is within
`K √D + ε` of `c + λW` and of a point `c + λq`, `q ∈ ∂W`, and every point of `c + λW` is within
`K √D + ε` of the convex hull of the curve, `D = E_W(γ)² − 2A(γ)·2|W|` (sup norm). -/
theorem wulff_curve_boundary_stable_eps (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (E₀ σ : ℝ) (hσ : 0 < σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ γ : ℝ → ℝ × ℝ,
      AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1 →
      AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1 → γ 0 = γ 1 →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ≤ E₀ →
      σ < wulffCurveArea2 γ →
      ∀ ε > 0, ∃ c : ℝ × ℝ,
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ‖γ s - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) + ε) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ∃ k ∈ convexHull ℝ (γ '' Icc (0 : ℝ) 1),
            ‖k - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) + ε) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T}),
          ‖γ s - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) + ε) := by
  obtain ⟨K₂, hK₂, hB⟩ := wulff_general_walk_boundary_stable w T hA hy hY hW hγ E₀ σ hσ
  obtain ⟨W, hWdef⟩ : ∃ S : Set (ℝ × ℝ), S = convexHull ℝ {u | u ∈ wulffPolyVerts w T} :=
    ⟨_, rfl⟩
  rw [← hWdef] at hB ⊢
  obtain ⟨Qy, hQydef⟩ : ∃ x : ℝ, x = wulffPolyShoelace w (wulffPolyEdgesY T) := ⟨_, rfl⟩
  rw [← hQydef] at hB
  have hQy0 : 0 < Qy := hQydef ▸ hW
  have hvolW : 2 * (volume W).toReal = Qy := by
    rw [hWdef, wulff_polygon_volume_eq w T hA hy hY hW, ENNReal.toReal_ofReal (by linarith),
      hQydef]
    ring
  rw [hvolW]
  have hhalf : wulffPolyHalfPlanes w T = W := by
    rw [hWdef]; exact wulff_halfplanes_eq_convexHull w T hA hy hY
  have hsupp : ∀ ψ, wulffSupportFn w T ψ = wulffSetSupport W ψ := by
    intro ψ; rw [wulff_support_fn_eq_sSup w T hA hy hY ψ, hhalf]
  have h0W : (0 : ℝ × ℝ) ∈ W := by
    rw [← hhalf]
    simp only [wulffPolyHalfPlanes, Set.mem_ofPred_eq]
    intro P Q t hT
    have ht : t ∈ T := by rw [hT]; simp
    rw [← wulff_support_fn_facet w T hA hy hY P Q t hT]
    have := hγ t ht
    simp only [wulffPolyCross, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_zero]
    exact this.le
  have hWcpt : IsCompact W := by
    rw [hWdef]; exact (List.finite_toSet (wulffPolyVerts w T)).isCompact_convexHull (𝕜 := ℝ)
  have hWb : Bornology.IsBounded W := hWcpt.isBounded
  have hfrW : frontier W ⊆ W := hWcpt.isClosed.frontier_subset
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hWb
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 h0W)
  have h23 : ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) → wulffWalkSum L = 0 →
      wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal) ≤
        wulffWalkSetEnergy W L ^ 2 := by
    intro v L hL hc
    rw [hvolW, ← hhalf, wulff_walk_set_energy_eq w T hA hy hY L, hQydef]
    exact wulff_general_walk_energy_sq v w w T L hA hy hY hW hL hc
  refine ⟨K₂ + R / Qy, by positivity, ?_⟩
  intro γ h1 h2 hcl hE hA2 ε hε
  have mesh := wca_mesh W hWb h0W h23 γ (deriv γ) (wca_continuousOn h1 h2) (wca_ftc h1 h2) hcl
  rw [hvolW] at mesh
  set E := wulffCurveEnergy W γ with hEdef
  set A2 := wulffCurveArea2 γ with hA2def
  set G := ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ with hGdef
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  obtain ⟨Kt, hKt⟩ : ∃ x : ℝ, x = K₂ + R / Qy := ⟨_, rfl⟩
  rw [← hKt]
  have hKt0 : 0 < Kt := by rw [hKt]; positivity
  obtain ⟨τ, hτdef⟩ : ∃ x : ℝ, x = (ε / (2 * Kt)) ^ 2 := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτdef]; positivity
  have hsτ : Kt * Real.sqrt τ = ε / 2 := by
    rw [hτdef, Real.sqrt_sq (by positivity)]
    calc Kt * (ε / (2 * Kt)) = ε / 2 * (Kt / Kt) := by ring
      _ = ε / 2 := by rw [div_self hKt0.ne', mul_one]
  obtain ⟨τ₀, hτ₀def⟩ : ∃ x : ℝ, x = min (A2 - σ) (τ / (Qy + 1)) := ⟨_, rfl⟩
  have hτ₀ : 0 < τ₀ := by
    rw [hτ₀def]; exact lt_min (by linarith) (by positivity)
  have hτ₀1 : τ₀ ≤ A2 - σ := hτ₀def ▸ min_le_left _ _
  have hτ₀2 : τ₀ ≤ τ / (Qy + 1) := hτ₀def ▸ min_le_right _ _
  obtain ⟨η, hηdef⟩ : ∃ x : ℝ, x = τ₀ / (4 * (G + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have hηG : 2 * η * G ≤ τ₀ / 2 := by
    have e : η * (4 * (G + 1)) = τ₀ := by rw [hηdef]; exact div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨N, hN⟩ := mesh η hη
  have hunif := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (wca_continuousOn h1 h2))
  obtain ⟨δu, hδu, hδuγ⟩ := hunif (ε / 2) (by positivity)
  obtain ⟨N', hN'⟩ := exists_nat_gt (1 / δu)
  set n : ℕ := max N (N' + 1) with hndef
  have hnN : N ≤ n := le_max_left _ _
  have hnN' : N' + 1 ≤ n := le_max_right _ _
  have hnpos : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (Nat.le_add_left 1 N') hnN'
    linarith
  have hinv : 1 / (n : ℝ) < δu := by
    have h1' : (N' : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self N') hnN'
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hδu] at hN'
    nlinarith
  obtain ⟨e0, e1, -, e3⟩ := hN n hnN
  -- the inscribed walk
  set f : ℕ → ℝ × ℝ := fun k => γ ((k : ℝ) / n) with hfdef
  have hf0 : f 0 = γ 0 := by simp [f]
  have hfn : f n = γ 1 := by simp only [f]; rw [div_self hnpos.ne']
  set L : List (ℝ × ℝ) := (List.range' 0 n).map fun k => wcvEntry (f (k + 1) - f k) with hLdef
  have hedges : wulffWalkEdges L = (List.range' 0 n).map fun k => f (k + 1) - f k := by
    simp only [wulffWalkEdges, L, List.map_map]
    congr 1
    funext k
    exact wcv_entry_vec _
  have hLnn : ∀ e ∈ L, 0 ≤ e.2 := by
    intro e he
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 he
    exact norm_nonneg _
  have hLclosed : wulffWalkSum L = 0 := by
    rw [wulffWalkSum, hedges, wcv_list_sum]
    simp only [zero_add]
    rw [Finset.sum_range_sub f n, hfn, hf0, hcl, sub_self]
  have hS : wulffPolyShoelace (f 0) (wulffWalkEdges L) = wulffCurveMeshArea2 γ n := by
    rw [hedges, wcv_shoelace]; simp only [zero_add]; rfl
  have hen : wulffWalkCrystEnergy w T L = wulffCurveMeshEnergy W γ n := by
    rw [wulffWalkCrystEnergy, List.map_map]
    rw [show ((fun e : ℝ × ℝ => e.2 * wulffSupportFn w T e.1) ∘
        fun k => wcvEntry (f (k + 1) - f k)) = fun k => wulffSetSupportVec W (f (k + 1) - f k)
        from funext fun k => by
          simp only [Function.comp_apply]; rw [hsupp]; exact wcv_entry_energy W _]
    rw [wcv_list_sum]; simp only [zero_add]; rfl
  have hEn : wulffCurveMeshEnergy W γ n ≤ E := e1
  have hSn : |wulffCurveMeshArea2 γ n - A2| ≤ 2 * η * G := e3
  have hSlo := (abs_le.1 hSn).1
  have hσS : σ ≤ wulffPolyShoelace (f 0) (wulffWalkEdges L) := by rw [hS]; linarith
  have hWn := wulff_general_walk_energy_sq (f 0) w w T L hA hy hY hW hLnn hLclosed
  rw [hS, hen, ← hQydef] at hWn
  obtain ⟨c, hc1, hc2, hc3⟩ := hB (f 0) L hLnn hLclosed (by rw [hen]; linarith) hσS
  rw [hen, hS] at hc1 hc2 hc3
  -- the deficit of the inscribed polygon and the energy gap
  have k3 : 2 * η * G * Qy ≤ τ := by
    have : 2 * η * G ≤ τ / (Qy + 1) := by linarith
    calc 2 * η * G * Qy ≤ τ / (Qy + 1) * Qy := mul_le_mul_of_nonneg_right this hQy0.le
      _ ≤ τ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
  have k2 : (A2 - 2 * η * G) * Qy ≤ wulffCurveMeshArea2 γ n * Qy :=
    mul_le_mul_of_nonneg_right (by linarith) hQy0.le
  have hDn : wulffCurveMeshEnergy W γ n ^ 2 - wulffCurveMeshArea2 γ n * Qy ≤
      (E ^ 2 - A2 * Qy) + τ := by
    have k1 : wulffCurveMeshEnergy W γ n ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ e0 hEn 2
    nlinarith
  have hgap : E - wulffCurveMeshEnergy W γ n ≤ Real.sqrt (E ^ 2 - A2 * Qy) + Real.sqrt τ := by
    have hsq : (E - wulffCurveMeshEnergy W γ n) ^ 2 ≤ (E ^ 2 - A2 * Qy) + τ := by
      nlinarith [mul_nonneg e0 (sub_nonneg.2 hEn)]
    exact ((le_abs_self _).trans (Real.abs_le_sqrt hsq)).trans (whq_sqrt_add _ _ hτ.le)
  have hroot : Real.sqrt (wulffCurveMeshEnergy W γ n ^ 2 - wulffCurveMeshArea2 γ n * Qy) ≤
      Real.sqrt (E ^ 2 - A2 * Qy) + Real.sqrt τ :=
    (Real.sqrt_le_sqrt hDn).trans (whq_sqrt_add _ _ hτ.le)
  have hsτ' : (K₂ + R / Qy) * Real.sqrt τ = ε / 2 := by rw [← hKt]; exact hsτ
  have hdil : ∀ q ∈ W, ‖(wulffCurveMeshEnergy W γ n / Qy - E / Qy) • q‖ ≤
      R / Qy * (Real.sqrt (E ^ 2 - A2 * Qy) + Real.sqrt τ) := fun q hq =>
    wcb_dil E _ Qy R _ _ q hQy0 (hR q hq) hEn hgap
  have hfin : ∀ (x y : ℝ), x ≤ K₂ * Real.sqrt (wulffCurveMeshEnergy W γ n ^ 2 -
      wulffCurveMeshArea2 γ n * Qy) →
      y ≤ R / Qy * (Real.sqrt (E ^ 2 - A2 * Qy) + Real.sqrt τ) →
      x + y ≤ Kt * Real.sqrt (E ^ 2 - A2 * Qy) + ε / 2 := by
    intro x y hx hy
    rw [hKt]
    exact wcb_fin_arith K₂ (R / Qy) _ _ _ x y ε hK₂.le hroot hsτ' hx hy
  have hvmem : ∀ j : ℕ, j ≤ n → f j ∈ wulffWalkVerts (f 0) L := by
    intro j hj
    rw [hLdef, whq_mesh_verts f 0 n]
    exact List.mem_map.2 ⟨j, List.mem_range'_1.2 ⟨Nat.zero_le _, by omega⟩, rfl⟩
  -- a mesh point next to `γ s`
  have hmesh : ∀ s ∈ Icc (0 : ℝ) 1, ∃ j : ℕ, j ≤ n ∧ ‖γ s - f j‖ < ε / 2 := by
    intro s hs
    obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = ⌊s * n⌋₊ := ⟨_, rfl⟩
    have hsn0 : 0 ≤ s * n := mul_nonneg hs.1 hnpos.le
    have hsn1 : s * n ≤ n := mul_le_of_le_one_left hnpos.le hs.2
    have hj1 : (j : ℝ) ≤ s * n := by rw [hjdef]; exact Nat.floor_le hsn0
    have hj2 : s * n < j + 1 := by rw [hjdef]; exact Nat.lt_floor_add_one _
    have hjn : j ≤ n := by exact_mod_cast hj1.trans hsn1
    refine ⟨j, hjn, ?_⟩
    have hjI : (j : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one hnpos]; exact_mod_cast hjn⟩
    have hdist : dist s ((j : ℝ) / n) < δu := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : (j : ℝ) / n ≤ s := by rw [div_le_iff₀ hnpos]; linarith
        linarith [hδu]
      · have : s - (j : ℝ) / n < 1 / n := by
          rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hnpos]; linarith
        linarith
    have := hδuγ s hs _ hjI hdist
    rwa [dist_eq_norm] at this
  have hsplit : ∀ (x : ℝ × ℝ) (q : ℝ × ℝ), x - (c + (E / Qy) • q) =
      (x - (c + (wulffCurveMeshEnergy W γ n / Qy) • q)) +
        (wulffCurveMeshEnergy W γ n / Qy - E / Qy) • q := by
    intro x q; rw [sub_smul]; abel
  refine ⟨c, fun s hs => ?_, fun q hq => ?_, fun s hs => ?_⟩
  · obtain ⟨j, hjn, hγj⟩ := hmesh s hs
    obtain ⟨q, hq, hfq⟩ := hc1 (f j) (subset_convexHull ℝ _ (hvmem j hjn))
    refine ⟨q, hq, ?_⟩
    have hfin' := hfin _ _ hfq (hdil q hq)
    calc ‖γ s - (c + (E / Qy) • q)‖ =
          ‖(γ s - f j) + (f j - (c + (E / Qy) • q))‖ := by congr 1; abel
      _ ≤ ‖γ s - f j‖ + ‖f j - (c + (E / Qy) • q)‖ := norm_add_le _ _
      _ ≤ ‖γ s - f j‖ + (‖f j - (c + (wulffCurveMeshEnergy W γ n / Qy) • q)‖ +
            ‖(wulffCurveMeshEnergy W γ n / Qy - E / Qy) • q‖) := by
          rw [hsplit]; exact add_le_add le_rfl (norm_add_le _ _)
      _ ≤ _ := by linarith
  · obtain ⟨k, hk, hkq⟩ := hc2 q hq
    refine ⟨k, convexHull_mono (fun u hu => ?_) hk, ?_⟩
    · have hu' : u ∈ wulffWalkVerts (f 0) L := hu
      rw [hLdef, whq_mesh_verts f 0 n] at hu'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu'
      have hj' := List.mem_range'_1.1 hj
      refine ⟨(j : ℝ) / n, ⟨by positivity, ?_⟩, rfl⟩
      rw [div_le_one hnpos]; exact_mod_cast (by omega : j ≤ n)
    · have hfin' := hfin _ _ hkq (hdil q hq)
      calc ‖k - (c + (E / Qy) • q)‖ ≤ ‖k - (c + (wulffCurveMeshEnergy W γ n / Qy) • q)‖ +
            ‖(wulffCurveMeshEnergy W γ n / Qy - E / Qy) • q‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ _ := by linarith
  · obtain ⟨j, hjn, hγj⟩ := hmesh s hs
    obtain ⟨q, hq, hfq⟩ := hc3 (f j) (hvmem j hjn)
    refine ⟨q, hq, ?_⟩
    have hfin' := hfin _ _ hfq (hdil q (hfrW hq))
    calc ‖γ s - (c + (E / Qy) • q)‖ =
          ‖(γ s - f j) + (f j - (c + (E / Qy) • q))‖ := by congr 1; abel
      _ ≤ ‖γ s - f j‖ + ‖f j - (c + (E / Qy) • q)‖ := norm_add_le _ _
      _ ≤ ‖γ s - f j‖ + (‖f j - (c + (wulffCurveMeshEnergy W γ n / Qy) • q)‖ +
            ‖(wulffCurveMeshEnergy W γ n / Qy - E / Qy) • q‖) := by
          rw [hsplit]; exact add_le_add le_rfl (norm_add_le _ _)
      _ ≤ _ := by linarith

/-- **Wulff stability for closed curves, exact form (`wulff_curve_boundary_stable`).** `wulff_curve_boundary_stable_eps` without `ε`: there is
`K > 0` such that every closed curve `γ` with absolutely continuous coordinates on `[0,1]`,
`E_W(γ) ≤ E₀` and `2A(γ) > σ` has a translation `c` with, for `λ = E_W(γ)/(2|W|)`: every point of
`γ([0,1])` within `K √D` of `c + λW`, every point of `c + λW` within `K √D` of the convex hull of the
curve, and every point of `γ([0,1])` within `K √D` of `c + λ ∂W = ∂(c + λW)`,
`D = E_W(γ)² − 2A(γ)·2|W|` (sup norm). Compactness of the translations removes `ε`. -/
theorem wulff_curve_boundary_stable (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (E₀ σ : ℝ) (hσ : 0 < σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ γ : ℝ → ℝ × ℝ,
      AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1 →
      AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1 → γ 0 = γ 1 →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ≤ E₀ →
      σ < wulffCurveArea2 γ →
      ∃ c : ℝ × ℝ,
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ‖γ s - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal))) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ∃ k ∈ convexHull ℝ (γ '' Icc (0 : ℝ) 1),
            ‖k - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal))) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T}),
          ‖γ s - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal))) := by
  obtain ⟨K, hK, h⟩ := wulff_curve_boundary_stable_eps w T hA hy hY hW hγ E₀ σ hσ
  refine ⟨K, hK, fun γ h1 h2 hcl hE hA2 => ?_⟩
  obtain ⟨W, hWdef⟩ : ∃ S : Set (ℝ × ℝ), S = convexHull ℝ {u | u ∈ wulffPolyVerts w T} :=
    ⟨_, rfl⟩
  rw [← hWdef] at h hE ⊢
  have hWcpt : IsCompact W := by
    rw [hWdef]; exact (List.finite_toSet (wulffPolyVerts w T)).isCompact_convexHull (𝕜 := ℝ)
  have hFcpt : IsCompact (frontier W) :=
    hWcpt.of_isClosed_subset isClosed_frontier hWcpt.isClosed.frontier_subset
  have hHcpt : IsCompact (convexHull ℝ (γ '' Icc (0 : ℝ) 1)) :=
    wcb_hull_compact (isCompact_Icc.image_of_continuousOn (wca_continuousOn h1 h2))
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hWcpt.isBounded
  have hγ' := h γ h1 h2 hcl hE hA2
  obtain ⟨lam, hlam⟩ : ∃ x : ℝ, x = wulffCurveEnergy W γ / (2 * (volume W).toReal) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ x : ℝ, x = K * Real.sqrt (wulffCurveEnergy W γ ^ 2 -
      wulffCurveArea2 γ * (2 * (volume W).toReal)) := ⟨_, rfl⟩
  rw [← hlam, ← hr] at hγ'
  rw [← hlam, ← hr]
  choose c hc using fun m : ℕ => hγ' (1 / ((m : ℝ) + 1)) (by positivity)
  have hcb : ∀ m, c m ∈ Metric.closedBall (0 : ℝ × ℝ) (‖γ 0‖ + (r + 1) + |lam| * R) := by
    intro m
    obtain ⟨q, hq, hq0⟩ := (hc m).1 0 ⟨le_refl 0, zero_le_one⟩
    rw [mem_closedBall_zero_iff]
    have h1m : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hlq : ‖lam • q‖ ≤ |lam| * R := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hR q hq) (abs_nonneg _)
    calc ‖c m‖ = ‖γ 0 - (γ 0 - (c m + lam • q)) - lam • q‖ := by congr 1; abel
      _ ≤ ‖γ 0 - (γ 0 - (c m + lam • q))‖ + ‖lam • q‖ := norm_sub_le _ _
      _ ≤ ‖γ 0‖ + ‖γ 0 - (c m + lam • q)‖ + ‖lam • q‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  obtain ⟨c₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℝ × ℝ) _).tendsto_subseq hcb
  have hclose := wcb_close c c₀ φ hφ hlim
  have hshift : ∀ (x y : ℝ × ℝ) (m : ℕ), ‖x - (c₀ + y)‖ ≤ ‖x - (c (φ m) + y)‖ + ‖c (φ m) - c₀‖ := by
    intro x y m
    calc ‖x - (c₀ + y)‖ = ‖(x - (c (φ m) + y)) + (c (φ m) - c₀)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  refine ⟨c₀, fun s hs => ?_, fun q hq => ?_, fun s hs => ?_⟩
  · refine wcb_attain hWcpt (fun q => ‖γ s - (c₀ + lam • q)‖) (by fun_prop) r fun θ hθ => ?_
    obtain ⟨m, hm⟩ := hclose θ hθ
    obtain ⟨q, hq, hqs⟩ := (hc (φ m)).1 s hs
    exact ⟨q, hq, (hshift _ _ m).trans (by linarith)⟩
  · refine wcb_attain hHcpt (fun k => ‖k - (c₀ + lam • q)‖) (by fun_prop) r fun θ hθ => ?_
    obtain ⟨m, hm⟩ := hclose θ hθ
    obtain ⟨k, hk, hkq⟩ := (hc (φ m)).2.1 q hq
    exact ⟨k, hk, (hshift _ _ m).trans (by linarith)⟩
  · refine wcb_attain hFcpt (fun q => ‖γ s - (c₀ + lam • q)‖) (by fun_prop) r fun θ hθ => ?_
    obtain ⟨m, hm⟩ := hclose θ hθ
    obtain ⟨q, hq, hqs⟩ := (hc (φ m)).2.2 s hs
    exact ⟨q, hq, (hshift _ _ m).trans (by linarith)⟩

/-- **Equality case of the Wulff inequality for closed curves (SF-09.18).** Setting of `wulff_general_walk_hull_stable`.
If a closed curve `γ` with absolutely continuous coordinates on `[0,1]` and `2A(γ) > 0` attains
equality in the Wulff inequality, `E_W(γ)² ≤ 2A(γ)·2|W|` (the reverse inequality always holds), then
for `λ = E_W(γ)/(2|W|)` and some `c` the convex hull of `γ([0,1])` is exactly `c + λW` and every
point of the curve lies on `c + λ ∂W = ∂(c + λW)`. -/
theorem wulff_curve_equality (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) :
    ∀ γ : ℝ → ℝ × ℝ,
      AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1 →
      AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1 → γ 0 = γ 1 →
      0 < wulffCurveArea2 γ →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 ≤
        wulffCurveArea2 γ * (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal) →
      ∃ c : ℝ × ℝ,
        convexHull ℝ (γ '' Icc (0 : ℝ) 1) =
            (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) ''
              (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          γ s ∈ (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) ''
              frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) := by
  intro γ h1 h2 hcl hA0 hD
  obtain ⟨W, hWdef⟩ : ∃ S : Set (ℝ × ℝ), S = convexHull ℝ {u | u ∈ wulffPolyVerts w T} :=
    ⟨_, rfl⟩
  have hWconv : Convex ℝ W := hWdef ▸ convex_convexHull ℝ _
  obtain ⟨K, -, h⟩ := wulff_curve_boundary_stable w T hA hy hY hW hγ
    (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ) (wulffCurveArea2 γ / 2)
    (by positivity)
  obtain ⟨c, hc1, hc2, hc3⟩ := h γ h1 h2 hcl le_rfl (by linarith)
  rw [← hWdef] at hc1 hc2 hc3 hD ⊢
  have h0 : Real.sqrt (wulffCurveEnergy W γ ^ 2 - wulffCurveArea2 γ * (2 * (volume W).toReal)) =
      0 := Real.sqrt_eq_zero'.2 (by linarith)
  rw [h0, mul_zero] at hc1 hc2 hc3
  obtain ⟨lam, hlam⟩ : ∃ x : ℝ, x = wulffCurveEnergy W γ / (2 * (volume W).toReal) := ⟨_, rfl⟩
  rw [← hlam] at hc1 hc2 hc3 ⊢
  refine ⟨c, Set.Subset.antisymm ?_ ?_, fun s hs => ?_⟩
  · refine convexHull_min ?_ (wcb_affine_convex hWconv c lam)
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨q, hq, hz⟩ := hc1 s hs
    exact ⟨q, hq, (sub_eq_zero.1 (norm_le_zero_iff.1 hz)).symm⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨k, hk, hz⟩ := hc2 q hq
    show c + lam • q ∈ _
    rw [← sub_eq_zero.1 (norm_le_zero_iff.1 hz)]
    exact hk
  · obtain ⟨q, hq, hz⟩ := hc3 s hs
    exact ⟨q, hq, (sub_eq_zero.1 (norm_le_zero_iff.1 hz)).symm⟩

/-- **Wulff stability for closed Lipschitz curves, exact form (`wulff_curve_boundary_stable_lipschitz`).** `wulff_curve_boundary_stable` for closed
curves Lipschitz on `[0,1]` (in particular piecewise C¹ closed curves). -/
theorem wulff_curve_boundary_stable_lipschitz (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (E₀ σ : ℝ) (hσ : 0 < σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (γ : ℝ → ℝ × ℝ) (Kγ : NNReal), LipschitzOnWith Kγ γ (Icc 0 1) →
      γ 0 = γ 1 →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ≤ E₀ →
      σ < wulffCurveArea2 γ →
      ∃ c : ℝ × ℝ,
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ‖γ s - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal))) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ∃ k ∈ convexHull ℝ (γ '' Icc (0 : ℝ) 1),
            ‖k - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal))) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T}),
          ‖γ s - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal))) := by
  obtain ⟨K, hK, h⟩ := wulff_curve_boundary_stable w T hA hy hY hW hγ E₀ σ hσ
  refine ⟨K, hK, fun γ Kγ hlip hcl hE hA2 => ?_⟩
  obtain ⟨h1, h2⟩ := wca_absCont_of_lipschitz hlip
  exact h γ h1 h2 hcl hE hA2

/-- **Equality case for closed Lipschitz curves (`wulff_curve_equality_lipschitz`).** SF-09.18 for closed curves Lipschitz
on `[0,1]`. -/
theorem wulff_curve_equality_lipschitz (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) :
    ∀ (γ : ℝ → ℝ × ℝ) (Kγ : NNReal), LipschitzOnWith Kγ γ (Icc 0 1) → γ 0 = γ 1 →
      0 < wulffCurveArea2 γ →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 ≤
        wulffCurveArea2 γ * (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal) →
      ∃ c : ℝ × ℝ,
        convexHull ℝ (γ '' Icc (0 : ℝ) 1) =
            (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) ''
              (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          γ s ∈ (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) ''
              frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) := by
  intro γ Kγ hlip hcl hA0 hD
  obtain ⟨h1, h2⟩ := wca_absCont_of_lipschitz hlip
  exact wulff_curve_equality w T hA hy hY hW hγ γ h1 h2 hcl hA0 hD

end Coelestis.Surface
