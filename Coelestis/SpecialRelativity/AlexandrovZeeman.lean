import CoelestisShared.Physlib.Relativity

/-!
# SR-12 · Alexandrov–Zeeman theorem: causal automorphisms of Minkowski space (proof)

Proofs of the statements in `CoelestisStatements/SpecialRelativity/AlexandrovZeeman.lean`, under the
same names. Catalogue id SR-12. Spacetime is Physlib's `Lorentz.Vector d` (`1 + d` dimensions,
signature `(+, -, …, -)`), and the causal order is Physlib's `causallyFollows x y`
(`y - x` future-pointing timelike or null, or zero).

**Proof sketch.**
1. *Conformal maps are causal automorphisms.* `(c Λ y + a) − (c Λ x + a) = c Λ (y − x)`; a factor
   `c > 0` scales the Minkowski square by `c²` and the time component by `c`, and an orthochronous
   Lorentz map preserves the closed future cone (Physlib's `causallyFollows_zero_smul_iff`).
2. *Null separation is order-theoretic* (`d ≥ 1`). If `y − x` is future null and `z` lies in the
   causal diamond `J⁺(x) ∩ J⁻(y)`, the reverse triangle inequality for `z − x`, `y − z` is the
   equality `0 = 0 + 0`, and its equality case (Physlib) makes `z − x` a multiple of `y − x`: the
   diamond is a segment, totally ordered. If `y − x` is timelike with gap
   `δ = (y − x)⁰ − ‖(y − x)_spatial‖ > 0`, the points `x + (y − x)/2 ± (δ/4) e₁` lie in the diamond
   and are spacelike separated. So a causal automorphism preserves null separation both ways.
3. *Null lines and parallels.* Three pairwise null-separated events lie on one null line (two
   orthogonal null vectors are parallel). If every point of a null line `p + ℝ k₁` is null separated
   from some point of a disjoint null line `q + ℝ k₂`, then `k₂ ∥ k₁`: otherwise the point
   `p + s₀ k₁` with `⟪p + s₀ k₁ − q, k₂⟫ = 0` would be null separated from the whole second line,
   hence on it.
4. *Additivity on non-orthogonal null pairs.* Let `h` preserve null separation and fix `0`, and
   let `u`, `v` be null with `⟪u, v⟫ ≠ 0`. The lines `ℝ v` and `u + ℝ v` satisfy the test of step 3,
   and so do their images, so `h (u + v) − h u ∥ h v`; symmetrically `h (u + v) − h v ∥ h u`. As
   `⟪h u, h v⟫ ≠ 0`, `h (u + v) = h u + h v`.
5. *Additivity along a null line* (`d ≥ 2`). For null `k = k⁰ e₀ + κ` choose a spatial `n ⊥ κ`
   with `⟪n, n⟫ = −(k⁰)²` (this needs a second spatial direction) and set `k̃ = 2 k⁰ e₀ − k`. Then
   `t k + t k̃ = t (k⁰ e₀ + n) + t (k⁰ e₀ − n)` with all four vectors null and all relevant products
   nonzero, so step 4 for `h` and for its shift `x ↦ h (s k + x) − h (s k)` gives
   `h (s k + t k) = h (s k) + h (t k)`.
6. *Additivity.* Every vector is a sum of null vectors (`e₀ = ½(e₀ + e₁) + ½(e₀ − e₁)`, …); an
   induction over such sums, applied to all shifts of `h` at once, gives `h (x + y) = h x + h y`.
7. *Homogeneity.* For an additive causal automorphism `h`, `h (q x) = q h x` for rational `q`;
   for real `c` and future causal `x`, `±(h (c x) − c h x)` are limits of future causal vectors
   `h ((c − q) x)`, so the difference is zero; every vector is a difference of future causal ones.
8. *Linear case* (`d ≥ 1`). A linear causal automorphism `L` maps null vectors to null vectors.
   Writing `v = t e₀ + s` with `s⁰ = 0` and `r = ‖s_spatial‖`, the null vectors `r e₀ ± s` give
   `⟪L v, L v⟫ = a ⟪v, v⟫` with `a = ⟪L e₀, L e₀⟫ > 0`; by polarization `L / √a` preserves the
   Minkowski product, so its matrix lies in Physlib's `LorentzGroup d`, and it is orthochronous.
9. *Assembly.* `g x = f x − f 0` is a causal automorphism fixing `0`; steps 2, 6 and 7 make it
   linear, and step 8 gives `g = c Λ`.
-/

namespace Coelestis.SpecialRelativity

open Lorentz.Vector

variable {d : ℕ}

/-! ### Preliminaries on the future cone -/

/-- A nonnegative multiple of a future causal vector is future causal. -/
theorem causallyFollows_zero_smul_of_nonneg {u : Lorentz.Vector d} (hu : causallyFollows 0 u)
    {s : ℝ} (hs : 0 ≤ s) : causallyFollows 0 (s • u) := by
  obtain ⟨h1, h2⟩ := causallyFollows_zero_iff.mp hu
  refine causallyFollows_zero_iff.mpr ⟨?_, ?_⟩
  · rw [minkowskiProduct_smul_self]; positivity
  · show 0 ≤ (s • u) (Sum.inl 0)
    rw [apply_smul]; exact mul_nonneg hs h2

/-- A positive multiple of a vector is future causal iff the vector is. -/
theorem causallyFollows_zero_smul_iff_of_pos {c : ℝ} (hc : 0 < c) (u : Lorentz.Vector d) :
    causallyFollows 0 (c • u) ↔ causallyFollows 0 u := by
  refine ⟨fun h => ?_, fun h => causallyFollows_zero_smul_of_nonneg h hc.le⟩
  have := causallyFollows_zero_smul_of_nonneg h (inv_nonneg.mpr hc.le)
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this

/-- Future-lightlike separation (including `y = x`) as a Minkowski condition. -/
theorem mem_futureLightConeBoundary_iff (x y : Lorentz.Vector d) :
    y ∈ futureLightConeBoundary x ↔ causallyFollows x y ∧ ⟪y - x, y - x⟫ₘ = 0 := by
  rw [Minkowski.causallyFollows_iff_displacement, causallyFollows_zero_iff]
  simp only [futureLightConeBoundary, Set.mem_ofPred_eq, lightLike_iff_norm_sq_zero]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1.ge, h2⟩, h1⟩
  · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩

/-- If two future causal vectors add up to a null vector, the first is a multiple of the sum. -/
theorem exists_eq_smul_of_add_null {a b : Lorentz.Vector d} (ha : causallyFollows 0 a)
    (hb : causallyFollows 0 b) (hnull : ⟪a + b, a + b⟫ₘ = 0) : ∃ α : ℝ, a = α • (a + b) := by
  have tri := sqrt_add_sqrt_le_sqrt_add_of_causallyFollows ha hb
  rw [hnull, Real.sqrt_zero] at tri
  have sa : √⟪a, a⟫ₘ = 0 :=
    le_antisymm (by linarith [Real.sqrt_nonneg ⟪b, b⟫ₘ]) (Real.sqrt_nonneg _)
  have sb : √⟪b, b⟫ₘ = 0 :=
    le_antisymm (by linarith [Real.sqrt_nonneg ⟪a, a⟫ₘ]) (Real.sqrt_nonneg _)
  have heq : √⟪a + b, a + b⟫ₘ = √⟪a, a⟫ₘ + √⟪b, b⟫ₘ := by rw [hnull, sa, sb]; simp
  obtain ⟨μ, hμ, h | h⟩ := (minkowskiProduct_eq_iff_of_causallyFollows ha hb).mp
    ((sqrt_add_eq_iff_of_causallyFollows ha hb).mp heq)
  · refine ⟨(1 + μ)⁻¹, ?_⟩
    have h1 : a + b = (1 + μ) • a := by rw [h, add_smul, one_smul]
    rw [h1, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  · refine ⟨μ / (1 + μ), ?_⟩
    have h1 : a + b = (1 + μ) • b := by rw [h, add_smul, one_smul, add_comm]
    rw [h1, smul_smul, div_mul_cancel₀ _ (by positivity), h]

/-! ### Lightlike separation is determined by the causal order -/

/-- `y` is on the future light cone of `x` iff `y` causally follows `x` and the causal diamond
between them is totally ordered (needs at least one spatial dimension). -/
theorem mem_futureLightConeBoundary_iff_chain (hd : 1 ≤ d) (x y : Lorentz.Vector d) :
    y ∈ futureLightConeBoundary x ↔ causallyFollows x y ∧
      ∀ z ∈ causalDiamond x y, ∀ w ∈ causalDiamond x y, causallyFollows z w ∨ causallyFollows w z := by
  rw [mem_futureLightConeBoundary_iff]
  constructor
  · rintro ⟨hxy, hnull⟩
    refine ⟨hxy, ?_⟩
    have hseg : ∀ z ∈ causalDiamond x y, ∃ α : ℝ, z - x = α • (y - x) := by
      rintro z ⟨hxz, hzy⟩
      have h := exists_eq_smul_of_add_null (causallyFollows_zero_sub hxz)
        (causallyFollows_zero_sub hzy) (by rw [sub_add_sub_cancel']; exact hnull)
      rwa [sub_add_sub_cancel'] at h
    have hu := causallyFollows_zero_sub hxy
    intro z hz w hw
    obtain ⟨α, hα⟩ := hseg z hz
    obtain ⟨β, hβ⟩ := hseg w hw
    rcases le_total α β with h | h
    · left
      rw [Minkowski.causallyFollows_iff_displacement]
      have : w - z = (β - α) • (y - x) := by
        rw [sub_smul, ← hα, ← hβ]; abel
      rw [this]; exact causallyFollows_zero_smul_of_nonneg hu (sub_nonneg.mpr h)
    · right
      rw [Minkowski.causallyFollows_iff_displacement]
      have : z - w = (α - β) • (y - x) := by
        rw [sub_smul, ← hα, ← hβ]; abel
      rw [this]; exact causallyFollows_zero_smul_of_nonneg hu (sub_nonneg.mpr h)
  · rintro ⟨hxy, hchain⟩
    refine ⟨hxy, ?_⟩
    set u := y - x with hu_def
    have hu := causallyFollows_zero_sub hxy
    have hle := norm_spatialPart_le_timeComponent_of_causallyFollows hu
    have hq := minkowskiProduct_self_eq_sq_sub u
    by_contra hne
    have hlt : ‖u.spatialPart‖ < u.timeComponent := by
      refine lt_of_le_of_ne hle fun h => hne ?_
      rw [hq, h]; ring
    set δ := u.timeComponent - ‖u.spatialPart‖ with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    set e : Lorentz.Vector d := basis (Sum.inr ⟨0, hd⟩) with he
    have he_t : e.timeComponent = 0 := by simp [he]
    have he_s : ‖e.spatialPart‖ = 1 := by
      have : e.spatialPart = EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1 := by
        ext i; simp [he, basis_apply, PiLp.single_apply, eq_comm]
      rw [this, PiLp.norm_single, norm_one]
    have hsp : ∀ (s t : ℝ) (v w : Lorentz.Vector d),
        (s • v + t • w).spatialPart = s • v.spatialPart + t • w.spatialPart := by
      intro s t v w; ext i; simp
    have htp : ∀ (s t : ℝ) (v w : Lorentz.Vector d),
        (s • v + t • w).timeComponent = s * v.timeComponent + t * w.timeComponent := by
      intro s t v w; simp
    -- membership of `x + u/2 + σ e` in the diamond for `|σ| ≤ δ/4`
    have hcone : ∀ σ : ℝ, |σ| ≤ δ / 4 → causallyFollows 0 ((1 / 2 : ℝ) • u + σ • e) := by
      intro σ hσ
      have h0 : (0 : Lorentz.Vector d) = (0 : ℝ) • (0 : Lorentz.Vector d) + (0 : ℝ) • 0 := by simp
      rw [← sub_zero ((1 / 2 : ℝ) • u + σ • e), ← Minkowski.causallyFollows_iff_displacement,
        Minkowski.causallyFollows_iff_norm, sub_zero, hsp, htp, he_t]
      calc ‖(1 / 2 : ℝ) • u.spatialPart + σ • e.spatialPart‖
          ≤ ‖(1 / 2 : ℝ) • u.spatialPart‖ + ‖σ • e.spatialPart‖ := norm_add_le _ _
        _ = 1 / 2 * ‖u.spatialPart‖ + |σ| := by
          rw [norm_smul, norm_smul, he_s, Real.norm_eq_abs, Real.norm_eq_abs]; norm_num
        _ ≤ 1 / 2 * u.timeComponent + σ * 0 := by rw [hδ] at hσ; linarith
    have hmem : ∀ σ : ℝ, |σ| ≤ δ / 4 → x + ((1 / 2 : ℝ) • u + σ • e) ∈ causalDiamond x y := by
      intro σ hσ
      refine ⟨?_, ?_⟩
      · rw [Minkowski.causallyFollows_iff_displacement, add_sub_cancel_left]
        exact hcone σ hσ
      · rw [Minkowski.causallyFollows_iff_displacement]
        have : y - (x + ((1 / 2 : ℝ) • u + σ • e)) = (1 / 2 : ℝ) • u + (-σ) • e := by
          rw [hu_def]; module
        rw [this]; exact hcone (-σ) (by rwa [abs_neg])
    have hσ : |δ / 4| ≤ δ / 4 := by rw [abs_of_pos (by positivity)]
    have hσ' : |-(δ / 4)| ≤ δ / 4 := by rwa [abs_neg]
    have hnot : ∀ σ : ℝ, σ ≠ 0 → ¬ causallyFollows 0 (σ • e) := by
      intro σ hσ0 h
      have := norm_spatialPart_le_timeComponent_of_causallyFollows h
      have h2 : ‖(σ • e).spatialPart‖ = |σ| := by
        have := hsp σ 0 e 0
        simp only [zero_smul, add_zero] at this
        rw [this, norm_smul, he_s, Real.norm_eq_abs, mul_one]
      have h3 : (σ • e).timeComponent = 0 := by
        have := htp σ 0 e 0
        simp only [zero_smul, add_zero, zero_mul] at this
        rw [this, he_t, mul_zero]
      rw [h2, h3] at this
      exact hσ0 (abs_nonpos_iff.mp this)
    rcases hchain _ (hmem _ hσ) _ (hmem _ hσ') with h | h
    · rw [Minkowski.causallyFollows_iff_displacement] at h
      have : x + ((1 / 2 : ℝ) • u + -(δ / 4) • e) - (x + ((1 / 2 : ℝ) • u + (δ / 4) • e))
          = (-(δ / 2)) • e := by module
      rw [this] at h
      exact hnot _ (by linarith) h
    · rw [Minkowski.causallyFollows_iff_displacement] at h
      have : x + ((1 / 2 : ℝ) • u + (δ / 4) • e) - (x + ((1 / 2 : ℝ) • u + -(δ / 4) • e))
          = (δ / 2) • e := by module
      rw [this] at h
      exact hnot _ (by linarith) h

/-- A causal automorphism maps future-lightlike pairs exactly to future-lightlike pairs. -/
theorem mem_futureLightConeBoundary_iff_of_causal (hd : 1 ≤ d)
    (f : Lorentz.Vector d ≃ Lorentz.Vector d)
    (hf : ∀ x y, causallyFollows x y ↔ causallyFollows (f x) (f y)) (x y : Lorentz.Vector d) :
    y ∈ futureLightConeBoundary x ↔ f y ∈ futureLightConeBoundary (f x) := by
  rw [mem_futureLightConeBoundary_iff_chain hd, mem_futureLightConeBoundary_iff_chain hd, ← hf]
  refine and_congr_right fun _ => ⟨fun h z' hz' w' hw' => ?_, fun h z hz w hw => ?_⟩
  · obtain ⟨z, rfl⟩ := f.surjective z'
    obtain ⟨w, rfl⟩ := f.surjective w'
    have hz : z ∈ causalDiamond x y := ⟨(hf x z).mpr hz'.1, (hf z y).mpr hz'.2⟩
    have hw : w ∈ causalDiamond x y := ⟨(hf x w).mpr hw'.1, (hf w y).mpr hw'.2⟩
    rcases h z hz w hw with h | h
    · exact Or.inl ((hf z w).mp h)
    · exact Or.inr ((hf w z).mp h)
  · have hz' : f z ∈ causalDiamond (f x) (f y) := ⟨(hf x z).mp hz.1, (hf z y).mp hz.2⟩
    have hw' : f w ∈ causalDiamond (f x) (f y) := ⟨(hf x w).mp hw.1, (hf w y).mp hw.2⟩
    rcases h _ hz' _ hw' with h | h
    · exact Or.inl ((hf z w).mpr h)
    · exact Or.inr ((hf w z).mpr h)

/-! ### Conformal maps are causal automorphisms -/

/-- A map `x ↦ c Λ x + a` with `c > 0` and `Λ` orthochronous preserves the causal order in both
directions. -/
theorem causallyFollows_conformal_iff {c : ℝ} (hc : 0 < c) {Λ : LorentzGroup d}
    (hΛ : LorentzGroup.IsOrthochronous Λ) (a x y : Lorentz.Vector d) :
    causallyFollows (c • (Λ • x) + a) (c • (Λ • y) + a) ↔ causallyFollows x y := by
  rw [Minkowski.causallyFollows_iff_displacement x y,
    Minkowski.causallyFollows_iff_displacement (c • (Λ • x) + a)]
  have : c • (Λ • y) + a - (c • (Λ • x) + a) = c • (Λ • (y - x)) := by
    rw [Lorentz.Vector.smul_sub, _root_.smul_sub]; abel
  rw [this, causallyFollows_zero_smul_iff_of_pos hc]
  exact PoincareGroup.causallyFollows_zero_smul_iff hΛ (y - x)

/-! ### Linear causal automorphisms -/

/-- Expansion of the Minkowski square of `t p + q`. -/
theorem minkowskiProduct_smul_add_self (t : ℝ) (p q : Lorentz.Vector d) :
    ⟪t • p + q, t • p + q⟫ₘ = t ^ 2 * ⟪p, p⟫ₘ + 2 * t * ⟪p, q⟫ₘ + ⟪q, q⟫ₘ := by
  rw [minkowskiProduct_add_self, minkowskiProduct_smul_self]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

/-- A linear causal automorphism of Minkowski space (`d ≥ 1`) is a positive multiple of an
orthochronous Lorentz transformation. -/
theorem linear_causal_automorphism (hd : 1 ≤ d) (L : Lorentz.Vector d ≃ₗ[ℝ] Lorentz.Vector d)
    (hL : ∀ x y, causallyFollows x y ↔ causallyFollows (L x) (L y)) :
    ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup d, LorentzGroup.IsOrthochronous Λ ∧
      ∀ x, L x = c • (Λ • x) := by
  -- null vectors go to null vectors
  have hnull : ∀ v : Lorentz.Vector d, ⟪v, v⟫ₘ = 0 → ⟪L v, L v⟫ₘ = 0 := by
    have hfut : ∀ v : Lorentz.Vector d, ⟪v, v⟫ₘ = 0 → 0 ≤ v.timeComponent →
        ⟪L v, L v⟫ₘ = 0 := by
      intro v hv ht
      have h0 : v ∈ futureLightConeBoundary 0 := by
        rw [mem_futureLightConeBoundary_iff, sub_zero]
        exact ⟨(Minkowski.causallyFollows_iff_displacement 0 v).mpr
          (by rw [sub_zero]; exact causallyFollows_zero_iff.mpr ⟨hv.ge, ht⟩), hv⟩
      have h1 := (mem_futureLightConeBoundary_iff_of_causal hd L.toEquiv hL 0 v).mp h0
      simp only [LinearEquiv.coe_toEquiv, map_zero] at h1
      rw [mem_futureLightConeBoundary_iff, sub_zero] at h1
      exact h1.2
    intro v hv
    rcases le_total 0 v.timeComponent with ht | ht
    · exact hfut v hv ht
    · have h := hfut (-v) (by simpa using hv)
        (by show 0 ≤ (-v) (Sum.inl 0); rw [neg_apply]; linarith)
      simpa using h
  set e₀ : Lorentz.Vector d := basis (Sum.inl 0) with he₀
  set a := ⟪L e₀, L e₀⟫ₘ with ha
  have he₀sq : ⟪e₀, e₀⟫ₘ = 1 := by
    rw [he₀, minkowskiProduct_basis_left]; simp [minkowskiMatrix.inl_0_inl_0]
  -- the key identity `Q(v) = a ⟪v, v⟫`
  have hQ : ∀ v : Lorentz.Vector d, ⟪L v, L v⟫ₘ = a * ⟪v, v⟫ₘ := by
    intro v
    set t := v.timeComponent
    set s := v - t • e₀ with hs
    have hv : v = t • e₀ + s := by rw [hs]; abel
    have hs_t : s.timeComponent = 0 := by
      show (v - t • e₀) (Sum.inl 0) = 0
      rw [apply_sub, apply_smul]; simp [he₀, t]
    have he₀s : ⟪e₀, s⟫ₘ = 0 := by
      rw [he₀, minkowskiProduct_basis_left]
      have : s (Sum.inl 0) = 0 := hs_t
      rw [this, mul_zero]
    set r := ‖s.spatialPart‖
    have hss : ⟪s, s⟫ₘ = -r ^ 2 := by
      rw [minkowskiProduct_self_eq_sq_sub, hs_t]; ring
    have hplus : ⟪r • e₀ + s, r • e₀ + s⟫ₘ = 0 := by
      rw [minkowskiProduct_smul_add_self, he₀sq, he₀s, hss]; ring
    have hminus : ⟪r • e₀ + -s, r • e₀ + -s⟫ₘ = 0 := by
      rw [minkowskiProduct_smul_add_self, he₀sq]; simp [he₀s, hss]
    have hLp := hnull _ hplus
    have hLm := hnull _ hminus
    rw [map_add, map_smul, minkowskiProduct_smul_add_self] at hLp hLm
    rw [map_neg] at hLm
    simp only [map_neg, _root_.neg_apply, neg_neg] at hLm
    have hQs : ⟪L s, L s⟫ₘ = -r ^ 2 * a := by rw [ha]; linarith
    have hB : ⟪L e₀, L s⟫ₘ = 0 := by
      have hr : r * ⟪L e₀, L s⟫ₘ = 0 := by linarith
      rcases mul_eq_zero.mp hr with hr0 | hB
      · have hs0 : s = 0 := by
          have hsp : s.spatialPart = 0 := norm_eq_zero.mp hr0
          refine Lorentz.Vector.ext_of_apply fun μ => ?_
          rcases μ with i | i
          · rw [Fin.fin_one_eq_zero i]; exact hs_t
          · have := congrArg (fun w : EuclideanSpace ℝ (Fin d) => w i) hsp
            simpa using this
        rw [hs0, map_zero, map_zero]
      · exact hB
    rw [hv, map_add, map_smul, minkowskiProduct_smul_add_self, minkowskiProduct_smul_add_self,
      he₀sq, he₀s, hss, hB, hQs, ← ha]
    ring
  -- `a > 0`
  have ha0 : 0 ≤ a := by
    have h := (hL 0 e₀).mp (by
      rw [Minkowski.causallyFollows_iff_displacement, sub_zero]
      exact causallyFollows_zero_iff.mpr ⟨by rw [he₀sq]; norm_num, by simp [he₀]⟩)
    rw [map_zero, Minkowski.causallyFollows_iff_displacement, sub_zero] at h
    exact (causallyFollows_zero_iff.mp h).1
  have hapos : 0 < a := by
    refine lt_of_le_of_ne ha0 fun h => ?_
    have := hQ (L.symm e₀)
    rw [LinearEquiv.apply_symm_apply, he₀sq, ← h, zero_mul] at this
    exact one_ne_zero this
  -- polarization
  have hpol : ∀ p q : Lorentz.Vector d, ⟪L p, L q⟫ₘ = a * ⟪p, q⟫ₘ := by
    intro p q
    have h1 := hQ (p + q)
    rw [map_add, minkowskiProduct_add_self, minkowskiProduct_add_self, hQ p, hQ q] at h1
    linarith
  set c := √a with hc
  have hcpos : 0 < c := Real.sqrt_pos.mpr hapos
  have hc2 : c ^ 2 = a := Real.sq_sqrt ha0
  set M : Lorentz.Vector d →ₗ[ℝ] Lorentz.Vector d := c⁻¹ • (L : Lorentz.Vector d →ₗ[ℝ] _) with hM
  have hMapply : ∀ v, M v = c⁻¹ • L v := fun v => rfl
  have hMlor : IsLorentz M := by
    intro p q
    rw [hMapply, hMapply]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    rw [hpol, ← hc2]
    field_simp
  set Λ : LorentzGroup d :=
    ⟨LinearMap.toMatrix basis basis M, (isLorentz_iff_toMatrix_mem_lorentzGroup M).mp hMlor⟩
  have hΛ : ∀ v, Λ • v = M v := by
    intro v
    refine Lorentz.Vector.ext_of_apply fun μ => ?_
    rw [Lorentz.Vector.smul_eq_sum, map_apply_eq_basis_mulVec M v]
    rfl
  refine ⟨c, hcpos, Λ, ?_, fun x => ?_⟩
  · rw [LorentzGroup.isOrthochronous_iff_toVector_timeComponet_nonneg, LorentzGroup.toVector, hΛ,
      hMapply]
    have h := (hL 0 e₀).mp (by
      rw [Minkowski.causallyFollows_iff_displacement, sub_zero]
      exact causallyFollows_zero_iff.mpr ⟨by rw [he₀sq]; norm_num, by simp [he₀]⟩)
    rw [map_zero, Minkowski.causallyFollows_iff_displacement, sub_zero] at h
    show 0 ≤ (c⁻¹ • L e₀) (Sum.inl 0)
    rw [apply_smul]
    exact mul_nonneg (inv_nonneg.mpr hcpos.le) (causallyFollows_zero_iff.mp h).2
  · rw [hΛ, hMapply, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]

/-- Linear causal automorphisms are exactly the positive multiples of orthochronous Lorentz
transformations (`d ≥ 1`). -/
theorem linear_causal_automorphism_iff (hd : 1 ≤ d)
    (L : Lorentz.Vector d ≃ₗ[ℝ] Lorentz.Vector d) :
    (∀ x y, causallyFollows x y ↔ causallyFollows (L x) (L y)) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup d, LorentzGroup.IsOrthochronous Λ ∧
        ∀ x, L x = c • (Λ • x) := by
  refine ⟨linear_causal_automorphism hd L, ?_⟩
  rintro ⟨c, hc, Λ, hΛ, hLx⟩ x y
  have := causallyFollows_conformal_iff hc hΛ 0 x y
  simp only [add_zero] at this
  rw [hLx, hLx, this]

/-! ### Null separation and null lines -/

/-- Two events are null separated (either time order, or equal): `⟪y - x, y - x⟫ = 0`. -/
def NullSep (x y : Lorentz.Vector d) : Prop := ⟪y - x, y - x⟫ₘ = 0

theorem minkowskiProduct_neg_self (w : Lorentz.Vector d) : ⟪-w, -w⟫ₘ = ⟪w, w⟫ₘ := by
  simp only [map_neg, _root_.neg_apply, neg_neg]

theorem nullSep_comm {x y : Lorentz.Vector d} : NullSep x y ↔ NullSep y x := by
  unfold NullSep
  rw [← neg_sub y x, minkowskiProduct_neg_self]

theorem nullSep_iff (x y : Lorentz.Vector d) :
    NullSep x y ↔ y ∈ futureLightConeBoundary x ∨ x ∈ futureLightConeBoundary y := by
  rw [mem_futureLightConeBoundary_iff x y, mem_futureLightConeBoundary_iff y x,
    Minkowski.causallyFollows_iff_displacement x y, Minkowski.causallyFollows_iff_displacement y x,
    causallyFollows_zero_iff, causallyFollows_zero_iff]
  unfold NullSep
  have h1 : ⟪x - y, x - y⟫ₘ = ⟪y - x, y - x⟫ₘ := by rw [← neg_sub y x, minkowskiProduct_neg_self]
  have h2 : (x - y).timeComponent = -(y - x).timeComponent := by
    show (x - y) (Sum.inl 0) = -((y - x) (Sum.inl 0))
    rw [apply_sub, apply_sub]; ring
  rw [h1, h2]
  constructor
  · intro h
    rcases le_total 0 (y - x).timeComponent with ht | ht
    · exact Or.inl ⟨⟨h.ge, ht⟩, h⟩
    · exact Or.inr ⟨⟨h.ge, by linarith⟩, h⟩
  · rintro (h | h) <;> exact h.2

/-- A causal automorphism preserves null separation in both directions. -/
theorem nullSep_iff_of_causal (hd : 1 ≤ d) (f : Lorentz.Vector d ≃ Lorentz.Vector d)
    (hf : ∀ x y, causallyFollows x y ↔ causallyFollows (f x) (f y)) (x y : Lorentz.Vector d) :
    NullSep x y ↔ NullSep (f x) (f y) := by
  rw [nullSep_iff, nullSep_iff, mem_futureLightConeBoundary_iff_of_causal hd f hf x y,
    mem_futureLightConeBoundary_iff_of_causal hd f hf y x]

/-- Orthogonal null vectors are parallel. -/
theorem exists_eq_smul_of_null_of_inner_eq_zero {u v : Lorentz.Vector d} (hu : ⟪u, u⟫ₘ = 0)
    (hu0 : u ≠ 0) (hv : ⟪v, v⟫ₘ = 0) (huv : ⟪u, v⟫ₘ = 0) : ∃ r : ℝ, v = r • u := by
  -- reduce to future-pointing vectors
  have hsign : ∀ w : Lorentz.Vector d, ⟪w, w⟫ₘ = 0 →
      ∃ σ : ℝ, σ * σ = 1 ∧ causallyFollows 0 (σ • w) := by
    intro w hw
    rcases le_total 0 w.timeComponent with ht | ht
    · exact ⟨1, by norm_num, by rw [one_smul]; exact causallyFollows_zero_iff.mpr ⟨hw.ge, ht⟩⟩
    · refine ⟨-1, by norm_num, causallyFollows_zero_iff.mpr ⟨?_, ?_⟩⟩
      · rw [minkowskiProduct_smul_self, hw]; norm_num
      · show 0 ≤ ((-1 : ℝ) • w) (Sum.inl 0)
        rw [apply_smul]; change 0 ≤ -1 * w.timeComponent; linarith
  obtain ⟨σ, hσ, hσu⟩ := hsign u hu
  obtain ⟨τ, hτ, hτv⟩ := hsign v hv
  have hprod : ⟪σ • u, τ • v⟫ₘ = √⟪σ • u, σ • u⟫ₘ * √⟪τ • v, τ • v⟫ₘ := by
    rw [minkowskiProduct_smul_self, minkowskiProduct_smul_self, hu, hv]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, huv]
    simp
  obtain ⟨μ, _, h | h⟩ := (minkowskiProduct_eq_iff_of_causallyFollows hσu hτv).mp hprod
  · refine ⟨τ * μ * σ, ?_⟩
    have : v = τ • (τ • v) := by rw [smul_smul, hτ, one_smul]
    rw [this, h, smul_smul, smul_smul]
  · have hμ : μ ≠ 0 := by
      rintro rfl
      rw [zero_smul] at h
      apply hu0
      have : u = σ • (σ • u) := by rw [smul_smul, hσ, one_smul]
      rw [this, h, _root_.smul_zero]
    refine ⟨τ * μ⁻¹ * σ, ?_⟩
    have hv' : τ • v = μ⁻¹ • (σ • u) := by rw [h, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    have : v = τ • (τ • v) := by rw [smul_smul, hτ, one_smul]
    rw [this, hv', smul_smul, smul_smul]

/-- Three pairwise null-separated events lie on one null line. -/
theorem exists_eq_smul_of_nullSep {x y z : Lorentz.Vector d} (hxy : NullSep x y)
    (hxz : NullSep x z) (hyz : NullSep y z) (hne : x ≠ y) : ∃ r : ℝ, z - x = r • (y - x) := by
  unfold NullSep at hxy hxz hyz
  have hsplit : z - y = (z - x) - (y - x) := by abel
  rw [hsplit] at hyz
  have hη : ⟪y - x, z - x⟫ₘ = 0 := by
    have h := minkowskiProduct_add_self (z - x) (-(y - x))
    rw [← sub_eq_add_neg, hyz, hxz] at h
    simp only [map_neg, _root_.neg_apply, neg_neg, hxy] at h
    rw [minkowskiProduct_symm]; linarith
  exact exists_eq_smul_of_null_of_inner_eq_zero hxy (sub_ne_zero.mpr hne.symm) hxz hη

/-- Linear independence of two vectors from a nonzero Minkowski product when one is null. -/
theorem eq_zero_of_smul_add_smul {u v : Lorentz.Vector d} (hv : ⟪v, v⟫ₘ = 0) (huv : ⟪u, v⟫ₘ ≠ 0)
    {s t : ℝ} (h : s • u + t • v = 0) : s = 0 ∧ t = 0 := by
  have h1 := congrArg (fun w => ⟪w, v⟫ₘ) h
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hv, mul_zero,
    add_zero, map_zero, _root_.zero_apply] at h1
  have hs : s = 0 := (mul_eq_zero.mp h1).resolve_right huv
  subst hs
  rw [zero_smul, zero_add] at h
  have h2 := congrArg (fun w => ⟪w, u⟫ₘ) h
  simp only [map_smul, _root_.smul_apply, smul_eq_mul, map_zero, _root_.zero_apply] at h2
  rw [minkowskiProduct_symm] at h2
  exact ⟨rfl, (mul_eq_zero.mp h2).resolve_right huv⟩

/-- **Parallel-line test.** If every point of the null line `p + ℝ k₁` is null separated from
some point of the disjoint null line `q + ℝ k₂`, the two lines are parallel. -/
theorem exists_eq_smul_of_lines {p q k₁ k₂ : Lorentz.Vector d} (hk₁ : ⟪k₁, k₁⟫ₘ = 0)
    (hk₁0 : k₁ ≠ 0) (hk₂ : ⟪k₂, k₂⟫ₘ = 0) (hk₂0 : k₂ ≠ 0)
    (hdisj : ∀ s t : ℝ, p + s • k₁ ≠ q + t • k₂)
    (hrel : ∀ s : ℝ, ∃ t : ℝ, NullSep (p + s • k₁) (q + t • k₂)) : ∃ r : ℝ, k₂ = r • k₁ := by
  by_cases hη : ⟪k₁, k₂⟫ₘ = 0
  · exact exists_eq_smul_of_null_of_inner_eq_zero hk₁ hk₁0 hk₂ hη
  exfalso
  set s₀ := ⟪q - p, k₂⟫ₘ / ⟪k₁, k₂⟫ₘ with hs₀
  set z := p + s₀ • k₁ - q with hz
  have hzk : ⟪k₂, z⟫ₘ = 0 := by
    have : z = s₀ • k₁ - (q - p) := by rw [hz]; abel
    rw [this, minkowskiProduct_symm]
    simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    rw [hs₀, div_mul_cancel₀ _ hη]
    simp
  obtain ⟨t₀, ht₀⟩ := hrel s₀
  unfold NullSep at ht₀
  have : q + t₀ • k₂ - (p + s₀ • k₁) = (-t₀) • (-k₂) + -z := by rw [hz]; module
  rw [this, minkowskiProduct_smul_add_self] at ht₀
  simp only [map_neg, _root_.neg_apply, neg_neg, hk₂, hzk] at ht₀
  have hzz : ⟪z, z⟫ₘ = 0 := by linarith
  obtain ⟨r, hr⟩ := exists_eq_smul_of_null_of_inner_eq_zero hk₂ hk₂0 hzz hzk
  exact hdisj s₀ r (by rw [← hr, hz]; abel)

/-! ### Additivity of null-separation automorphisms fixing the origin -/

/-- Hypotheses on a bijection `h` of spacetime: it preserves null separation in both directions
and fixes the origin. -/
structure IsNullAuto (h : Lorentz.Vector d ≃ Lorentz.Vector d) : Prop where
  nullSep : ∀ x y, NullSep x y ↔ NullSep (h x) (h y)
  map_zero : h 0 = 0

/-- The map `x ↦ h (a + x) - h a`. -/
def shiftAt (h : Lorentz.Vector d ≃ Lorentz.Vector d) (a : Lorentz.Vector d) :
    Lorentz.Vector d ≃ Lorentz.Vector d :=
  (Equiv.addLeft a).trans (h.trans (Equiv.subRight (h a)))

theorem shiftAt_apply (h : Lorentz.Vector d ≃ Lorentz.Vector d) (a x : Lorentz.Vector d) :
    shiftAt h a x = h (a + x) - h a := rfl

theorem IsNullAuto.shift {h : Lorentz.Vector d ≃ Lorentz.Vector d} (hh : IsNullAuto h)
    (a : Lorentz.Vector d) : IsNullAuto (shiftAt h a) where
  nullSep x y := by
    rw [shiftAt_apply, shiftAt_apply]
    unfold NullSep
    rw [sub_sub_sub_cancel_right, ← NullSep, ← NullSep, ← hh.nullSep]
    unfold NullSep
    rw [add_sub_add_left_eq_sub]
  map_zero := by rw [shiftAt_apply, add_zero, sub_self]

/-- The image of `u + v` lies on the null line through `h u` parallel to `h v`. -/
theorem IsNullAuto.exists_sub_eq_smul {h : Lorentz.Vector d ≃ Lorentz.Vector d}
    (hh : IsNullAuto h) {u v : Lorentz.Vector d} (hu : ⟪u, u⟫ₘ = 0) (hv : ⟪v, v⟫ₘ = 0)
    (huv : ⟪u, v⟫ₘ ≠ 0) : ∃ r : ℝ, h (u + v) - h u = r • h v := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at huv
  have hv0 : v ≠ 0 := by rintro rfl; simp at huv
  have hN : ∀ x y, NullSep x y → NullSep (h x) (h y) := fun x y => (hh.nullSep x y).mp
  have hNs : ∀ x y, NullSep (h x) (h y) → NullSep x y := fun x y => (hh.nullSep x y).mpr
  have hnull_smul : ∀ (w : Lorentz.Vector d) (c : ℝ), ⟪w, w⟫ₘ = 0 → ⟪c • w, c • w⟫ₘ = 0 := by
    intro w c hw; rw [minkowskiProduct_smul_self, hw, mul_zero]
  -- facts about the images
  have hW : ⟪h v, h v⟫ₘ = 0 := by
    have := hN 0 v (by unfold NullSep; rwa [sub_zero])
    unfold NullSep at this; rwa [hh.map_zero, sub_zero] at this
  have hW0 : h v ≠ 0 := by
    intro h0; rw [← hh.map_zero] at h0; exact hv0 (h.injective h0)
  have hUS : NullSep (h u) (h (u + v)) := hN _ _ (by unfold NullSep; rwa [add_sub_cancel_left])
  have hUS0 : h (u + v) - h u ≠ 0 := by
    intro h0; rw [sub_eq_zero] at h0
    exact hv0 (by simpa using h.injective h0)
  -- points of the image of `ℝ v` come from `ℝ v`
  have hpre₁ : ∀ s : ℝ, ∃ r : ℝ, h.symm (s • h v) = r • v := by
    intro s
    have h1 : NullSep 0 (h.symm (s • h v)) := hNs _ _ (by
      rw [hh.map_zero, Equiv.apply_symm_apply]; unfold NullSep; rw [sub_zero]
      exact hnull_smul _ _ hW)
    have h2 : NullSep v (h.symm (s • h v)) := hNs _ _ (by
      rw [Equiv.apply_symm_apply]; unfold NullSep
      rw [show s • h v - h v = (s - 1) • h v by module]; exact hnull_smul _ _ hW)
    obtain ⟨r, hr⟩ := exists_eq_smul_of_nullSep (by unfold NullSep; rwa [sub_zero]) h1 h2
      hv0.symm
    exact ⟨r, by simpa using hr⟩
  -- points of `ℝ v + u` go to the image line through `h u`
  have himg₂ : ∀ r : ℝ, ∃ t : ℝ, h (u + r • v) = h u + t • (h (u + v) - h u) := by
    intro r
    have h1 : NullSep (h u) (h (u + r • v)) := hN _ _ (by
      unfold NullSep; rw [add_sub_cancel_left]; exact hnull_smul _ _ hv)
    have h2 : NullSep (h (u + v)) (h (u + r • v)) := hN _ _ (by
      unfold NullSep; rw [show u + r • v - (u + v) = (r - 1) • v by module]
      exact hnull_smul _ _ hv)
    have hne : h u ≠ h (u + v) := fun h0 => hUS0 (by rw [h0, sub_self])
    obtain ⟨t, ht⟩ := exists_eq_smul_of_nullSep hUS h1 h2 hne
    exact ⟨t, by rw [← ht]; abel⟩
  obtain ⟨r, hr⟩ := exists_eq_smul_of_lines (p := 0) (q := h u) hW hW0 (by
      unfold NullSep at hUS; exact hUS) hUS0
    (fun s t hst => by
      -- a common point would pull back to a common point of `ℝ v` and `u + ℝ v`
      obtain ⟨r₁, hr₁⟩ := hpre₁ s
      have hz : h.symm (s • h v) ∈ {z | NullSep (h u) (h z) ∧ NullSep (h (u + v)) (h z)} := by
        refine ⟨?_, ?_⟩
        · rw [Equiv.apply_symm_apply, zero_add] at *
          rw [hst]; unfold NullSep
          rw [add_sub_cancel_left]; exact hnull_smul _ _ (by unfold NullSep at hUS; exact hUS)
        · rw [Equiv.apply_symm_apply, zero_add] at *
          rw [hst]; unfold NullSep
          rw [show h u + t • (h (u + v) - h u) - h (u + v) = (t - 1) • (h (u + v) - h u) by
            module]
          exact hnull_smul _ _ (by unfold NullSep at hUS; exact hUS)
      obtain ⟨r₂, hr₂⟩ := exists_eq_smul_of_nullSep (by unfold NullSep; rwa [add_sub_cancel_left])
        (hNs _ _ hz.1) (hNs _ _ hz.2) (fun h0 => hv0 (by simpa using h0))
      rw [hr₁] at hr₂
      have : r₁ • v - u = r₂ • v := by rw [hr₂, add_sub_cancel_left]
      have hη := congrArg (fun w => ⟪w, v⟫ₘ) this
      simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, hv,
        mul_zero, zero_sub] at hη
      exact huv (by rw [minkowskiProduct_symm] at hη ⊢; linarith))
    (fun s => by
      obtain ⟨r₁, hr₁⟩ := hpre₁ s
      obtain ⟨t, ht⟩ := himg₂ r₁
      refine ⟨t, ?_⟩
      rw [zero_add, ← ht, ← Equiv.apply_symm_apply h (s • h v), hr₁]
      exact hN _ _ (by unfold NullSep; rw [add_sub_cancel_right]; exact hu))
  exact ⟨r, hr⟩

/-- **Additivity on non-orthogonal null pairs.** -/
theorem IsNullAuto.map_add_of_inner_ne_zero {h : Lorentz.Vector d ≃ Lorentz.Vector d}
    (hh : IsNullAuto h) {u v : Lorentz.Vector d} (hu : ⟪u, u⟫ₘ = 0) (hv : ⟪v, v⟫ₘ = 0)
    (huv : ⟪u, v⟫ₘ ≠ 0) : h (u + v) = h u + h v := by
  obtain ⟨r, hr⟩ := hh.exists_sub_eq_smul hu hv huv
  obtain ⟨r', hr'⟩ := hh.exists_sub_eq_smul hv hu (by rwa [minkowskiProduct_symm])
  rw [add_comm v u] at hr'
  have hU : ⟪h u, h u⟫ₘ = 0 := by
    have := (hh.nullSep 0 u).mp (by unfold NullSep; rwa [sub_zero])
    unfold NullSep at this; rwa [hh.map_zero, sub_zero] at this
  have hV : ⟪h v, h v⟫ₘ = 0 := by
    have := (hh.nullSep 0 v).mp (by unfold NullSep; rwa [sub_zero])
    unfold NullSep at this; rwa [hh.map_zero, sub_zero] at this
  have hUV : ⟪h u, h v⟫ₘ ≠ 0 := by
    intro h0
    have huv' : NullSep (h u) (h v) := by
      unfold NullSep
      have := minkowskiProduct_add_self (h v) (-(h u))
      rw [← sub_eq_add_neg] at this
      rw [this]; simp only [map_neg, _root_.neg_apply, neg_neg, hU, hV]
      rw [minkowskiProduct_symm, h0]; ring
    have := (hh.nullSep u v).mpr huv'
    unfold NullSep at this
    have h2 := minkowskiProduct_add_self v (-u)
    rw [← sub_eq_add_neg, this] at h2
    simp only [map_neg, _root_.neg_apply, neg_neg, hu, hv] at h2
    exact huv (by rw [minkowskiProduct_symm]; linarith)
  have hcomb : (1 - r') • h u + (r - 1) • h v = 0 := by
    have e1 : h (u + v) = h u + r • h v := by rw [← hr]; abel
    have e2 : h (u + v) = h v + r' • h u := by rw [← hr']; abel
    have : h u + r • h v = h v + r' • h u := by rw [← e1, ← e2]
    rw [sub_smul, sub_smul, one_smul, one_smul]
    rw [← sub_eq_zero] at this
    rw [← this]; abel
  have := (eq_zero_of_smul_add_smul hV hUV hcomb).2
  have hr1 : r = 1 := by linarith
  rw [← sub_eq_iff_eq_add', hr, hr1, one_smul]

/-! ### Additivity along a null line (this is where `d ≥ 2` is used) -/

/-- Products of standard basis vectors. -/
theorem minkowskiProduct_basis_basis (μ ν : Fin 1 ⊕ Fin d) :
    ⟪basis μ, basis ν⟫ₘ = minkowskiMatrix μ ν := by
  rw [minkowskiProduct_basis_left, basis_apply]
  by_cases h : μ = ν
  · subst h; simp
  · simp [Ne.symm h, minkowskiMatrix.off_diag_zero h]

/-- A vector with vanishing time component and spatial norm is zero. -/
theorem eq_zero_of_timeComponent_of_norm {v : Lorentz.Vector d} (ht : v.timeComponent = 0)
    (hs : ‖v.spatialPart‖ = 0) : v = 0 := by
  have hsp : v.spatialPart = 0 := norm_eq_zero.mp hs
  refine Lorentz.Vector.ext_of_apply fun μ => ?_
  rcases μ with i | i
  · rw [Fin.fin_one_eq_zero i]; exact ht
  · have := congrArg (fun w : EuclideanSpace ℝ (Fin d) => w i) hsp
    simpa using this

/-- A nonzero null vector has nonzero time component. -/
theorem timeComponent_ne_zero_of_null {k : Lorentz.Vector d} (hk : ⟪k, k⟫ₘ = 0) (hk0 : k ≠ 0) :
    k.timeComponent ≠ 0 := by
  intro ht
  apply hk0
  refine eq_zero_of_timeComponent_of_norm ht ?_
  have := minkowskiProduct_self_eq_sq_sub k
  rw [hk, ht] at this
  have h2 : ‖k.spatialPart‖ ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h2

/-- In at least two spatial dimensions, every vector `k` has a purely spatial vector `n`
orthogonal to it with `⟪n, n⟫ = -(k⁰)²`. -/
theorem exists_spatial_orthogonal (hd : 2 ≤ d) (k : Lorentz.Vector d) :
    ∃ n : Lorentz.Vector d, n.timeComponent = 0 ∧ ⟪n, k⟫ₘ = 0 ∧
      ⟪n, n⟫ₘ = -k.timeComponent ^ 2 := by
  set i₀ : Fin d := ⟨0, by omega⟩
  set i₁ : Fin d := ⟨1, by omega⟩
  have h01 : (Sum.inr i₀ : Fin 1 ⊕ Fin d) ≠ Sum.inr i₁ := by
    simp [i₀, i₁, Fin.ext_iff]
  have hii : ∀ i : Fin d, ⟪basis (Sum.inr i), basis (Sum.inr i)⟫ₘ = -1 := by
    intro i; rw [minkowskiProduct_basis_basis]; simp
  have hik : ∀ i : Fin d, ⟪basis (Sum.inr i), k⟫ₘ = -k (Sum.inr i) := by
    intro i; rw [minkowskiProduct_basis_left]; simp
  have hit : ∀ i : Fin d, (basis (Sum.inr i) : Lorentz.Vector d).timeComponent = 0 := by
    intro i; simp
  -- a spatial vector orthogonal to `k` with negative square
  obtain ⟨n', hn't, hn'k, hn'n'⟩ : ∃ n' : Lorentz.Vector d, n'.timeComponent = 0 ∧
      ⟪n', k⟫ₘ = 0 ∧ ⟪n', n'⟫ₘ < 0 := by
    by_cases hab : k (Sum.inr i₀) = 0 ∧ k (Sum.inr i₁) = 0
    · refine ⟨basis (Sum.inr i₀), hit i₀, ?_, ?_⟩
      · rw [hik, hab.1, neg_zero]
      · rw [hii]; norm_num
    · set a := k (Sum.inr i₀)
      set b := k (Sum.inr i₁)
      have h0 : ⟪basis (Sum.inr i₀), basis (Sum.inr i₁)⟫ₘ = (0 : ℝ) := by
        rw [minkowskiProduct_basis_basis, minkowskiMatrix.off_diag_zero h01]
      have h0' : ⟪basis (Sum.inr i₁), basis (Sum.inr i₀)⟫ₘ = (0 : ℝ) := by
        rw [minkowskiProduct_symm, h0]
      refine ⟨b • basis (Sum.inr i₀) - a • basis (Sum.inr i₁), ?_, ?_, ?_⟩
      · show (b • basis (Sum.inr i₀) - a • basis (Sum.inr i₁) : Lorentz.Vector d) (Sum.inl 0) = 0
        rw [apply_sub, apply_smul, apply_smul]; simp
      · simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, hik]
        ring
      · simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, hii, h0,
          h0']
        have : 0 < a ^ 2 + b ^ 2 := by
          rcases not_and_or.mp hab with h | h
          · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
          · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
        nlinarith
  set N := -⟪n', n'⟫ₘ with hN
  have hNpos : 0 < N := by rw [hN]; linarith
  set c := k.timeComponent / √N
  refine ⟨c • n', ?_, ?_, ?_⟩
  · show (c • n') (Sum.inl 0) = 0
    rw [apply_smul]; exact mul_eq_zero_of_right _ hn't
  · simp only [map_smul, _root_.smul_apply, smul_eq_mul, hn'k, mul_zero]
  · rw [minkowskiProduct_smul_self]
    have hc : c ^ 2 = k.timeComponent ^ 2 / N := by
      rw [div_pow, Real.sq_sqrt hNpos.le]
    rw [hc]
    have : ⟪n', n'⟫ₘ = -N := by rw [hN, neg_neg]
    rw [this]
    field_simp

set_option linter.unusedSimpArgs false in
/-- **Additivity along a null line.** For `d ≥ 2`, `h (s k + t k) = h (s k) + h (t k)` for null
`k`. With `k = k⁰ e₀ + κ`, `k̃ = 2 k⁰ e₀ - k` and a spatial `n ⊥ κ` with `⟪n, n⟫ = -(k⁰)²`, the
vector `t k + t k̃ = 2 t k⁰ e₀` is also the sum of the null vectors `t (k⁰ e₀ ± n)`, and all the
pairs involved have nonzero Minkowski product, so additivity on such pairs for `h` and for its
shift by `s k` gives the claim. -/
theorem IsNullAuto.map_smul_add_smul (hd : 2 ≤ d) {h : Lorentz.Vector d ≃ Lorentz.Vector d}
    (hh : IsNullAuto h) {k : Lorentz.Vector d} (hk : ⟪k, k⟫ₘ = 0) (s t : ℝ) :
    h (s • k + t • k) = h (s • k) + h (t • k) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [hh.map_zero]
  by_cases hs : s = 0
  · subst hs; simp [hh.map_zero]
  by_cases ht : t = 0
  · subst ht; simp [hh.map_zero]
  set k₀ := k.timeComponent with hk₀
  have hk₀0 : k₀ ≠ 0 := timeComponent_ne_zero_of_null hk hk0
  obtain ⟨n, hnt, hnk, hnn⟩ := exists_spatial_orthogonal hd k
  rw [← hk₀] at hnn
  set e₀ : Lorentz.Vector d := basis (Sum.inl 0) with he₀
  have hee : ⟪e₀, e₀⟫ₘ = 1 := by rw [he₀, minkowskiProduct_basis_basis]; simp
  have hen : ⟪e₀, n⟫ₘ = 0 := by rw [he₀, minkowskiProduct_basis_left]; simpa using hnt
  have hne : ⟪n, e₀⟫ₘ = 0 := by rw [minkowskiProduct_symm, hen]
  have hek : ⟪e₀, k⟫ₘ = k₀ := by rw [he₀, minkowskiProduct_basis_left]; simp [hk₀]
  have hke : ⟪k, e₀⟫ₘ = k₀ := by rw [minkowskiProduct_symm, hek]
  have hkn : ⟪k, n⟫ₘ = 0 := by rw [minkowskiProduct_symm, hnk]
  set A := t • (k₀ • e₀ + n) with hA
  set B := t • (k₀ • e₀ - n) with hB
  set m := t • ((2 * k₀) • e₀ - k) with hm
  have hsum : t • k + m = A + B := by rw [hA, hB, hm]; module
  have hAA : ⟪A, A⟫ₘ = 0 := by
    simp only [hA, map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, hee, hen, hne, hnn]; ring
  have hBB : ⟪B, B⟫ₘ = 0 := by
    simp only [hB, map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, hee, hen, hne, hnn]; ring
  have hmm : ⟪m, m⟫ₘ = 0 := by
    simp only [hm, map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, hee, hek, hke, hk]; ring
  have htk : ⟪t • k, t • k⟫ₘ = 0 := by rw [minkowskiProduct_smul_self, hk, mul_zero]
  have hsk : ⟪s • k, s • k⟫ₘ = 0 := by rw [minkowskiProduct_smul_self, hk, mul_zero]
  have hpos : 0 < k₀ ^ 2 := by positivity
  have hAB : ⟪A, B⟫ₘ ≠ 0 := by
    have : ⟪A, B⟫ₘ = 2 * t ^ 2 * k₀ ^ 2 := by
      simp only [hA, hB, map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, hee, hen, hne, hnn]
      ring
    rw [this]; positivity
  have htkm : ⟪t • k, m⟫ₘ ≠ 0 := by
    have : ⟪t • k, m⟫ₘ = 2 * t ^ 2 * k₀ ^ 2 := by
      simp only [hm, map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, hke, hk]
      ring
    rw [this]; positivity
  have hskA : ⟪s • k, A⟫ₘ ≠ 0 := by
    have : ⟪s • k, A⟫ₘ = s * t * k₀ ^ 2 := by
      simp only [hA, map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, hke, hkn]
      ring
    rw [this]; positivity
  have hskB : ⟪s • k, B⟫ₘ ≠ 0 := by
    have : ⟪s • k, B⟫ₘ = s * t * k₀ ^ 2 := by
      simp only [hB, map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, hke, hkn]
      ring
    rw [this]; positivity
  have hskm : ⟪s • k, m⟫ₘ ≠ 0 := by
    have : ⟪s • k, m⟫ₘ = 2 * s * t * k₀ ^ 2 := by
      simp only [hm, map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, hke, hk]
      ring
    rw [this]; positivity
  have hg := hh.shift (s • k)
  have g1 := hg.map_add_of_inner_ne_zero hAA hBB hAB
  have g2 := hg.map_add_of_inner_ne_zero htk hmm htkm
  have h1 := hh.map_add_of_inner_ne_zero hsk hAA hskA
  have h2 := hh.map_add_of_inner_ne_zero hsk hBB hskB
  have h3 := hh.map_add_of_inner_ne_zero hsk hmm hskm
  have h4 := hh.map_add_of_inner_ne_zero hAA hBB hAB
  have h5 := hh.map_add_of_inner_ne_zero htk hmm htkm
  simp only [shiftAt_apply] at g1 g2
  rw [← hsum] at g1 h4
  rw [h1, h2] at g1
  rw [h3] at g2
  linear_combination (norm := module) g1 - g2 - h4 + h5

/-- Additivity on any pair of null vectors. -/
theorem IsNullAuto.map_add_of_null (hd : 2 ≤ d) {h : Lorentz.Vector d ≃ Lorentz.Vector d}
    (hh : IsNullAuto h) {w u : Lorentz.Vector d} (hw : ⟪w, w⟫ₘ = 0) (hu : ⟪u, u⟫ₘ = 0) :
    h (w + u) = h w + h u := by
  by_cases hw0 : w = 0
  · subst hw0; simp [hh.map_zero]
  by_cases hwu : ⟪w, u⟫ₘ = 0
  · obtain ⟨r, rfl⟩ := exists_eq_smul_of_null_of_inner_eq_zero hw hw0 hu hwu
    have := hh.map_smul_add_smul hd hw 1 r
    rwa [one_smul] at this
  · exact hh.map_add_of_inner_ne_zero hw hu hwu

/-- Every vector is a sum of null vectors (needs one spatial dimension). -/
theorem mem_closure_null (hd : 1 ≤ d) (x : Lorentz.Vector d) :
    x ∈ AddSubmonoid.closure {v : Lorentz.Vector d | ⟪v, v⟫ₘ = 0} := by
  set S := AddSubmonoid.closure {v : Lorentz.Vector d | ⟪v, v⟫ₘ = 0}
  have hmem : ∀ v : Lorentz.Vector d, ⟪v, v⟫ₘ = 0 → v ∈ S :=
    fun v hv => AddSubmonoid.subset_closure hv
  set e₁ : Fin 1 ⊕ Fin d := Sum.inr ⟨0, by omega⟩
  have hnull : ∀ (c σ : ℝ) (i : Fin d), σ * σ = 1 →
      ⟪c • (basis (Sum.inl 0) + σ • basis (Sum.inr i)),
        c • (basis (Sum.inl 0) + σ • basis (Sum.inr i))⟫ₘ = 0 := by
    intro c σ i hσ
    have h00 : ⟪(basis (Sum.inl 0) : Lorentz.Vector d), basis (Sum.inl 0)⟫ₘ = (1 : ℝ) := by
      rw [minkowskiProduct_basis_basis]; simp
    have h0i : ⟪basis (Sum.inl 0), basis (Sum.inr i)⟫ₘ = (0 : ℝ) := by
      rw [minkowskiProduct_basis_basis, minkowskiMatrix.off_diag_zero (by simp)]
    have hi0 : ⟪basis (Sum.inr i), basis (Sum.inl 0)⟫ₘ = (0 : ℝ) := by
      rw [minkowskiProduct_basis_basis, minkowskiMatrix.off_diag_zero (by simp)]
    have hii : ⟪basis (Sum.inr i), basis (Sum.inr i)⟫ₘ = (-1 : ℝ) := by
      rw [minkowskiProduct_basis_basis]; simp
    rw [minkowskiProduct_smul_self]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h00, h0i,
      hi0, hii]
    linear_combination (-c ^ 2) * hσ
  have hterm : ∀ (c : ℝ) (μ : Fin 1 ⊕ Fin d), c • basis μ ∈ S := by
    intro c μ
    rcases μ with i | i
    · rw [Fin.fin_one_eq_zero i]
      have : c • basis (Sum.inl 0) =
          (c / 2) • (basis (Sum.inl 0) + (1 : ℝ) • basis e₁) +
            (c / 2) • (basis (Sum.inl 0) + (-1 : ℝ) • basis e₁) := by module
      rw [this]
      exact S.add_mem (hmem _ (hnull _ _ _ (by norm_num)))
        (hmem _ (hnull _ _ _ (by norm_num)))
    · have : c • basis (Sum.inr i) =
          (c / 2) • (basis (Sum.inl 0) + (1 : ℝ) • basis (Sum.inr i)) +
            (-(c / 2)) • (basis (Sum.inl 0) + (-1 : ℝ) • basis (Sum.inr i)) := by module
      rw [this]
      exact S.add_mem (hmem _ (hnull _ _ _ (by norm_num)))
        (hmem _ (hnull _ _ _ (by norm_num)))
  rw [← basis.sum_repr x]
  exact AddSubmonoid.sum_mem _ fun μ _ => hterm _ μ

/-- Translation by a null vector commutes with every null-separation automorphism fixing the
origin, at every base point. -/
theorem map_add_null_right (hd : 2 ≤ d) (x : Lorentz.Vector d) :
    ∀ h : Lorentz.Vector d ≃ Lorentz.Vector d, IsNullAuto h →
      ∀ u : Lorentz.Vector d, ⟪u, u⟫ₘ = 0 → h (x + u) = h x + h u := by
  induction mem_closure_null (by omega) x using AddSubmonoid.closure_induction with
  | mem w hw => exact fun h hh u hu => hh.map_add_of_null hd hw hu
  | zero => exact fun h hh u _ => by simp [hh.map_zero]
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    intro h hh u hu
    have e1 := ih₂ (shiftAt h x₁) (hh.shift x₁) u hu
    have e2 := ih₁ h hh u hu
    simp only [shiftAt_apply] at e1
    rw [← add_assoc, e2] at e1
    linear_combination (norm := module) e1

/-- **Additivity.** For `d ≥ 2`, a bijection preserving null separation and fixing the origin is
additive. -/
theorem IsNullAuto.map_add (hd : 2 ≤ d) {h : Lorentz.Vector d ≃ Lorentz.Vector d}
    (hh : IsNullAuto h) (x y : Lorentz.Vector d) : h (x + y) = h x + h y := by
  induction mem_closure_null (by omega) y using AddSubmonoid.closure_induction generalizing x with
  | mem w hw => exact map_add_null_right hd x h hh w hw
  | zero => simp [hh.map_zero]
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    rw [← add_assoc, ih₂, ih₁, ih₂ y₁]
    abel

/-! ### Homogeneity from the causal order -/

/-- The closed future cone is closed under limits along a fixed direction. -/
theorem causallyFollows_zero_of_approx {z X : Lorentz.Vector d}
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ ε ∧ causallyFollows 0 (z + δ • X)) :
    causallyFollows 0 z := by
  have hnorm : ∀ w : Lorentz.Vector d, causallyFollows 0 w ↔ ‖w.spatialPart‖ ≤ w.timeComponent := by
    intro w
    rw [Minkowski.causallyFollows_iff_norm, sub_zero]
  rw [hnorm]
  set K := ‖X.spatialPart‖ + |X.timeComponent| with hK
  have hK0 : 0 ≤ K := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ0, hδε, hδ⟩ := happrox (ε / (K + 1)) (by positivity)
  rw [hnorm] at hδ
  have hsp : (z + δ • X).spatialPart = z.spatialPart + δ • X.spatialPart := by ext i; simp
  have htp : (z + δ • X).timeComponent = z.timeComponent + δ * X.timeComponent := by simp
  rw [hsp, htp] at hδ
  have h1 : ‖z.spatialPart‖ ≤ ‖z.spatialPart + δ • X.spatialPart‖ + δ * ‖X.spatialPart‖ := by
    have := norm_sub_le (z.spatialPart + δ • X.spatialPart) (δ • X.spatialPart)
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ0] at this
    exact this
  have h2 : δ * X.timeComponent ≤ δ * |X.timeComponent| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hδ0
  have h3 : δ * K ≤ ε / (K + 1) * K := mul_le_mul_of_nonneg_right hδε hK0
  have h4 : ε / (K + 1) * K ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have : δ * K = δ * ‖X.spatialPart‖ + δ * |X.timeComponent| := by rw [hK]; ring
  linarith

/-- A vector that is future causal together with its negative is zero. -/
theorem eq_zero_of_causallyFollows_zero_neg {y : Lorentz.Vector d} (hy : causallyFollows 0 y)
    (hny : causallyFollows 0 (-y)) : y = 0 := by
  have h1 := norm_spatialPart_le_timeComponent_of_causallyFollows hy
  have h2 := (causallyFollows_zero_iff.mp hny).2
  have ht : y.timeComponent = 0 := by
    have : (-y).timeComponent = -y.timeComponent := neg_apply y _
    rw [this] at h2
    linarith [norm_nonneg y.spatialPart]
  exact eq_zero_of_timeComponent_of_norm ht (le_antisymm (ht ▸ h1) (norm_nonneg _))

/-- **Homogeneity.** An additive causal automorphism is `ℝ`-linear. -/
theorem map_smul_of_causal {h : Lorentz.Vector d ≃ Lorentz.Vector d}
    (hord : ∀ x y, causallyFollows x y ↔ causallyFollows (h x) (h y))
    (hadd : ∀ x y, h (x + y) = h x + h y) (c : ℝ) (x : Lorentz.Vector d) :
    h (c • x) = c • h x := by
  set H : Lorentz.Vector d →+ Lorentz.Vector d := AddMonoidHom.mk' h hadd
  have hH : ∀ v, H v = h v := fun v => rfl
  have h0 : h 0 = 0 := by rw [← hH, map_zero]
  have hsub : ∀ a b, h (a - b) = h a - h b := fun a b => by rw [← hH, ← hH, ← hH, map_sub]
  have hrat : ∀ (q : ℚ) (v : Lorentz.Vector d), h ((q : ℝ) • v) = (q : ℝ) • h v := by
    intro q v; rw [← hH, ← hH, map_ratCast_smul H ℝ ℝ q v]
  have hcone : ∀ v, causallyFollows 0 v → causallyFollows 0 (h v) := by
    intro v hv; have := (hord 0 v).mp hv; rwa [h0] at this
  -- the claim on the future cone
  have hfut : ∀ v, causallyFollows 0 v → h (c • v) = c • h v := by
    intro v hv
    set y := h (c • v) - c • h v
    have hlow : ∀ q : ℚ, (q : ℝ) ≤ c → causallyFollows 0 (y + (c - q) • h v) := by
      intro q hq
      have : y + (c - q) • h v = h ((c - q) • v) := by
        rw [show (c - (q : ℝ)) • v = c • v - (q : ℝ) • v from sub_smul _ _ _, hsub, hrat]
        simp only [y]; module
      rw [this]; exact hcone _ (causallyFollows_zero_smul_of_nonneg hv (by linarith))
    have hupp : ∀ q : ℚ, c ≤ (q : ℝ) → causallyFollows 0 (-y + (q - c) • h v) := by
      intro q hq
      have : -y + (q - c) • h v = h (((q : ℝ) - c) • v) := by
        rw [show ((q : ℝ) - c) • v = (q : ℝ) • v - c • v from sub_smul _ _ _, hsub, hrat]
        simp only [y]; module
      rw [this]; exact hcone _ (causallyFollows_zero_smul_of_nonneg hv (by linarith))
    have hy : causallyFollows 0 y := causallyFollows_zero_of_approx fun ε hε => by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c - ε < c by linarith)
      exact ⟨c - q, by linarith, by linarith, hlow q hq2.le⟩
    have hny : causallyFollows 0 (-y) := causallyFollows_zero_of_approx fun ε hε => by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c < c + ε by linarith)
      exact ⟨q - c, by linarith, by linarith, hupp q hq1.le⟩
    exact sub_eq_zero.mp (eq_zero_of_causallyFollows_zero_neg hy hny)
  -- every vector is a difference of two future causal vectors
  set e₀ : Lorentz.Vector d := basis (Sum.inl 0)
  set R := ‖x.spatialPart‖ + |x.timeComponent| with hR
  have he₀ : causallyFollows 0 e₀ := by
    rw [Minkowski.causallyFollows_iff_norm, sub_zero]
    have : e₀.spatialPart = 0 := by ext i; simp [e₀]
    rw [this, norm_zero]; simp [e₀]
  have hRe : causallyFollows 0 (R • e₀) := causallyFollows_zero_smul_of_nonneg he₀ (by positivity)
  have hw : causallyFollows 0 (x + R • e₀) := by
    rw [Minkowski.causallyFollows_iff_norm, sub_zero]
    have hsp : (x + R • e₀).spatialPart = x.spatialPart := by ext i; simp [e₀]
    have htp : (x + R • e₀).timeComponent = x.timeComponent + R := by simp [e₀]
    rw [hsp, htp, hR]
    linarith [neg_abs_le x.timeComponent]
  have hx : x = (x + R • e₀) - R • e₀ := by abel
  rw [hx, _root_.smul_sub, hsub, hsub, hfut _ hw, hfut _ hRe, _root_.smul_sub]

/-! ### The Alexandrov–Zeeman theorem -/

/-- **Alexandrov–Zeeman theorem.** In `1 + d` dimensions with `d ≥ 2`, every bijection `f` of
Minkowski space such that `f` and `f⁻¹` preserve the causal order has the form
`f x = c Λ x + a` with `c > 0`, `Λ` an orthochronous Lorentz transformation and `a` a
translation. -/
theorem alexandrov_zeeman (hd : 2 ≤ d) (f : Lorentz.Vector d ≃ Lorentz.Vector d)
    (hf : ∀ x y, causallyFollows x y ↔ causallyFollows (f x) (f y)) :
    ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup d, LorentzGroup.IsOrthochronous Λ ∧
      ∃ a : Lorentz.Vector d, ∀ x, f x = c • (Λ • x) + a := by
  set g : Lorentz.Vector d ≃ Lorentz.Vector d := f.trans (Equiv.subRight (f 0)) with hg_def
  have hg_apply : ∀ x, g x = f x - f 0 := fun x => rfl
  have hg : ∀ x y, causallyFollows x y ↔ causallyFollows (g x) (g y) := by
    intro x y
    rw [hf, Minkowski.causallyFollows_iff_displacement (g x),
      Minkowski.causallyFollows_iff_displacement (f x), hg_apply, hg_apply,
      sub_sub_sub_cancel_right]
  have hgN : IsNullAuto g := ⟨nullSep_iff_of_causal (by omega) g hg, by rw [hg_apply, sub_self]⟩
  have hadd := hgN.map_add hd
  let L : Lorentz.Vector d ≃ₗ[ℝ] Lorentz.Vector d :=
    { toFun := g
      map_add' := hadd
      map_smul' := fun c x => map_smul_of_causal hg hadd c x
      invFun := g.symm
      left_inv := g.left_inv
      right_inv := g.right_inv }
  obtain ⟨c, hc, Λ, hΛ, hL⟩ := linear_causal_automorphism (by omega) L hg
  refine ⟨c, hc, Λ, hΛ, f 0, fun x => ?_⟩
  have := hL x
  change g x = _ at this
  rw [← this, hg_apply, sub_add_cancel]

/-- **Alexandrov–Zeeman theorem, both directions.** For `d ≥ 2`, a bijection of Minkowski space
is a causal automorphism iff it is a positive dilation of an orthochronous Lorentz
transformation followed by a translation. -/
theorem alexandrov_zeeman_iff (hd : 2 ≤ d) (f : Lorentz.Vector d ≃ Lorentz.Vector d) :
    (∀ x y, causallyFollows x y ↔ causallyFollows (f x) (f y)) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup d, LorentzGroup.IsOrthochronous Λ ∧
        ∃ a : Lorentz.Vector d, ∀ x, f x = c • (Λ • x) + a := by
  refine ⟨alexandrov_zeeman hd f, ?_⟩
  rintro ⟨c, hc, Λ, hΛ, a, hfx⟩ x y
  rw [hfx, hfx, causallyFollows_conformal_iff hc hΛ]

/-! ### 3. A non-affine causal automorphism in `1 + 1` dimensions -/

/-- An increasing piecewise-linear bijection of `ℝ`. -/
private noncomputable def φ (u : ℝ) : ℝ := if 0 ≤ u then 2 * u else u
/-- Its inverse. -/
private noncomputable def ψ (u : ℝ) : ℝ := if 0 ≤ u then u / 2 else u

private theorem ψ_φ (u : ℝ) : ψ (φ u) = u := by
  unfold φ ψ; split_ifs <;> linarith

private theorem φ_ψ (u : ℝ) : φ (ψ u) = u := by
  unfold φ ψ; split_ifs <;> linarith

private theorem φ_le_iff (a b : ℝ) : φ a ≤ φ b ↔ a ≤ b := by
  unfold φ; split_ifs <;> constructor <;> intro h <;> linarith

/-- Null coordinates `u = t + x`, `v = t − x` in `1 + 1` dimensions. -/
private def nu (p : Lorentz.Vector 1) : ℝ := p (Sum.inl 0) + p (Sum.inr 0)
/-- See `nu`. -/
private def nv (p : Lorentz.Vector 1) : ℝ := p (Sum.inl 0) - p (Sum.inr 0)

/-- The vector with null coordinates `(u, v)`. -/
private noncomputable def ofNull (u v : ℝ) : Lorentz.Vector 1 where
  val := Sum.elim (fun _ => (u + v) / 2) (fun _ => (u - v) / 2)

private theorem ofNull_nu_nv (p : Lorentz.Vector 1) : ofNull (nu p) (nv p) = p := by
  refine Lorentz.Vector.ext_of_apply fun μ => ?_
  rcases μ with i | i <;> rw [Subsingleton.elim i 0] <;> simp [ofNull, nu, nv]

private theorem nu_ofNull (u v : ℝ) : nu (ofNull u v) = u := by simp [ofNull, nu]; ring
private theorem nv_ofNull (u v : ℝ) : nv (ofNull u v) = v := by simp [ofNull, nv]; ring

/-- `(u, v) ↦ (φ u, v)` as a bijection of `1 + 1` Minkowski space. -/
private noncomputable def bend : Lorentz.Vector 1 ≃ Lorentz.Vector 1 where
  toFun p := ofNull (φ (nu p)) (nv p)
  invFun p := ofNull (ψ (nu p)) (nv p)
  left_inv p := by simp only [nu_ofNull, nv_ofNull, ψ_φ, ofNull_nu_nv]
  right_inv p := by simp only [nu_ofNull, nv_ofNull, φ_ψ, ofNull_nu_nv]

/-- In `1 + 1` dimensions the causal order is the product order of the null coordinates. -/
private theorem causallyFollows_iff_null (p q : Lorentz.Vector 1) :
    causallyFollows p q ↔ nu p ≤ nu q ∧ nv p ≤ nv q := by
  rw [Minkowski.causallyFollows_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  change |(q - p) (Sum.inr 0)| ≤ (q - p) (Sum.inl 0) ↔ _
  rw [apply_sub, apply_sub, abs_le]
  unfold nu nv
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem bend_causal : ∀ x y, causallyFollows x y ↔ causallyFollows (bend x) (bend y) := by
  intro x y
  rw [causallyFollows_iff_null, causallyFollows_iff_null]
  change _ ↔ nu (ofNull _ _) ≤ nu (ofNull _ _) ∧ nv (ofNull _ _) ≤ nv (ofNull _ _)
  rw [nu_ofNull, nu_ofNull, nv_ofNull, nv_ofNull, φ_le_iff]

/-- `bend` is not a dilation of a Lorentz transformation followed by a translation: an affine map
satisfies `f e + f (-e) = 2 f 0`, while `bend e + bend (-e) = e` and `bend 0 = 0` for the null
vector `e` with `(u, v) = (1, 0)`. -/
private theorem bend_not_affine : ¬ ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup 1, LorentzGroup.IsOrthochronous Λ ∧
    ∃ a : Lorentz.Vector 1, ∀ x, bend x = c • (Λ • x) + a := by
  rintro ⟨c, _, Λ, _, a, hf⟩
  set e := ofNull 1 0
  have hsum : bend e + bend (-e) = (2 : ℝ) • bend 0 := by
    rw [hf, hf, hf, Lorentz.Vector.smul_neg, Lorentz.Vector.smul_zero]
    generalize Λ • e = w
    module
  have he : bend e = ofNull 2 0 := by
    change ofNull (φ (nu e)) (nv e) = _
    rw [nu_ofNull, nv_ofNull]; norm_num [φ]
  have hne : bend (-e) = ofNull (-1) 0 := by
    change ofNull (φ (nu (-e))) (nv (-e)) = _
    have h1 : nu (-e) = -1 := by simp [nu, e, ofNull]; ring
    have h2 : nv (-e) = 0 := by simp [nv, e, ofNull]
    rw [h1, h2]; norm_num [φ]
  have h0 : bend 0 = 0 := by
    change ofNull (φ (nu 0)) (nv 0) = 0
    refine Lorentz.Vector.ext_of_apply fun μ => ?_
    rcases μ with i | i <;> simp [ofNull, nu, nv, φ]
  rw [he, hne, h0, _root_.smul_zero] at hsum
  have : (ofNull 2 0 + ofNull (-1) 0) (Sum.inl 0) = (0 : Lorentz.Vector 1) (Sum.inl 0) := by
    rw [hsum]
  norm_num [ofNull] at this

/-- In `1 + 1` dimensions the conclusion of the Alexandrov–Zeeman theorem fails. -/
theorem zeeman_fails_in_two_dimensions : ∃ f : Lorentz.Vector 1 ≃ Lorentz.Vector 1,
    (∀ x y, causallyFollows x y ↔ causallyFollows (f x) (f y)) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup 1, LorentzGroup.IsOrthochronous Λ ∧
        ∃ a : Lorentz.Vector 1, ∀ x, f x = c • (Λ • x) + a :=
  ⟨bend, bend_causal, bend_not_affine⟩

end Coelestis.SpecialRelativity
