import Coelestis.Surface.WulffGridPerimeter

/-!
# SF-09 · Equality in the weighted lattice perimeter bound

A finite set of lattice cells attaining the sharp two-dimensional perimeter
bound fills its two coordinate projections, and its aspect ratio balances
the two edge weights. Equality also forces each projection to be an integer
interval: an interior gap would create a second exposed edge in every line
through the gap. This is rigidity for finite square-grid cell sets.
-/

set_option autoImplicit false
namespace Coelestis.Surface

open Finset

/-- A finite integer set with at most one right endpoint has no interior gap. -/
private theorem gapless_of_unique_endpoint (Y : Finset ℤ)
    (hEndpoint : ∀ u ∈ Y, ∀ v ∈ Y, u + 1 ∉ Y → v + 1 ∉ Y → u = v) :
    ∀ u ∈ Y, ∀ v ∈ Y, ∀ w : ℤ, u ≤ w → w ≤ v → w ∈ Y := by
  intro u hu v hv w huw hwv
  by_contra hw
  let L := Y.filter fun y => y < w
  have huL : u ∈ L := mem_filter.mpr ⟨hu, lt_of_le_of_ne huw (fun h => hw (h ▸ hu))⟩
  let l := L.max' ⟨u, huL⟩
  let m := Y.max' ⟨v, hv⟩
  have hl : l ∈ L := max'_mem L _
  have hm : m ∈ Y := max'_mem Y _
  have hlt : l < w := (mem_filter.mp hl).2
  have hwm : w ≤ m := hwv.trans (le_max' Y v hv)
  have hl' : l + 1 ∉ Y := by
    intro h
    have hne : l + 1 ≠ w := fun he => hw (he ▸ h)
    have hMem : l + 1 ∈ L := mem_filter.mpr ⟨h, by omega⟩
    have := le_max' L _ hMem
    change l + 1 ≤ l at this
    omega
  have hm' : m + 1 ∉ Y := by
    intro h
    have := le_max' Y _ h
    change m + 1 ≤ m at this
    omega
  have := hEndpoint l (mem_filter.mp hl).1 m hm hl' hm'
  omega

/-- Every equality case for positive edge weights is a filled rectangle with balanced weights. -/
theorem wulff_grid_perimeter_rigidity (S : Finset (ℤ × ℤ)) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hEq : (wulffGridPerimeter S a b) ^ 2 = 16 * a * b * (S.card : ℝ)) :
    let X := S.image Prod.fst
    let Y := S.image Prod.snd
    S = X ×ˢ Y ∧ a * (X.card : ℝ) = b * (Y.card : ℝ) ∧
      (∀ u ∈ X, ∀ v ∈ X, ∀ w : ℤ, u ≤ w → w ≤ v → w ∈ X) ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ∀ w : ℤ, u ≤ w → w ≤ v → w ∈ Y) := by
  dsimp only
  let X := S.image Prod.fst
  let Y := S.image Prod.snd
  let T := S.image Prod.swap
  have hSwap : T.image Prod.fst = Y := by
    dsimp only [T, Y]
    rw [image_image]
    rfl
  have hSub : S ⊆ X ×ˢ Y := fun p hp =>
    mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  have hAreaNat : S.card ≤ X.card * Y.card := by
    rw [← card_product]
    exact card_le_card hSub
  have hArea : (S.card : ℝ) ≤ (X.card : ℝ) * (Y.card : ℝ) := by exact_mod_cast hAreaNat
  have hX (d : ℤ) (hd : d ≠ 0) : (X.card : ℝ) ≤ (wulffGridEdges S d).card := by
    exact_mod_cast wulff_grid_projection_le_edges S d hd
  have hY (d : ℤ) (hd : d ≠ 0) : (Y.card : ℝ) ≤ (wulffGridEdges T d).card := by
    rw [← hSwap]
    exact_mod_cast wulff_grid_projection_le_edges T d hd
  have hx₁ := hX 1 (by norm_num)
  have hx₂ := hX (-1) (by norm_num)
  have hy₁ := hY 1 (by norm_num)
  have hy₂ := hY (-1) (by norm_num)
  let P := wulffGridPerimeter S a b
  let Q := 2 * (a * (X.card : ℝ) + b * (Y.card : ℝ))
  have hP : P = a * ((wulffGridEdges S 1).card + ((wulffGridEdges S (-1)).card : ℝ)) +
      b * ((wulffGridEdges T 1).card + ((wulffGridEdges T (-1)).card : ℝ)) := rfl
  have hQP : Q ≤ P := by
    rw [hP]
    dsimp only [Q]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hx₁ hx₂) ha.le,
      mul_le_mul_of_nonneg_left (add_le_add hy₁ hy₂) hb.le]
  have hQ0 : 0 ≤ Q := by dsimp only [Q]; positivity
  have hSq := pow_le_pow_left₀ hQ0 hQP 2
  have hWeight : 0 < 16 * a * b := by positivity
  have hWeighted := mul_le_mul_of_nonneg_left hArea hWeight.le
  change P ^ 2 = _ at hEq
  have hExpand : Q ^ 2 = (16 * a * b) * ((X.card : ℝ) * (Y.card : ℝ)) +
      4 * (a * (X.card : ℝ) - b * (Y.card : ℝ)) ^ 2 := by
    dsimp only [Q]
    ring
  have hBalanceSq : (a * (X.card : ℝ) - b * (Y.card : ℝ)) ^ 2 = 0 := by
    linarith only [hSq, hEq, hWeighted, hExpand, sq_nonneg (a * (X.card : ℝ) - b * (Y.card : ℝ))]
  have hBalance : a * (X.card : ℝ) = b * (Y.card : ℝ) := by
    have hz : a * (X.card : ℝ) - b * (Y.card : ℝ) = 0 := by
      exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hBalanceSq
    exact sub_eq_zero.mp hz
  have hQSquared : Q ^ 2 = (16 * a * b) * ((X.card : ℝ) * (Y.card : ℝ)) := by
    rw [hExpand, hBalanceSq, mul_zero, add_zero]
  have hCards : (S.card : ℝ) = (X.card : ℝ) * (Y.card : ℝ) := by
    apply le_antisymm hArea
    apply le_of_mul_le_mul_left ?_ hWeight
    rw [← hQSquared]
    exact hSq.trans_eq hEq
  have hFill : S = X ×ˢ Y := by
    apply eq_of_subset_of_card_le hSub
    rw [card_product]
    exact_mod_cast hCards.ge
  have hPQ : P = Q := by
    have hSame : P ^ 2 = Q ^ 2 := by rw [hEq, hQSquared, hCards]
    exact (sq_eq_sq₀ (hQ0.trans hQP) hQ0).mp hSame
  have hTotal := hP.symm.trans hPQ
  dsimp only [Q] at hTotal
  have hCountX : (wulffGridEdges S 1).card ≤ X.card := by
    have h : ((wulffGridEdges S 1).card : ℝ) ≤ X.card := by
      apply le_of_mul_le_mul_left ?_ ha
      linarith only [hTotal, mul_le_mul_of_nonneg_left hx₂ ha.le,
        mul_le_mul_of_nonneg_left (add_le_add hy₁ hy₂) hb.le]
    exact_mod_cast h
  have hCountY : (wulffGridEdges T 1).card ≤ Y.card := by
    have h : ((wulffGridEdges T 1).card : ℝ) ≤ Y.card := by
      apply le_of_mul_le_mul_left ?_ hb
      linarith only [hTotal, mul_le_mul_of_nonneg_left hy₂ hb.le,
        mul_le_mul_of_nonneg_left (add_le_add hx₁ hx₂) ha.le]
    exact_mod_cast h
  have hGapless {A B : Finset ℤ} (hA : A.Nonempty)
      (hCard : (wulffGridEdges (A ×ˢ B) 1).card ≤ A.card) :
      ∀ u ∈ B, ∀ v ∈ B, ∀ w : ℤ, u ≤ w → w ≤ v → w ∈ B := by
    apply gapless_of_unique_endpoint B
    intro u hu v hv hu' hv'
    obtain ⟨x, hx⟩ := hA
    have hHas : B.Nonempty := ⟨u, hu⟩
    let m := B.max' hHas
    have hm : m ∈ B := max'_mem B hHas
    have hEnd : m + 1 ∉ B := by
      intro h
      have := le_max' B _ h
      change m + 1 ≤ m at this
      omega
    have hEdge (z : ℤ) (hz : z ∈ B) (hz' : z + 1 ∉ B) {i : ℤ} (hi : i ∈ A) :
        (i, z) ∈ wulffGridEdges (A ×ˢ B) 1 :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hi, hz⟩, fun h => hz' (mem_product.mp h).2⟩
    have hInj := injOn_of_surjOn_of_card_le
      (s := wulffGridEdges (A ×ˢ B) 1) (t := A) Prod.fst
      (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1)
      (fun i hi => ⟨(i, m), hEdge m hm hEnd hi, rfl⟩) hCard
    exact congrArg Prod.snd (hInj (hEdge u hu hu' hx) (hEdge v hv hv' hx) rfl)
  refine ⟨hFill, hBalance, ?_, ?_⟩
  · have hT : T = Y ×ˢ X := by
      rw [show T = S.image Prod.swap from rfl, hFill]
      ext ⟨x, y⟩
      simp only [mem_image, mem_product]
      constructor
      · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, h⟩
        have hx : v = x := congrArg Prod.fst h
        have hy : u = y := congrArg Prod.snd h
        simpa only [hx, hy] using And.intro hv hu
      · rintro ⟨hx, hy⟩
        exact ⟨(y, x), ⟨hy, hx⟩, rfl⟩
    intro u hu
    obtain ⟨p, hp, _⟩ := mem_image.mp hu
    have hn : Y.Nonempty := ⟨p.2, mem_image_of_mem _ hp⟩
    have hc : (wulffGridEdges (Y ×ˢ X) 1).card ≤ Y.card := hT ▸ hCountY
    exact hGapless hn hc u hu
  · intro u hu
    obtain ⟨p, hp, _⟩ := mem_image.mp hu
    have hn : X.Nonempty := ⟨p.1, mem_image_of_mem _ hp⟩
    have hc : (wulffGridEdges (X ×ˢ Y) 1).card ≤ X.card := hFill ▸ hCountX
    exact hGapless hn hc u hu

end Coelestis.Surface
