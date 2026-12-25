import Coelestis.CriticalPhenomena.PlanarXYLimit
import Coelestis.CriticalPhenomena.BKTDiamondBound

/-!
# CP-22 · The planar XY diamond and the endpoint of the decay regime

Four half-open sides count each lattice vertex exactly once. For a finite-box
diamond test with sum below one, strictness and finite-volume continuity exclude
the supremum from the testing set. At and above that endpoint the bound passes
to the thermodynamic limit and the diamond-boundary step
(`BKTDiamondBound`) converts it to a pointwise square bound.

The transition argument is conditional. It requires convergence,
a nonempty bounded testing region, a decay criterion below a
successful test, and the two comparisons with the diagonal corner. These
inputs are not inferred from the lattice geometry.
The critical endpoint also satisfies the lower bound, without assuming that
the infinite-volume limit is continuous in the inverse temperature.
-/

open Filter
open scoped Topology

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- Counterclockwise lattice walk from the eastern tip, with the final tip excluded. -/
def planarXYDiamondPoint (n i : ℕ) : ℤ × ℤ :=
  if i < 2 * n then (2 * (n : ℤ) - i, i)
  else if i < 4 * n then (2 * (n : ℤ) - i, 4 * (n : ℤ) - i)
  else if i < 6 * n then ((i : ℤ) - 6 * n, 4 * (n : ℤ) - i)
  else ((i : ℤ) - 6 * n, (i : ℤ) - 8 * n)

/-- The radius-2n diamond about the origin, empty by convention for n = 0. -/
def planarXYDiamond (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (8 * n)).image (planarXYDiamondPoint n)

/-- No double counting even at the four tips. -/
theorem planarXYDiamond_card (n : ℕ) : (planarXYDiamond n).card = 8 * n := by
  unfold planarXYDiamond
  refine Eq.trans (Finset.card_image_iff.mpr ?_) (Finset.card_range (8 * n))
  intro i hi j hj hij
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  unfold planarXYDiamondPoint at hij
  split_ifs at hij <;> simp only [Prod.mk.injEq] at hij <;> omega

/-- The enumeration exhausts precisely the integer ℓ¹ sphere of radius 2n. -/
theorem planarXYDiamond_mem {n : ℕ} (hn : 0 < n) (w : ℤ × ℤ) :
    w ∈ planarXYDiamond n ↔ w.1.natAbs + w.2.natAbs = 2 * n := by
  obtain ⟨a,b⟩ := w
  simp only [planarXYDiamond, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    unfold planarXYDiamondPoint at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  · intro h
    by_cases east : 0 < a ∧ 0 ≤ b
    · refine ⟨b.natAbs, by omega, ?_⟩
      rw [planarXYDiamondPoint, if_pos (by omega), Prod.mk.injEq]
      omega
    by_cases north : a ≤ 0 ∧ 0 < b
    · refine ⟨2 * n + a.natAbs, by omega, ?_⟩
      rw [planarXYDiamondPoint, if_neg (by omega), if_pos (by omega), Prod.mk.injEq]
      omega
    by_cases west : a < 0 ∧ b ≤ 0
    · refine ⟨4 * n + b.natAbs, by omega, ?_⟩
      rw [planarXYDiamondPoint, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        Prod.mk.injEq]
      omega
    · refine ⟨6 * n + a.natAbs, by omega, ?_⟩
      rw [planarXYDiamondPoint, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        Prod.mk.injEq]
      omega

/-- Every tested site is inside the finite volume, so the outside-angle
extension does not enter a successful test. -/
theorem planarXYDiamond_subset_box {n m : ℕ} (hn : 0 < n) (hm : 2 * n ≤ m) :
    planarXYDiamond n ⊆ planarXYBox m := by
  intro z hz
  have he := (planarXYDiamond_mem hn z).mp hz
  simp only [planarXYBox, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Finite free-box test at the origin. The box must contain the whole boundary. -/
noncomputable def planarXYDiamondSum (m n : ℕ) (β : ℝ) : ℝ :=
  ∑ z ∈ planarXYDiamond n, planarXYCorrelation m β (0, 0) z

/-- This continuity is finite-volume only. -/
theorem planarXYDiamondSum_continuous (m n : ℕ) : Continuous (planarXYDiamondSum m n) := by
  exact continuous_finsetSum (planarXYDiamond n) fun z _ => planarXYCorrelation_continuous m (0, 0) z

def planarXYSubunit : Set ℝ :=
  {β | 0 < β ∧ ∃ n m : ℕ, 0 < n ∧ 2 * n ≤ m ∧ planarXYDiamondSum m n β < 1}

/-- The corner lies on both boundaries. The comparisons link the origin-centred
diamond to an arbitrary pair, including the needed translation symmetry. -/
theorem planarXY_lower_from_diamond (f : (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (hsum : ∀ n : ℕ, 0 < n → 1 ≤ ∑ z ∈ planarXYDiamond n, f (0, 0) z)
    (hdiamond : ∀ n : ℕ, 0 < n → ∀ z : ℤ × ℤ, z.1.natAbs + z.2.natAbs = 2 * n →
      f (0, 0) z ≤ f (0, 0) (n, n))
    (hsquare : ∀ x y, x ≠ y → f (0, 0) (planarXYRadius x y, planarXYRadius x y) ≤ f x y)
    (x y : ℤ × ℤ) (hne : x ≠ y) :
    1 / (8 * (planarXYRadius x y : ℝ)) ≤ f x y := by
  let n := planarXYRadius x y
  have hn : 0 < n := by
    by_contra h
    apply hne
    unfold n planarXYRadius at h
    apply Prod.ext <;> omega
  have hcorner := bkt_square_lower_of_diamond_sum (planarXYDiamond n) {((n : ℤ), (n : ℤ))}
    n (f (0, 0)) (f (0, 0) (n, n)) hn (planarXYDiamond_card n) (hsum n hn)
    (fun z hz => hdiamond n hn z ((planarXYDiamond_mem hn z).mp hz))
    (by simp) (n, n) (by simp)
  exact hcorner.trans (hsquare x y hne)

/-- Derive both regimes, including the inverse-radius estimate at the critical
point itself, from finite tests and comparison hypotheses. -/
theorem planarXY_transition_of_diamond_tests (f : ℝ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (hlim : ∀ β : ℝ, 0 < β → ∀ x y,
      Tendsto (fun m => planarXYCorrelation m β x y) atTop (𝓝 (f β x y)))
    (hsmall : planarXYSubunit.Nonempty) (hlarge : BddAbove planarXYSubunit)
    (hdecay : ∀ β γ : ℝ, 0 < β → β < γ → γ ∈ planarXYSubunit →
      ∃ c : ℝ, 0 < c ∧ ∀ x y, f β x y ≤ Real.exp (-c * planarXYRadius x y))
    (hdiamond : ∀ β : ℝ, 0 < β → ∀ n : ℕ, 0 < n → ∀ z : ℤ × ℤ,
      z.1.natAbs + z.2.natAbs = 2 * n → f β (0, 0) z ≤ f β (0, 0) (n, n))
    (hsquare : ∀ β : ℝ, 0 < β → ∀ x y, x ≠ y →
      f β (0, 0) (planarXYRadius x y, planarXYRadius x y) ≤ f β x y) :
    ∃ βc : ℝ, 0 < βc ∧
      (∀ β : ℝ, 0 < β → β < βc → ∃ c : ℝ, 0 < c ∧
        ∀ x y, f β x y ≤ Real.exp (-c * planarXYRadius x y)) ∧
      (∀ β : ℝ, βc ≤ β → ∀ x y, x ≠ y →
        1 / (8 * (planarXYRadius x y : ℝ)) ≤ f β x y) := by
  have hpos : 0 < sSup planarXYSubunit := by
    obtain ⟨b, hb⟩ := hsmall
    exact lt_of_lt_of_le hb.1 (le_csSup hlarge hb)
  refine ⟨sSup planarXYSubunit, hpos, ?_, ?_⟩
  · intro β hb hlt
    obtain ⟨γ, hg, hbg⟩ := exists_lt_of_lt_csSup hsmall hlt
    exact hdecay β γ hb hbg hg
  · intro β hβ
    have hb := hpos.trans_le hβ
    refine planarXY_lower_from_diamond (f β) ?_ (hdiamond β hb) (hsquare β hb)
    intro n hn
    have hsum : Tendsto (fun m => planarXYDiamondSum m n β) atTop
        (𝓝 (∑ z ∈ planarXYDiamond n, f β (0, 0) z)) :=
      tendsto_finsetSum (planarXYDiamond n) (fun z _ => hlim β hb (0, 0) z)
    apply ge_of_tendsto hsum
    filter_upwards [eventually_ge_atTop (2 * n)] with m hm
    by_contra! hlt
    have hev : ∀ᶠ γ in 𝓝 β, planarXYDiamondSum m n γ < 1 :=
      ((planarXYDiamondSum_continuous m n).tendsto β).eventually (gt_mem_nhds hlt)
    obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp hev
    have hnext : planarXYDiamondSum m n (β + δ / 2) < 1 := by
      apply he
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith
    have hmem : β + δ / 2 ∈ planarXYSubunit :=
      ⟨by linarith, n, m, hn, hm, hnext⟩
    have := le_csSup hlarge hmem
    linarith

end Coelestis.CriticalPhenomena
