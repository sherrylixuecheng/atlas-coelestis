import CoelestisStatements.CriticalPhenomena.PlanarXYDiamond
import CoelestisStatements.CriticalPhenomena.PlanarXYZeroCoupling
import CoelestisStatements.CriticalPhenomena.PlanarXYFreeLimit

/-!
# CP-22 · Positive-temperature interval for a finite diamond test

For each nonempty diamond fitting in the box, every reference-point
correlation in the diamond sum vanishes at zero coupling. Finite-volume
continuity yields a whole positive interval on which the test is below
one. In particular this proves nonemptiness of the testing set used by
the conditional transition theorem. No box-monotonicity or spatial
correlation inequality follows from this argument.
-/

section

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.CriticalPhenomena

theorem planarXY_diamond_zero_sum (m n : ℕ) (hn : 0 < n) (hm : 2 * n ≤ m) :
    planarXYDiamondSum m n 0 = 0 := by
  unfold planarXYDiamondSum
  apply Finset.sum_eq_zero
  intro z hz
  have hne : ((0, 0) : ℤ × ℤ) ≠ z := by
    intro he
    subst z
    have h := (planarXYDiamond_mem hn (0, 0)).1 hz
    simp at h
    omega
  apply planarXY_zero_off_diagonal
  · simp [planarXYBox]
  · exact planarXYDiamond_subset_box hn hm hz
  · exact hne

theorem planarXY_positive_test_interval (m n : ℕ) (hn : 0 < n) (hm : 2 * n ≤ m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, 0 < β → β < ε → planarXYDiamondSum m n β < 1 := by
  have hlim : Tendsto (planarXYDiamondSum m n) (𝓝 0) (𝓝 0) := by
    simpa only [planarXY_diamond_zero_sum m n hn hm] using
      ((planarXYDiamondSum_continuous m n).continuousAt (x := 0)).tendsto
  have he : ∀ᶠ β in 𝓝 (0 : ℝ), planarXYDiamondSum m n β < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨ε, hε, fun β hb hlt => h β ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hb] using hlt

theorem planarXY_subunit_nonempty : planarXYSubunit.Nonempty := by
  obtain ⟨ε, hε, h⟩ := planarXY_positive_test_interval 2 1 (by decide) (by decide)
  exact ⟨ε / 2, by positivity, 1, 2, by decide, by decide,
    h (ε / 2) (by positivity) (by linarith)⟩

end Coelestis.CriticalPhenomena

end

/-!
# CP-22 · The finite diamond tests form an initial open interval

Box monotonicity reduces the volume search to the smallest admissible
square for each diamond. Temperature monotonicity makes successful tests
downward closed within positive inverse temperatures. Finite-volume
continuity excludes a finite upper endpoint. The identification of this
endpoint with the BKT transition still requires the spatial inequalities.
-/

section

set_option autoImplicit false
open Filter Topology Set
namespace Coelestis.CriticalPhenomena.FreeXY

/-- A successful larger free box cannot improve the test at smaller β. -/
theorem diamond_compare {m M n : ℕ} (hn : 0 < n) (hm : 2*n ≤ m) (hM : m ≤ M)
    {β γ : ℝ} (hb : 0 ≤ β) (hg : β ≤ γ) :
    planarXYDiamondSum m n β ≤ planarXYDiamondSum M n γ := by
  apply Finset.sum_le_sum
  intro z hz
  exact planarXY_box_beta_mono hM hb hg (by simp [planarXYBox])
    (planarXYDiamond_subset_box hn hm hz)

/-- At a fixed diamond radius only the smallest enclosing box is needed. -/
theorem subunit_iff_minimal_box (β : ℝ) :
    β ∈ planarXYSubunit ↔ 0 < β ∧ ∃ n : ℕ, 0 < n ∧ planarXYDiamondSum (2*n) n β < 1 := by
  constructor
  · rintro ⟨hb,n,m,hn,hm,h⟩
    exact ⟨hb,n,hn,lt_of_le_of_lt (diamond_compare hn le_rfl hm hb.le le_rfl) h⟩
  · rintro ⟨hb,n,hn,h⟩
    exact ⟨hb,n,2*n,hn,le_rfl,h⟩

/-- Without a boundedness assumption, a successful test exists precisely
when β is positive and a strictly larger inverse temperature passes a test. -/
theorem subunit_iff_larger (β : ℝ) :
    β ∈ planarXYSubunit ↔ 0 < β ∧ ∃ γ ∈ planarXYSubunit, β < γ := by
  constructor
  · intro h
    obtain ⟨hb,n,hn,hs⟩ := (subunit_iff_minimal_box β).mp h
    have he : ∀ᶠ γ in 𝓝[>] β, planarXYDiamondSum (2*n) n γ < 1 :=
      (((planarXYDiamondSum_continuous (2*n) n).tendsto β).mono_left
        nhdsWithin_le_nhds).eventually (gt_mem_nhds hs)
    obtain ⟨γ,hγ,hgt⟩ := (he.and (eventually_mem_nhdsWithin : ∀ᶠ γ in 𝓝[>] β, γ ∈ Ioi β)).exists
    exact ⟨hb,γ,(subunit_iff_minimal_box _).mpr ⟨hb.trans (show β < γ from hgt),n,hn,hγ⟩,hgt⟩
  · rintro ⟨hb,γ,hγ,hlt⟩
    obtain ⟨_,n,hn,hs⟩ := (subunit_iff_minimal_box γ).mp hγ
    exact (subunit_iff_minimal_box _).mpr
      ⟨hb,n,hn,lt_of_le_of_lt (diamond_compare hn le_rfl le_rfl hb.le hlt.le) hs⟩

/-- Boundedness is the remaining input for a finite endpoint of the test set. -/
theorem subunit_interval (h : BddAbove planarXYSubunit) :
    0 < sSup planarXYSubunit ∧ planarXYSubunit = Ioo 0 (sSup planarXYSubunit) := by
  obtain ⟨b,hb⟩ := planarXY_subunit_nonempty
  refine ⟨lt_of_lt_of_le hb.1 (le_csSup h hb), ?_⟩
  ext β
  rw [subunit_iff_larger, mem_Ioo]
  constructor
  · rintro ⟨hp,γ,hγ,hlt⟩
    exact ⟨hp, lt_of_lt_of_le hlt (le_csSup h hγ)⟩
  · rintro ⟨hp,hlt⟩
    exact ⟨hp, exists_lt_of_lt_csSup planarXY_subunit_nonempty hlt⟩

theorem subunit_sup_pos (h : BddAbove planarXYSubunit) :
    0 < sSup planarXYSubunit :=
  (subunit_interval h).1

end Coelestis.CriticalPhenomena.FreeXY

end
