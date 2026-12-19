import Mathlib

/-!
# GR-14 · Extracting a maximizing line from arbitrarily long segments

Parameterize candidate inextendible geodesics by compact initial data K.
For each integer time window the continuous deficit compares time separation
to length. Any finite window admits a segment maximizing on all its subwindows.
If every geodesic failed in some window, its failing window would
contribute to an open cover of the compact initial data. A finite
subcover contradicts a segment maximizing through its largest window.
Compact initial data, continuous dependence and focal obstruction
still need geometric proofs.
-/

set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.GeneralRelativity

/-- No preselected limiting geodesic or convergent family is needed. -/
theorem hawking_penrose_maximizing_window_limit {G : Type*} [TopologicalSpace G]
    {K : Set G} (hk : IsCompact K) (loss : ℕ → G → ℝ)
    (hc : ∀ n, Continuous (loss n))
    (hseg : ∀ n : ℕ, ∃ g ∈ K, ∀ j ≤ n, loss j g = 0) :
    ∃ g ∈ K, ∀ j, loss j g = 0 := by
  classical
  by_contra hNoMaximizer
  -- Each initial datum would fail at least one window, giving an open cover.
  let U (n : ℕ) := {g : G | loss n g ≠ 0}
  have hOpen (n : ℕ) : IsOpen (U n) := isOpen_ne_fun (hc n) continuous_const
  have hCover : K ⊆ ⋃ n, U n := by
    intro g hg
    have hFails : ∃ n, loss n g ≠ 0 :=
      not_forall.mp (fun hZero => hNoMaximizer ⟨g, hg, hZero⟩)
    exact mem_iUnion.2 hFails
  obtain ⟨s, hFinite⟩ := hk.elim_finite_subcover U hOpen hCover
  obtain ⟨g, hg, hZero⟩ := hseg (s.sup id)
  obtain ⟨n, hn, hFail⟩ := mem_iUnion₂.1 (hFinite hg)
  exact hFail (hZero n (Finset.le_sup (f := id) hn))

/-- If completeness forces a strict loss in some window, the extracted
geodesic cannot be complete. -/
theorem hawking_penrose_incomplete_window_limit {G : Type*} [TopologicalSpace G]
    {K : Set G} (hk : IsCompact K) (loss : ℕ → G → ℝ)
    (hc : ∀ n, Continuous (loss n))
    (hseg : ∀ n : ℕ, ∃ g ∈ K, ∀ j ≤ n, loss j g = 0)
    (complete : G → Prop) (hfocus : ∀ g ∈ K, complete g → ∃ j, 0 < loss j g) :
    ∃ g ∈ K, (∀ j, loss j g = 0) ∧ ¬ complete g := by
  obtain ⟨g, hg, hZero⟩ := hawking_penrose_maximizing_window_limit hk loss hc hseg
  have hNoPositiveWindow : ¬ ∃ j, 0 < loss j g := by
    rintro ⟨j, hj⟩
    simp only [hZero j, lt_self_iff_false] at hj
  exact ⟨g, hg, hZero, fun hComplete => hNoPositiveWindow (hfocus g hg hComplete)⟩

end Coelestis.GeneralRelativity
