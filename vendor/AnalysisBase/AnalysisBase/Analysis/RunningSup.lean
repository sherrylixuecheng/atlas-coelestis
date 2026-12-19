import Mathlib

/-!
# The running supremum of a continuous half-line function

For `g : ℝ → ℝ` continuous on `[0, ∞)`, the **running supremum**

`runningSup g T = sSup (g '' Set.Icc 0 T)`

is the largest value `g` attains on the window `[0, T]`. It is the shape that bootstrap
quantities in a global-in-time estimate take: a horizon-indexed sup of an instantaneous norm.

The two facts a continuity-induction argument needs of such a quantity are proved here:

* it is **monotone** in the horizon `T` (`monotoneOn_runningSup`), because the windows nest;
* it is **continuous** in the horizon `T` (`continuousOn_runningSup`), which is what lets the
  clopen bootstrap run at all.

Continuity is the substantial one. The proof is uniform continuity of `g` on the compact window
`[0, T₀ + 1]`: within that window, moving the horizon by less than the modulus `δ` cannot raise
the sup by more than `ε`, because every newly admitted time `t ∈ [S, U]` satisfies
`g t ≤ g S + ε ≤ runningSup g S + ε`. Together with monotonicity that pins the running sup into
a window of width `ε` on both sides of `T₀`, which is exactly continuity there. Formulating the
estimate as the single two-sided lemma `runningSup_le_add_of_le_on_Icc` covers the tex's separate
left- and right-continuity arguments at once.

Nothing here is specific to any PDE: `g` is an arbitrary continuous real function on `[0, ∞)`.

Main declarations:

* `RunningSup.runningSup` — the definition.
* `RunningSup.bddAbove_image_Icc`, `RunningSup.le_runningSup` — the two `csSup` side conditions.
* `RunningSup.runningSup_le_add_of_le_on_Icc` — the quantitative growth estimate.
* `RunningSup.monotoneOn_runningSup`, `RunningSup.continuousOn_runningSup` — the headline pair.
-/

namespace RunningSup

open Set

/-- **The running supremum of `g` over the window `[0, T]`.**

`runningSup g T = sSup (g '' Set.Icc 0 T)`. For `T < 0` the image is empty and the value is the
junk value `sSup ∅ = 0`; every lemma below carries `0 ≤ T`. -/
noncomputable def runningSup (g : ℝ → ℝ) (T : ℝ) : ℝ := sSup (g '' Set.Icc 0 T)

/-- The value set of `g` on a window `[0, T] ⊆ [0, ∞)` is bounded above: it is the continuous
image of a compact set. This is the side condition of every `csSup` step below.

`_hT : 0 ≤ T` is kept in the signature so the hypothesis list matches the rest of the file (and
so callers never have to think about which lemmas need it), and is named with a leading
underscore because the proof does not use it: for `T < 0` the window is empty, and the empty set
is bounded above too. -/
theorem bddAbove_image_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) {T : ℝ} (_hT : 0 ≤ T) :
    BddAbove (g '' Set.Icc 0 T) :=
  (isCompact_Icc.image_of_continuousOn (hg.mono Set.Icc_subset_Ici_self)).bddAbove

/-- Every value of `g` inside the window `[0, T]` is at most the running supremum. -/
theorem le_runningSup {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) {t T : ℝ} (hT : 0 ≤ T)
    (ht : t ∈ Set.Icc 0 T) : g t ≤ runningSup g T :=
  le_csSup (bddAbove_image_Icc hg hT) ⟨t, ht, rfl⟩

/-- **The quantitative growth estimate.** If `g` nowhere exceeds `g S + ε` on the extension
window `[S, U]`, then extending the horizon from `S` to `U` raises the running supremum by at
most `ε`.

This is the whole content of the continuity proof: the new window `[0, U]` splits as
`[0, S] ∪ [S, U]`, the first piece is bounded by `runningSup g S` by definition and the second by
`g S + ε ≤ runningSup g S + ε` by hypothesis. Note `0 ≤ ε` is forced (take `t = S`) and is not
assumed. -/
theorem runningSup_le_add_of_le_on_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    {S U ε : ℝ} (hS : 0 ≤ S) (hSU : S ≤ U) (hle : ∀ t ∈ Set.Icc S U, g t ≤ g S + ε) :
    runningSup g U ≤ runningSup g S + ε := by
  have hU : (0 : ℝ) ≤ U := le_trans hS hSU
  -- Evaluating the hypothesis at `t = S` forces `0 ≤ ε`.
  have hε : (0 : ℝ) ≤ ε := by
    have h := hle S ⟨le_refl S, hSU⟩
    linarith
  have hgS : g S ≤ runningSup g S := le_runningSup hg hS ⟨hS, le_refl S⟩
  refine csSup_le ⟨g 0, 0, ⟨le_refl (0 : ℝ), hU⟩, rfl⟩ ?_
  rintro y ⟨t, ht, rfl⟩
  rcases le_total t S with h | h
  · -- `t` is in the old window: bounded by the old running supremum outright.
    have hold : g t ≤ runningSup g S := le_runningSup hg hS ⟨ht.1, h⟩
    linarith
  · -- `t` is newly admitted: bounded by `g S + ε` by hypothesis.
    have hnew := hle t ⟨h, ht.2⟩
    linarith

/-- **The running supremum is monotone in the horizon.** The windows nest, so the value sets do.
-/
theorem monotoneOn_runningSup {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) :
    MonotoneOn (runningSup g) (Set.Ici 0) := by
  intro S hS T hT hST
  have hS0 : (0 : ℝ) ≤ S := hS
  have hT0 : (0 : ℝ) ≤ T := hT
  refine csSup_le ⟨g 0, 0, ⟨le_refl (0 : ℝ), hS0⟩, rfl⟩ ?_
  rintro y ⟨t, ht, rfl⟩
  exact le_runningSup hg hT0 ⟨ht.1, le_trans ht.2 hST⟩

/-- **The running supremum is continuous in the horizon.**

Fix `T₀ ≥ 0` and `ε > 0`. Uniform continuity of `g` on the compact window `[0, T₀ + 1]` supplies
a modulus `δ₀ > 0`; take `δ = min δ₀ 1`, which keeps every competitor horizon inside that window.
For `|T - T₀| < δ` the two horizons are ordered one way or the other, and in either order
monotonicity bounds the smaller running sup by the larger while
`runningSup_le_add_of_le_on_Icc` bounds the larger by the smaller plus `ε / 2`. Hence the two
values differ by at most `ε / 2 < ε`.

This single argument replaces the source's separate right-continuity (via the window split) and
left-continuity (via the monotone limit) discussions: both are instances of the two-sided
estimate above. -/
theorem continuousOn_runningSup {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) :
    ContinuousOn (runningSup g) (Set.Ici 0) := by
  intro T₀ hT₀
  have hT₀0 : (0 : ℝ) ≤ T₀ := hT₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- Heine–Cantor on the compact window that contains every competitor horizon.
  have hsub : Set.Icc (0 : ℝ) (T₀ + 1) ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  have huc : UniformContinuousOn g (Set.Icc (0 : ℝ) (T₀ + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hg.mono hsub)
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by linarith)
  -- Moving the horizon by less than `δ₀` inside that window raises the sup by at most `ε / 2`.
  have key : ∀ S U : ℝ, 0 ≤ S → S ≤ U → U ≤ T₀ + 1 → U - S < δ₀ →
      runningSup g U ≤ runningSup g S + ε / 2 := by
    intro S U hS hSU hU hd
    refine runningSup_le_add_of_le_on_Icc hg hS hSU ?_
    intro t ht
    have htmem : t ∈ Set.Icc (0 : ℝ) (T₀ + 1) := ⟨le_trans hS ht.1, le_trans ht.2 hU⟩
    have hSmem : S ∈ Set.Icc (0 : ℝ) (T₀ + 1) := ⟨hS, le_trans hSU hU⟩
    have hdst : dist t S < δ₀ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    have hgap := hδ₀ t htmem S hSmem hdst
    rw [Real.dist_eq] at hgap
    linarith [(abs_lt.mp hgap).2]
  refine ⟨min δ₀ 1, lt_min hδ₀pos one_pos, ?_⟩
  intro T hT hdT
  have hT0 : (0 : ℝ) ≤ T := hT
  have habs : |T - T₀| < min δ₀ 1 := by rwa [Real.dist_eq] at hdT
  have hb := abs_lt.mp habs
  have hmin0 : min δ₀ 1 ≤ δ₀ := min_le_left _ _
  have hmin1 : min δ₀ 1 ≤ 1 := min_le_right _ _
  rw [Real.dist_eq, abs_lt]
  rcases le_total T T₀ with h | h
  · have hmono : runningSup g T ≤ runningSup g T₀ := monotoneOn_runningSup hg hT hT₀ h
    have hk := key T T₀ hT0 h (by linarith) (by linarith)
    constructor <;> linarith
  · have hmono : runningSup g T₀ ≤ runningSup g T := monotoneOn_runningSup hg hT₀ hT h
    have hk := key T₀ T hT₀0 h (by linarith) (by linarith)
    constructor <;> linarith

end RunningSup
