import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# CE-22 · Rachford–Rice equation for an isothermal flash

**Theory.** In an isothermal two-phase flash, a feed of overall mole fractions `zᵢ` splits into a
vapour fraction `V` with compositions `yᵢ = Kᵢ xᵢ`, where the equilibrium ratios `Kᵢ > 0` are
fixed. Mass balance gives `xᵢ = zᵢ / (1 + V (Kᵢ - 1))`, and `Σ yᵢ - Σ xᵢ = 0` is the
Rachford–Rice equation

`f(V) = Σᵢ zᵢ (Kᵢ - 1) / (1 + V (Kᵢ - 1)) = 0`.

On `[0, 1]` every denominator is positive and `f` is strictly decreasing as soon as some
component with `zᵢ > 0` has `Kᵢ ≠ 1`. Since `f(0) = Σ zᵢ Kᵢ - 1` and `f(1) = 1 - Σ zᵢ / Kᵢ`, the
feed is between its bubble and dew points (`Σ zᵢ Kᵢ > 1` and `Σ zᵢ / Kᵢ > 1`) exactly when the
two-phase root lies in `(0, 1)`; this file proves that the root then exists and is unique.

**Setting and assumptions.** A finite component set `ι`; feed fractions `zᵢ ≥ 0` (hypothesis
`hz`) summing to one (`hSum`); composition-independent equilibrium ratios `Kᵢ > 0` (`hK`). For the
monotonicity statement, a component with `zᵢ > 0` and `Kᵢ ≠ 1` (`hNontriv`); for the root
statement, the bubble- and dew-point inequalities `hBubble`, `hDew`.

**Version.** Fixed `K`-values on the physical interval `0 ≤ V ≤ 1` (the classical Rachford–Rice
setting). The derivative formula `f' = -Σ zᵢ (Kᵢ - 1)² / (1 + V (Kᵢ - 1))²` is not used;
monotonicity is proved term by term.

**Proof sketch.** For `c = Kᵢ - 1` and `V < W` in `[0, 1]`,
`c/(1 + V c) - c/(1 + W c) = c² (W - V) / ((1 + V c)(1 + W c)) ≥ 0`, strictly if `c ≠ 0`.
Then `f(0) > 0 > f(1)`, the intermediate value theorem gives a root, and strict monotonicity
makes it unique.

**Not covered.** Composition-dependent `K`-values (equations of state or activity models),
negative flash (roots outside `[0, 1]`), multiphase flash, and convergence of Newton iteration.

Direction 31 (chemical engineering). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open Set Finset

/-- The Rachford–Rice function `f(V) = Σᵢ zᵢ (Kᵢ - 1) / (1 + V (Kᵢ - 1))`. -/
noncomputable def rachfordRice {ι : Type*} [Fintype ι] (z K : ι → ℝ) (V : ℝ) : ℝ :=
  ∑ i, z i * ((K i - 1) / (1 + V * (K i - 1)))

/-- On `[0, 1]` the flash denominators `1 + V (K - 1) = (1 - V) + V K` are positive. -/
private lemma denom_pos {K V : ℝ} (hK : 0 < K) (hV : V ∈ Icc (0 : ℝ) 1) :
    0 < 1 + V * (K - 1) := by
  rcases eq_or_lt_of_le hV.2 with h | h
  · subst h; linarith
  · nlinarith [mul_nonneg hV.1 hK.le]

/-- One Rachford–Rice term is antitone, strictly if `c ≠ 0`. -/
private lemma term_anti {c V W : ℝ} (hV : 0 < 1 + V * c) (hW : 0 < 1 + W * c) (hVW : V < W) :
    c / (1 + W * c) ≤ c / (1 + V * c) ∧ (c ≠ 0 → c / (1 + W * c) < c / (1 + V * c)) := by
  refine ⟨?_, fun hc => ?_⟩
  · rw [div_le_div_iff₀ hW hV]
    nlinarith [sq_nonneg c]
  · have hc2 : 0 < c ^ 2 := by positivity
    rw [div_lt_div_iff₀ hW hV]
    nlinarith

/-- **Monotonicity of the Rachford–Rice function**: with nonnegative feed fractions, positive
`K`-values and some component with `zᵢ > 0`, `Kᵢ ≠ 1`, `f` is strictly decreasing on `[0, 1]`. -/
theorem rachfordRice_strictAntiOn {ι : Type*} [Fintype ι] {z K : ι → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hK : ∀ i, 0 < K i) (hNontriv : ∃ i, 0 < z i ∧ K i ≠ 1) :
    StrictAntiOn (rachfordRice z K) (Icc 0 1) := by
  intro V hV W hW hVW
  unfold rachfordRice
  obtain ⟨j, hzj, hKj⟩ := hNontriv
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (term_anti (denom_pos (hK i) hV) (denom_pos (hK i) hW) hVW).1 (hz i)
  · exact mul_lt_mul_of_pos_left
      ((term_anti (denom_pos (hK j) hV) (denom_pos (hK j) hW) hVW).2
        (sub_ne_zero.mpr hKj)) hzj

/-- `f(0) = Σ zᵢ Kᵢ - 1` for feed fractions summing to one. -/
theorem rachfordRice_zero {ι : Type*} [Fintype ι] {z K : ι → ℝ} (hSum : ∑ i, z i = 1) :
    rachfordRice z K 0 = ∑ i, z i * K i - 1 := by
  unfold rachfordRice
  have hTerm : ∀ i, z i * ((K i - 1) / (1 + 0 * (K i - 1))) = z i * K i - z i :=
    fun i => by ring
  simp only [hTerm, Finset.sum_sub_distrib, hSum]

/-- `f(1) = 1 - Σ zᵢ / Kᵢ` for feed fractions summing to one and positive `K`-values. -/
theorem rachfordRice_one {ι : Type*} [Fintype ι] {z K : ι → ℝ} (hSum : ∑ i, z i = 1)
    (hK : ∀ i, 0 < K i) : rachfordRice z K 1 = 1 - ∑ i, z i / K i := by
  unfold rachfordRice
  have hTerm : ∀ i, z i * ((K i - 1) / (1 + 1 * (K i - 1))) = z i - z i / K i := by
    intro i
    have hKi := (hK i).ne'
    rw [one_mul, add_sub_cancel]
    field_simp
  simp only [hTerm, Finset.sum_sub_distrib, hSum]

/-- **Rachford–Rice root.** Between the bubble and dew points (`Σ zᵢ Kᵢ > 1`, `Σ zᵢ / Kᵢ > 1`),
the Rachford–Rice equation has exactly one root `V` in `(0, 1)`. -/
theorem rachfordRice_existsUnique_root {ι : Type*} [Fintype ι] {z K : ι → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hSum : ∑ i, z i = 1) (hK : ∀ i, 0 < K i)
    (hBubble : 1 < ∑ i, z i * K i) (hDew : 1 < ∑ i, z i / K i) :
    ∃! V, V ∈ Ioo (0 : ℝ) 1 ∧ rachfordRice z K V = 0 := by
  -- Some component with positive feed has `K ≠ 1`, otherwise `Σ zᵢ Kᵢ = Σ zᵢ = 1`.
  have hNontriv : ∃ i, 0 < z i ∧ K i ≠ 1 := by
    by_contra hNo
    push Not at hNo
    have hEq : ∑ i, z i * K i = ∑ i, z i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases eq_or_lt_of_le (hz i) with h | h
      · rw [← h, zero_mul]
      · rw [hNo i h, mul_one]
    linarith
  have hAnti := rachfordRice_strictAntiOn hz hK hNontriv
  have hf0 : 0 < rachfordRice z K 0 := by rw [rachfordRice_zero hSum]; linarith
  have hf1 : rachfordRice z K 1 < 0 := by rw [rachfordRice_one hSum hK]; linarith
  have hCont : ContinuousOn (rachfordRice z K) (Icc 0 1) := by
    unfold rachfordRice
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine continuousOn_const.mul (continuousOn_const.div ?_ fun V hV => (denom_pos (hK i) hV).ne')
    exact continuousOn_const.add (continuousOn_id.mul continuousOn_const)
  obtain ⟨V, hV, hfV⟩ :=
    intermediate_value_Icc' (zero_le_one' ℝ) hCont ⟨hf1.le, hf0.le⟩
  have hV0 : V ≠ 0 := by rintro rfl; linarith
  have hV1 : V ≠ 1 := by rintro rfl; linarith
  refine ⟨V, ⟨⟨lt_of_le_of_ne hV.1 (Ne.symm hV0), lt_of_le_of_ne hV.2 hV1⟩, hfV⟩, ?_⟩
  rintro W ⟨hW, hfW⟩
  exact hAnti.injOn (Ioo_subset_Icc_self hW) hV (hfW.trans hfV.symm)

end Coelestis.ChemicalEngineering
