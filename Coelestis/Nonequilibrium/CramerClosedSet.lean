import Mathlib

/-!
# NE-18 · Cramér upper bound for arbitrary closed subsets of the real line

For each nonnegative r strictly below the Legendre rate everywhere
on a closed set F, extract finitely many tilted half-lines covering F.
Two fixed exponential moments take care of both unbounded tails. The
cover cardinality is independent of sample size. Each tilted event is
controlled by Markov’s inequality on an exponential normalized to have
mean one. The same bound applies to either sign of the tilt.
-/

set_option autoImplicit false
open Set Filter Topology
open MeasureTheory ProbabilityTheory
namespace Coelestis.Nonequilibrium

/-- A finite tilt certificate exists even when the closed set is unbounded. -/
theorem cramer_closed_cover (F : Set ℝ) (hf : IsClosed F) (Λ : ℝ → ℝ)
    (D : Set ℝ) (r : ℝ) {p m : ℝ} (hp : 0 < p) (hm : m < 0)
    (dp : p ∈ D) (dm : m ∈ D)
    (h : ∀ x ∈ F, ∃ t ∈ D, r < t * x - Λ t) :
    ∃ s : Finset D, ∀ x ∈ F, ∃ t ∈ s, r < t.val * x - Λ t.val := by
  classical
  let U (t : D) := {x : ℝ | r < t.val * x - Λ t.val}
  let left : D := ⟨m, dm⟩
  let right : D := ⟨p, dp⟩
  have hOpen (t : D) : IsOpen (U t) :=
    isOpen_lt continuous_const ((continuous_const.mul continuous_id).sub continuous_const)
  -- Remove the two open tails before taking a finite subcover.
  let K := F \ (U left ∪ U right)
  have hClosed : IsClosed K := hf.sdiff ((hOpen left).union (hOpen right))
  have hBound : K ⊆ Icc ((r + Λ m) / m) ((r + Λ p) / p) := by
    intro x hx
    have hmRate : m * x - Λ m ≤ r := le_of_not_gt (fun hb => hx.2 (Or.inl hb))
    have hpRate : p * x - Λ p ≤ r := le_of_not_gt (fun hb => hx.2 (Or.inr hb))
    exact ⟨(div_le_iff_of_neg hm).2 (by linarith only [hmRate]),
      (le_div_iff₀ hp).2 (by linarith only [hpRate])⟩
  have hCompact : IsCompact K := isCompact_Icc.of_isClosed_subset hClosed hBound
  have hCover : K ⊆ ⋃ t : D, U t := by
    intro x hx
    obtain ⟨t, ht, hRate⟩ := h x hx.1
    exact mem_iUnion.2 ⟨⟨t, ht⟩, hRate⟩
  obtain ⟨s, hs⟩ := hCompact.elim_finite_subcover U hOpen hCover
  have hFull : F ⊆ (U left ∪ U right) ∪ ⋃ t ∈ s, U t := by
    intro x hx
    by_cases hTail : x ∈ U left ∪ U right
    · exact Or.inl hTail
    · exact Or.inr (hs ⟨hx, hTail⟩)
  refine ⟨{left, right} ∪ s, ?_⟩
  intro x hx
  rcases hFull hx with (hl | hr) | hMiddle
  · exact ⟨left, by simp, hl⟩
  · exact ⟨right, by simp, hr⟩
  · obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 hMiddle
    exact ⟨t, Finset.mem_union_right _ ht, hx⟩

/-- Uniform finite-sample exponential upper bound with the Legendre dual
expressed through strict lower tests, avoiding any finite-rate assumption. -/
theorem cramer_closed_set_upper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (hx : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (Y : Ω → ℝ) (hy : ∀ i, IdentDistrib (X i) Y μ μ)
    (F : Set ℝ) (hf : IsClosed F) (r : ℝ) (hr : 0 ≤ r)
    {p m : ℝ} (hp : 0 < p) (hm : m < 0)
    (dp : Integrable (fun w => Real.exp (p * Y w)) μ)
    (dm : Integrable (fun w => Real.exp (m * Y w)) μ)
    (h : ∀ x ∈ F, ∃ t : ℝ, Integrable (fun w => Real.exp (t * Y w)) μ ∧
      r < t * x - cgf Y μ t) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      μ.real {w | (∑ i ∈ Finset.range n, X i w) / (n : ℝ) ∈ F} ≤
        C * Real.exp (-(n : ℝ) * r) := by
  let D : Set ℝ := {t | Integrable (fun w => Real.exp (t * Y w)) μ}
  obtain ⟨s, hCover⟩ := cramer_closed_cover F hf (cgf Y μ) D r hp hm dp dm h
  refine ⟨s.card, fun n hn => ?_⟩
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let S := ∑ i ∈ Finset.range n, X i
  let E (t : D) := {w | r < t.val * (S w / (n : ℝ)) - cgf Y μ t.val}
  have hEvent (t : D) : μ.real (E t) ≤ Real.exp (-(n : ℝ) * r) := by
    have hCoordinate (i : ℕ) :
        Integrable (fun w => Real.exp (t.val * X i w)) μ :=
      ((hy i).comp (measurable_const_mul t.val).exp).integrable_iff.2 t.property
    have hIntegrable : Integrable (fun w => Real.exp (t.val * S w)) μ :=
      hi.integrable_exp_mul_sum hx (fun i _ => hCoordinate i)
    have hCgf : cgf S μ t.val = (n : ℝ) * cgf Y μ t.val := by
      rw [hi.cgf_sum hx (fun i _ => hCoordinate i)]
      have hMgf (i : ℕ) := mgf_congr_of_identDistrib (X i) Y (hy i) t.val
      simp only [cgf, hMgf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    -- Use the normalized exponential as the Markov variable for either tilt direction.
    let W (w : Ω) := Real.exp (t.val * S w - (n : ℝ) * cgf Y μ t.val)
    let b := Real.exp ((n : ℝ) * r)
    have hb : 0 < b := zero_lt_one.trans_le
      (Real.one_le_exp_iff.mpr (mul_nonneg hnReal.le hr))
    have hW (w : Ω) : W w =
        Real.exp (-(n : ℝ) * cgf Y μ t.val) * Real.exp (t.val * S w) := by
      unfold W
      rw [← Real.exp_add]
      congr 1
      ring
    have hMean : ∫ w, W w ∂μ = 1 := by
      simp_rw [hW]
      rw [integral_const_mul, ← mgf, ← exp_cgf hIntegrable, hCgf, ← Real.exp_add]
      rw [show -(n : ℝ) * cgf Y μ t.val + (n : ℝ) * cgf Y μ t.val = 0 by ring,
        Real.exp_zero]
    have hWIntegrable : Integrable W μ := by
      rw [show W = _ from funext hW]
      exact hIntegrable.const_mul (Real.exp (-(n : ℝ) * cgf Y μ t.val))
    have hMarkov : b * μ.real {w | b ≤ W w} ≤ 1 := by
      rw [← hMean]
      exact mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ (fun w => (Real.exp_pos _).le)) hWIntegrable b
    have hSub : E t ⊆ {w | b ≤ W w} := by
      intro w hw
      change r < t.val * (S w / (n : ℝ)) - cgf Y μ t.val at hw
      have hScore : (n : ℝ) * r < t.val * S w - (n : ℝ) * cgf Y μ t.val := by
        rw [lt_sub_iff_add_lt, ← mul_div_assoc] at hw
        have hScaled := (lt_div_iff₀' hnReal).1 hw
        nlinarith only [hScaled]
      exact (Real.exp_lt_exp.mpr hScore).le
    calc
      μ.real (E t) ≤ μ.real {w | b ≤ W w} := measureReal_mono hSub
      _ ≤ 1 / b := (le_div_iff₀' hb).2 hMarkov
      _ = Real.exp (-(n : ℝ) * r) := by rw [one_div, ← Real.exp_neg, neg_mul]
  have hSub : {w | S w / (n : ℝ) ∈ F} ⊆ ⋃ t ∈ s, E t := by
    intro w hw
    obtain ⟨t, ht, hRate⟩ := hCover _ hw
    exact mem_iUnion₂.2 ⟨t, ht, hRate⟩
  have hBound : μ.real {w | S w / (n : ℝ) ∈ F} ≤
      (s.card : ℝ) * Real.exp (-(n : ℝ) * r) := calc
    μ.real {w | S w / (n : ℝ) ∈ F} ≤ μ.real (⋃ t ∈ s, E t) :=
      measureReal_mono hSub (measure_ne_top μ _)
    _ ≤ ∑ t ∈ s, μ.real (E t) := measureReal_biUnion_finset_le s E
    _ ≤ ∑ _t ∈ s, Real.exp (-(n : ℝ) * r) := Finset.sum_le_sum (fun t _ => hEvent t)
    _ = (s.card : ℝ) * Real.exp (-(n : ℝ) * r) := by simp
  simpa only [S, Finset.sum_apply] using hBound

end Coelestis.Nonequilibrium
