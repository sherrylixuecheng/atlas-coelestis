import Coelestis.Nonequilibrium.CramerRestrictedProduct
import Coelestis.Nonequilibrium.CramerClosedSet

/-!
# NE-18 · Cramér lower bound on arbitrary open sets

For every x in the open set and r strictly above its Legendre cost,
eventually the probability is at least exp(−nr)/2. This strict-test
form is dual to cramer_closed_set_upper. There is no assumption that
x is the mean of an exponential tilt, even at a bounded MGF endpoint.
A measurable real representative is used for the common law.
-/

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace Coelestis.Nonequilibrium

/-- Exponential lower test for the i.i.d. sample mean. The constant 1/2
is independent of n and hence disappears on the logarithmic scale. -/
theorem cramer_open_set_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (Y : Ω → ℝ) (hy : Measurable Y) (same : ∀ i, IdentDistrib (X i) Y μ μ)
    (G : Set ℝ) (hg : IsOpen G) (x : ℝ) (hxg : x ∈ G)
    (r : ℝ) (h : ∀ t ∈ integrableExpSet Y μ, t * x - cgf Y μ t < r) :
    ∀ᶠ n : ℕ in atTop, (1/2 : ℝ) * Real.exp (-(n : ℝ) * r) ≤
      μ.real {ω | (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ∈ G} := by
  have hr : 0 < r := by
    simpa [cgf] using h 0 (by simp [integrableExpSet])
  rcases Metric.isOpen_iff.mp hg x hxg with ⟨ε, hε, hBall⟩
  obtain ⟨N, t, hMass, hCenter, hRate⟩ :=
    cramer_truncated_center μ Y hy x r (ε / 2) (half_pos hε) hr h
  let L := cgf Y (μ.restrict {ω | |Y ω| ≤ N})
  let a := deriv L t
  let v := iteratedDeriv 2 L t
  change |a - x| < ε / 2 at hCenter
  change t * a - L t < r at hRate
  let c := t * a - L t
  -- Reserve half the rate margin for replacing the center by its neighborhood.
  let δ := min (ε / 2) ((r - c) / (2 * (|t| + 1)))
  have hδ : 0 < δ := lt_min (half_pos hε)
    (div_pos (sub_pos.mpr hRate) (by positivity))
  have hRateWindow : c + |t| * δ ≤ r := by
    have hBudget : δ * (2 * (|t| + 1)) ≤ r - c :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith only [hBudget, hδ.le, show c < r from hRate]
  -- A finite cutoff suffices for the tilted variance term to be at most 1/2.
  obtain ⟨cutoff, hCutoff⟩ := exists_nat_gt (max 1 (2 * v / δ^2))
  have hCutoffPos : 0 < cutoff := by
    exact_mod_cast ((show (0 : ℝ) < 1 by norm_num).trans_le (le_max_left _ _)).trans hCutoff
  filter_upwards [eventually_ge_atTop cutoff] with n hn
  have hnPos := hCutoffPos.trans_le hn
  have hDenom : 0 < (n : ℝ) * δ^2 := mul_pos (Nat.cast_pos.mpr hnPos) (sq_pos_of_pos hδ)
  have hTail : v / ((n : ℝ) * δ^2) ≤ 1/2 := by
    apply (div_le_iff₀ hDenom).2
    have hCast : (cutoff : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hVariance := (div_lt_iff₀ (sq_pos_of_pos hδ)).1
      ((le_max_right (1 : ℝ) (2 * v / δ^2)).trans_lt hCutoff)
    have hBound := mul_le_mul_of_nonneg_right hCast (sq_nonneg δ)
    linarith only [hVariance, hBound]
  let A : Set Ω := {ω | |(∑ i : Fin n, X i ω) / (n : ℝ) - a| < δ}
  have hWindow : A ⊆ {ω | (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ∈ G} := by
    intro ω hω
    let m := (∑ i : Fin n, X i ω) / (n : ℝ)
    have hDist : |m - x| < ε := calc
      |m - x| ≤ |m - a| + |a - x| := abs_sub_le _ _ _
      _ < δ + ε / 2 := add_lt_add hω hCenter
      _ ≤ ε := by linarith only [show δ ≤ ε / 2 from min_le_left _ _]
    have hInG : m ∈ G := hBall (by simpa [Metric.mem_ball, Real.dist_eq] using hDist)
    change (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ∈ G
    rw [← Fin.sum_univ_eq_sum_range (fun i => X i ω) n]
    exact hInG
  have hTilt := cramer_restricted_lower μ X hx hi Y hy same N hMass t δ hδ n hnPos
  have hScaled : (1/2 : ℝ) ≤ Real.exp ((n : ℝ) * r) * μ.real A := calc
    (1/2 : ℝ) ≤ 1 - v / ((n : ℝ) * δ^2) := by linarith only [hTail]
    _ ≤ Real.exp ((n : ℝ) * (c + |t| * δ)) * μ.real A := hTilt
    _ ≤ Real.exp ((n : ℝ) * r) * μ.real A :=
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hRateWindow (Nat.cast_nonneg _)))
        measureReal_nonneg
  apply le_trans _ (measureReal_mono hWindow)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact hScaled

/-- The extended-real Legendre transform, ignoring divergent moments.
In particular, a point outside the convex support can have rate +∞. -/
noncomputable def cramerLegendre {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (x : ℝ) : EReal :=
  ⨆ t : integrableExpSet Y μ, ((t.val * x - cgf Y μ t.val : ℝ) : EReal)

/-- Both large-deviation bounds in exponential-test form. The upper
bound needs two-sided exponential moments only in a neighborhood of zero.
The lower bound also covers open sets meeting the edge of the support. -/
theorem cramer_real_iid {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (Y : Ω → ℝ) (hy : Measurable Y) (same : ∀ i, IdentDistrib (X i) Y μ μ)
    (h0 : 0 ∈ interior (integrableExpSet Y μ)) :
    (∀ F : Set ℝ, IsClosed F → ∀ r : ℝ, 0 ≤ r →
      (r : EReal) < (⨅ x : F, cramerLegendre μ Y x) →
      ∃ C : ℕ, ∀ n : ℕ, 0 < n →
        μ.real {ω | (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ∈ F} ≤
          C * Real.exp (-(n : ℝ)*r)) ∧
    (∀ G : Set ℝ, IsOpen G → ∀ r : ℝ,
      (⨅ x : G, cramerLegendre μ Y x) < (r : EReal) →
      ∀ᶠ n : ℕ in atTop, (1/2 : ℝ) * Real.exp (-(n : ℝ)*r) ≤
        μ.real {ω | (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ∈ G}) := by
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hInside (t : ℝ) (ht : |t| < ε) : t ∈ integrableExpSet Y μ :=
    hBall (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
  have hPositive := half_pos hε
  have hHalf : ε / 2 < ε := half_lt_self hε
  have hPlus := hInside (ε / 2) (by rwa [abs_of_pos hPositive])
  have hMinus := hInside (-(ε / 2)) (by rwa [abs_neg, abs_of_pos hPositive])
  refine ⟨?_, ?_⟩
  · intro F hClosed r hr hRate
    apply cramer_closed_set_upper μ X hx hi Y same F hClosed r hr hPositive
      (neg_neg_of_pos hPositive) hPlus hMinus
    intro x hxF
    let z : F := ⟨x, hxF⟩
    have hAtPoint := hRate.trans_le (iInf_le (fun w : F => cramerLegendre μ Y w) z)
    change (r : EReal) <
      (⨆ t : integrableExpSet Y μ, ((t.val * x - cgf Y μ t.val : ℝ) : EReal)) at hAtPoint
    rcases lt_iSup_iff.mp hAtPoint with ⟨t, ht⟩
    exact ⟨t, t.property, EReal.coe_lt_coe_iff.mp ht⟩
  · intro G hOpen r hRate
    rcases iInf_lt_iff.mp hRate with ⟨x, hAtPoint⟩
    apply cramer_open_set_lower μ X hx hi Y hy same G hOpen x x.property r
    intro t ht
    have hAtTilt : ((t * x.val - cgf Y μ t : ℝ) : EReal) ≤ cramerLegendre μ Y x :=
      le_iSup (fun v : integrableExpSet Y μ => ((v.val * x.val - cgf Y μ v.val : ℝ) : EReal))
        ⟨t, ht⟩
    exact EReal.coe_lt_coe_iff.mp (hAtTilt.trans_lt hAtPoint)

end Coelestis.Nonequilibrium
