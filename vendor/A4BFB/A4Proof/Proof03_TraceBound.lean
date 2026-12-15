import A4Proof.Core
import A4Proof.Proof01_Foundation

/-!
# Bounds from the traceless Gram matrix

Upper and lower bounds on tr(X²), where X = G − (N/3)I, imply energy bounds in sector S4.
-/

namespace A4Proof

/-- Squared Hilbert–Schmidt norm of the traceless Gram matrix `X = G - (N/3) I₃`:
`tr(X²) = tr(G²) - N² / 3`. -/
noncomputable def tracelessNormSq (u v w : Doublet) : ℝ :=
  gramTrSq u v w - (gramTrace u v w) ^ 2 / 3

/-- Explicit decomposition of `tr(X²)` into traceless diagonal and off-diagonal parts. -/
theorem tracelessNormSq_eq (u v w : Doublet) :
    tracelessNormSq u v w =
      ((re u u - re v v) ^ 2 + (re v v - re w w) ^ 2 + (re w w - re u u) ^ 2) / 3
      + 2 * (((re u v) ^ 2 + (im u v) ^ 2)
           + ((re v w) ^ 2 + (im v w) ^ 2)
           + ((re w u) ^ 2 + (im w u) ^ 2)) := by
  unfold tracelessNormSq gramTrSq gramTrace
  ring

theorem tracelessNormSq_nonneg (u v w : Doublet) : 0 ≤ tracelessNormSq u v w := by
  rw [tracelessNormSq_eq]
  positivity

/-- Physical `rank(G) ≤ 2` lower bound: `(1/6) N² ≤ tr(X²)`. -/
theorem tracelessNormSq_lower (u v w : Doublet) :
    (gramTrace u v w) ^ 2 / 6 ≤ tracelessNormSq u v w := by
  unfold tracelessNormSq
  linarith [two_rows_trace_lower u v w]

/-- PSD upper bound: `tr(X²) ≤ (2/3) N²`. -/
theorem tracelessNormSq_upper (u v w : Doublet) :
    tracelessNormSq u v w ≤ 2 * (gramTrace u v w) ^ 2 / 3 := by
  unfold tracelessNormSq
  linarith [gram_trSq_le_trace_sq u v w]

/-- Universal spectral lower bound on `V₄` in terms of `N²` and `tr(X²)`. -/
theorem potential_ge_traceless (l : Couplings) (u v w : Doublet) :
    l.l0 / 3 * (gramTrace u v w) ^ 2
      + min l.l3 (low l) / 2 * tracelessNormSq u v w ≤ potential l u v w := by
  let m := min l.l3 (low l)
  have hm3 : m ≤ l.l3 := min_le_left _ _
  have hms : m ≤ low l := min_le_right _ _
  have hdiag_nonneg :
      0 ≤ (re u u - re v v) ^ 2 + (re v v - re w w) ^ 2 + (re w w - re u u) ^ 2 := by
    positivity
  have hdiag :
      m / 6 * ((re u u - re v v) ^ 2 + (re v v - re w w) ^ 2 + (re w w - re u u) ^ 2)
        ≤ l.l3 / 6 * ((re u u - re v v) ^ 2 + (re v v - re w w) ^ 2 + (re w w - re u u) ^ 2) := by
    nlinarith
  have hoff_nonneg :
      0 ≤ ((re u v) ^ 2 + (im u v) ^ 2)
        + ((re v w) ^ 2 + (im v w) ^ 2)
        + ((re w u) ^ 2 + (im w u) ^ 2) := by
    positivity
  have hoff_m :
      m * (((re u v) ^ 2 + (im u v) ^ 2)
         + ((re v w) ^ 2 + (im v w) ^ 2)
         + ((re w u) ^ 2 + (im w u) ^ 2))
        ≤ low l * (((re u v) ^ 2 + (im u v) ^ 2)
                 + ((re v w) ^ 2 + (im v w) ^ 2)
                 + ((re w u) ^ 2 + (im w u) ^ 2)) := by
    nlinarith
  have he1 := edge_lower l (re u v) (im u v)
  have he2 := edge_lower l (re v w) (im v w)
  have he3 := edge_lower l (re w u) (im w u)
  have hpot :
      potential l u v w =
        l.l0 / 3 * (gramTrace u v w) ^ 2
        + l.l3 / 6 * ((re u u - re v v) ^ 2 + (re v v - re w w) ^ 2 + (re w w - re u u) ^ 2)
        + edge l (re u v) (im u v)
        + edge l (re v w) (im v w)
        + edge l (re w u) (im w u) := by
    unfold potential gramTrace
    ring
  rw [hpot, tracelessNormSq_eq]
  change l.l0 / 3 * (gramTrace u v w) ^ 2 + m / 2 * _ ≤ _
  linarith

/-- When `m = min(Λ₃, s) ≤ 0`, `tr(X²) ≤ (2/3) N²` yields `V₄ ≥ ((Λ₀ + m) / 3) N²`. -/
theorem potential_trace_lower_nonpos_m (l : Couplings) (hm : min l.l3 (low l) ≤ 0)
    (u v w : Doublet) :
    (l.l0 + min l.l3 (low l)) / 3 * (gramTrace u v w) ^ 2 ≤ potential l u v w := by
  have hspec := potential_ge_traceless l u v w
  have hup := tracelessNormSq_upper u v w
  nlinarith

/-- When `m = min(Λ₃, s) ≥ 0`, the rank `≤ 2` bound `tr(X²) ≥ (1/6) N²` yields
`V₄ ≥ ((Λ₀ + m / 4) / 3) N²`. -/
theorem potential_trace_lower_nonneg_m (l : Couplings) (hm : 0 ≤ min l.l3 (low l))
    (u v w : Doublet) :
    (l.l0 + min l.l3 (low l) / 4) / 3 * (gramTrace u v w) ^ 2 ≤ potential l u v w := by
  have hspec := potential_ge_traceless l u v w
  have hlow := tracelessNormSq_lower u v w
  nlinarith

/-- Sector S4 sufficiency (standalone): whenever `Λ₀ ≥ 0`, `Λ₀ + Λ₃ ≥ 0`, and `Λ₀ + s ≥ 0`,
the quartic potential is nonnegative on all of `(ℂ²)³`. -/
theorem sector_S4_sufficient (l : Couplings)
    (h0 : 0 ≤ l.l0) (h3 : 0 ≤ l.l0 + l.l3) (hs : 0 ≤ l.l0 + low l)
    (u v w : Doublet) : 0 ≤ potential l u v w := by
  have hN2 : 0 ≤ (gramTrace u v w) ^ 2 := sq_nonneg _
  by_cases hm : min l.l3 (low l) ≤ 0
  · have hbound := potential_trace_lower_nonpos_m l hm u v w
    have hsum : 0 ≤ l.l0 + min l.l3 (low l) := by
      rcases min_cases l.l3 (low l) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]; exact h3
      · rw [hmin]; exact hs
    have hnonneg : 0 ≤ (l.l0 + min l.l3 (low l)) / 3 * (gramTrace u v w) ^ 2 := by
      positivity
    linarith
  · have hm' : 0 < min l.l3 (low l) := lt_of_not_ge hm
    have hbound := potential_trace_lower_nonneg_m l (le_of_lt hm') u v w
    have hnonneg : 0 ≤ (l.l0 + min l.l3 (low l) / 4) / 3 * (gramTrace u v w) ^ 2 := by
      positivity
    linarith

/-- Sector S4 sufficiency under `C l`: since `(43a)` already gives `0 ≤ Λ₀ + Λ₃`,
`C l`, `0 ≤ Λ₀`, and `0 ≤ Λ₀ + low l` suffice for `0 ≤ potential l u v w`. -/
theorem sector_S4_sufficient_of_C (l : Couplings) (h : C l)
    (h0 : 0 ≤ l.l0) (hs : 0 ≤ l.l0 + low l) (u v w : Doublet) :
    0 ≤ potential l u v w :=
  sector_S4_sufficient l h0 h.h43a hs u v w

/-- Bonus: rank-2 trace bound also directly covers the sub-region where `0 ≤ min(Λ₃, s)`
and `0 ≤ Λ₀ + min(Λ₃, s) / 4` (including negative `Λ₀`). -/
theorem positive_block_trace_sufficient (l : Couplings)
    (hm : 0 ≤ min l.l3 (low l)) (hbound : 0 ≤ l.l0 + min l.l3 (low l) / 4)
    (u v w : Doublet) : 0 ≤ potential l u v w := by
  have h := potential_trace_lower_nonneg_m l hm u v w
  have hN2 : 0 ≤ (gramTrace u v w) ^ 2 := sq_nonneg _
  have hnonneg : 0 ≤ (l.l0 + min l.l3 (low l) / 4) / 3 * (gramTrace u v w) ^ 2 := by
    positivity
  linarith

/-- Concrete non-emptiness witness in Sector S4 with indefinite `M` (`low l < 0 < high l`):
`(Λ₀, Λ₁, Λ₂, Λ₃, Λ₄) = (1, 1, -1/2, 1, 0)`. -/
noncomputable def witnessS4Indefinite : Couplings := ⟨1, 1, -1/2, 1, 0⟩

theorem C_witnessS4Indefinite :
    C witnessS4Indefinite ∧ 0 < witnessS4Indefinite.l0
    ∧ 0 ≤ witnessS4Indefinite.l0 + low witnessS4Indefinite
    ∧ low witnessS4Indefinite < 0 ∧ 0 < high witnessS4Indefinite := by
  have hrad : radius witnessS4Indefinite = 3 / 2 := by
    unfold radius witnessS4Indefinite
    have hsq : ((1 : ℝ) - (-1 / 2 : ℝ)) ^ 2 + (0 : ℝ) ^ 2 = (3 / 2 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hdisc : discriminant witnessS4Indefinite = -2 := by
    unfold discriminant witnessS4Indefinite; norm_num
  have hTp : Tplus witnessS4Indefinite = 5 / 2 := by
    unfold Tplus witnessS4Indefinite; norm_num
  have hTm : Tminus witnessS4Indefinite = 5 / 2 := by
    unfold Tminus witnessS4Indefinite; norm_num
  have hlow : low witnessS4Indefinite = -1 / 2 := by
    unfold low; rw [hrad]; unfold witnessS4Indefinite; norm_num
  have hhigh : high witnessS4Indefinite = 1 := by
    unfold high; rw [hrad]; unfold witnessS4Indefinite; norm_num
  have hC : C witnessS4Indefinite := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold cond43a witnessS4Indefinite; norm_num
    · unfold cond43b witnessS4Indefinite; norm_num
    · unfold cond43c witnessS4Indefinite; norm_num
    · unfold cond43d; rw [hrad]; unfold witnessS4Indefinite; norm_num
    · unfold cond43e witnessS4Indefinite; norm_num
    · intro hact
      exfalso
      unfold witnessS4Indefinite at hact
      have hsqrt : (0 : ℝ) < Real.sqrt 3 := by positivity
      have habs : |(0 : ℝ)| = 0 := by norm_num
      rw [habs] at hact
      nlinarith
    · intro _; rw [hdisc, hTm]; unfold witnessS4Indefinite; norm_num
    · intro _; rw [hdisc, hTp]; unfold witnessS4Indefinite; norm_num
    · intro hact
      exfalso
      dsimp only [witnessS4Indefinite] at hact
      norm_num at hact
  refine ⟨hC, by unfold witnessS4Indefinite; norm_num, ?_, ?_, ?_⟩
  · rw [hlow]; unfold witnessS4Indefinite; norm_num
  · rw [hlow]; norm_num
  · rw [hhigh]; norm_num

#print axioms A4Proof.tracelessNormSq_lower
#print axioms A4Proof.tracelessNormSq_upper
#print axioms A4Proof.potential_ge_traceless
#print axioms A4Proof.potential_trace_lower_nonpos_m
#print axioms A4Proof.potential_trace_lower_nonneg_m
#print axioms A4Proof.sector_S4_sufficient
#print axioms A4Proof.sector_S4_sufficient_of_C
#print axioms A4Proof.positive_block_trace_sufficient
#print axioms A4Proof.C_witnessS4Indefinite

end A4Proof
