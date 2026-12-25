import Coelestis.GeneralRelativity.HawkingPenroseHorismosBottleneck

/-! Tests for `HawkingPenroseHorismosBottleneck` (GR-14 supplement).

Model on the real line: causal future `J = [0, ∞)`, chronological future `I = (0, ∞)`, so the
horismos is `J \ I = {0}` (known answer), which is compact. The ordered sequences
`p n = -(n+1) < q n = n+1` escape every compact set, start outside `J` and end inside `I`, and
are joined by paths. Witness: all hypotheses of the bottleneck theorem hold together, and the
theorem returns a compact bottleneck at `{0}`: every path from `p n` to `q n` crosses `0`. -/

open Coelestis.GeneralRelativity

open Set Filter

/-- A crossing of the positive half-line meets its boundary point. -/
example (p : Path (-1 : ℝ) 1) : ∃ s, p s ∈ Icc (0 : ℝ) 0 := by
  obtain ⟨s, hs⟩ := hawking_penrose_path_meets_horismos
    (J := Ici (0 : ℝ)) (I := Ioi (0 : ℝ)) isClosed_Ici isOpen_Ioi Ioi_subset_Ici_self
    (by norm_num) (by norm_num) p
  exact ⟨s, hs.1, le_of_not_gt hs.2⟩

/-- Known answer: the horismos of the half-line model is the single point `0`. -/
private lemma horismos_eq : Ici (0 : ℝ) \ Ioi 0 = {0} := by
  ext x
  simp only [Set.mem_sdiff, mem_Ici, mem_Ioi, not_lt, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h2 h1
  · rintro rfl; exact ⟨le_rfl, le_rfl⟩

private lemma escape (K : Set ℝ) (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, -((n : ℝ) + 1) ∉ K ∧ (n : ℝ) + 1 ∉ K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : R < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  constructor
  · intro hmem
    have h := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at h
    linarith [h.1]
  · intro hmem
    have h := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at h
    linarith [h.2]

/-- The straight path between two reals. -/
private noncomputable def linePath (a b : ℝ) : Path a b where
  toFun t := a + (t : ℝ) * (b - a)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- Witness: the half-line model satisfies all hypotheses, so `{0}` is a compact bottleneck. -/
example : CompactTimeBottleneck (fun a b : ℝ => a < b) {0} := by
  rw [← horismos_eq]
  exact hawking_penrose_horismos_bottleneck (fun a b : ℝ => a < b) isClosed_Ici isOpen_Ioi
    Ioi_subset_Ici_self (by rw [horismos_eq]; exact isCompact_singleton)
    (fun n => -((n : ℝ) + 1)) (fun n => (n : ℝ) + 1)
    (fun n => show -((n : ℝ) + 1) < (n : ℝ) + 1 by
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    escape
    (fun n => by simp only [mem_Ici, not_le]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    (fun n => by simp only [mem_Ioi]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    (fun n => ⟨linePath _ _⟩)
