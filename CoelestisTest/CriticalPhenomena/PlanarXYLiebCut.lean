import Coelestis.CriticalPhenomena.PlanarXYLiebCut
import Coelestis.CriticalPhenomena.XYDiamondHighTemperature

/-!
# Tests for the Lieb–Rivasseau reduction of CP-101

At zero coupling every induced-subgraph weight is one, so region
correlations equal free-box correlations and vanish off the diagonal.
This gives a known answer and shows that the finite Lieb–Rivasseau
hypothesis holds at `β = 0`, so the reduced CP-101 theorem applies there.
-/

set_option autoImplicit false

namespace CoelestisTest.CriticalPhenomena

open Coelestis.CriticalPhenomena

private theorem region_zero (N : ℕ) (T : Finset (ℤ × ℤ)) (x y : ℤ × ℤ) :
    planarXYRegionCorrelation N T 0 x y = planarXYCorrelation N 0 x y := by
  have hw : ∀ θ, planarXYRegionWeight N T 0 θ = planarXYWeight N 0 θ := by
    intro θ
    simp [planarXYRegionWeight, planarXYWeight]
  simp only [planarXYRegionCorrelation, planarXYCorrelation, hw]

private theorem nonneg_zero {N : ℕ} {z y : ℤ × ℤ} (hz : z ∈ planarXYBox N)
    (hy : y ∈ planarXYBox N) : 0 ≤ planarXYCorrelation N 0 z y := by
  by_cases h : z = y
  · subst y
    rw [planarXYCorrelation_self]
    exact zero_le_one
  · rw [planarXY_zero_off_diagonal N z y hz hy h]

/-- Known answer: a two-site region at zero coupling has vanishing correlation. -/
example : planarXYRegionCorrelation 3 {(0, 0), (1, 0)} 0 (0, 0) (1, 0) = 0 := by
  rw [region_zero]
  exact planarXY_zero_off_diagonal 3 (0, 0) (1, 0) (by decide) (by decide) (by decide)

/-- Known answer: the whole box is the free box. -/
example (β : ℝ) : planarXYRegionCorrelation 2 (planarXYBox 2) β (0, 0) (1, 1) =
    planarXYCorrelation 2 β (0, 0) (1, 1) :=
  planarXYRegionCorrelation_box 2 β (0, 0) (1, 1)

/-- Non-vacuity: the finite Lieb–Rivasseau hypothesis holds at zero coupling. -/
theorem liebRivasseau_zero : PlanarXYLiebRivasseau 0 := by
  intro N S B x y hS hB hx hy hyS _
  have hne : x ≠ y := fun h => hyS (h ▸ hx)
  rw [planarXY_zero_off_diagonal N x y (hS hx) hy hne]
  refine Finset.sum_nonneg fun z hz => ?_
  rw [region_zero]
  exact mul_nonneg (nonneg_zero (hS hx) (hS (hB hz))) (nonneg_zero (hS (hB hz)) hy)

/-- The reduced CP-101 theorem applies at zero coupling with the radius-two test. -/
example : ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ x y : ℤ × ℤ,
    FreeXY.freeCorrelation 0 x y ≤ A * Real.exp (-c * planarXYRadius x y) := by
  have hMass : planarXYDiamondSum 2 1 0 < 1 := by
    have h := XYFourier.diamond_high_temperature_bound (β := 0) (n := 1) (m := 2)
      le_rfl (by norm_num) (by decide) (by decide)
    norm_num at h
    exact h.trans_lt zero_lt_one
  exact planarXY_exponential_of_diamond_liebRivasseau (β := 0) (n := 1) (m := 2)
    le_rfl (by decide) (by decide) hMass liebRivasseau_zero

/-! ### Integer-current expansion -/

open XYFourier in
/-- Known answer: at zero coupling only the empty current survives, so the
expansion gives partition function `1`. -/
theorem current_partition_zero (V E : Type) [Fintype V] [DecidableEq V] [DecidableEq E]
    (s : Finset E) (D : E → V → ℤ) : moment s D 0 0 = 1 := by
  have hterm (n : ℕ) : currentSum s D 0 0 n = if n = 0 then 1 else 0 := by
    split_ifs with hn
    · subst hn
      rw [currentSum, Finset.piAntidiag_zero, Finset.filter_singleton,
        if_pos (by simp [currentCharge]), Finset.sum_singleton]
      simp [currentWeight]
    · refine Finset.sum_eq_zero fun a ha => ?_
      have hsum := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp ha).1).1
      obtain ⟨j, -, hj⟩ : ∃ j ∈ (Finset.univ : Finset (↥s × Bool)), a j ≠ 0 := by
        by_contra! h
        exact hn (hsum ▸ Finset.sum_eq_zero h)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])
  have h := moment_current_expansion s D 0 0
  have h' : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) (moment s D 0 0) := by
    convert h using 1
    funext n
    exact (hterm n).symm
  exact h'.unique (hasSum_ite_eq 0 1)

private def bondD : Unit → Fin 2 → ℤ := fun _ v => if v = 0 then 1 else -1

open XYFourier in
/-- Known answer: on a single bond the closed currents of size two are the
back-and-forth current, of weight `(β/2)^2`. -/
theorem current_single_bond (β : ℝ) :
    currentSum (Finset.univ : Finset Unit) bondD β 0 2 = β ^ 2 / 4 := by
  let u : ↥(Finset.univ : Finset Unit) := ⟨(), Finset.mem_univ _⟩
  have hJ (g : ↥(Finset.univ : Finset Unit) × Bool → ℤ) :
      ∑ j, g j = g (u, true) + g (u, false) := by
    rw [Fintype.sum_prod_type, Fintype.sum_subsingleton _ u, Fintype.sum_bool]
  have hJn (g : ↥(Finset.univ : Finset Unit) × Bool → ℕ) :
      ∑ j, g j = g (u, true) + g (u, false) := by
    rw [Fintype.sum_prod_type, Fintype.sum_subsingleton _ u, Fintype.sum_bool]
  have hext (a : ↥(Finset.univ : Finset Unit) × Bool → ℕ) (h1 : a (u, true) = 1)
      (h2 : a (u, false) = 1) : a = fun _ => 1 := by
    funext j
    obtain ⟨w, b⟩ := j
    rw [Subsingleton.elim w u]
    cases b <;> assumption
  have hfilter : ((Finset.univ : Finset (↥(Finset.univ : Finset Unit) × Bool)).piAntidiag 2).filter
      (fun a => currentCharge bondD a = 0) = {fun _ => 1} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true,
      and_true, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hc⟩
      rw [hJn] at hs
      have h0 := congrFun hc 0
      simp only [currentCharge, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      rw [hJ (fun j => (a j : ℤ) * orientedCharge bondD j 0)] at h0
      simp [orientedCharge, bondD] at h0
      exact hext a (by omega) (by omega)
    · rintro rfl
      refine ⟨by rw [hJn], funext fun v => ?_⟩
      simp only [currentCharge, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hJ (fun j => ((1 : ℕ) : ℤ) * orientedCharge bondD j v)]
      simp [orientedCharge]
  rw [currentSum, hfilter, Finset.sum_singleton,
    currentWeight, Fintype.prod_prod_type, Fintype.prod_subsingleton _ u, Fintype.prod_bool]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  ring

open XYFourier in
/-- Known answer in the box: at zero coupling the induced-subgraph partition
function expands to `1`. -/
example (N : ℕ) (T : Finset (ℤ × ℤ)) (hT : T ⊆ planarXYBox N) :
    ∫ θ, planarXYRegionWeight N T 0 θ ∂planarXYReference N = 1 := by
  have h := (planarXYRegion_currents hT 0 (x := 0) (y := 0) (by simp [planarXYBox])
    (by simp [planarXYBox])).2
  have h1 := current_partition_zero _ _ (regionEdges N T) (bondCharge N)
  have h2 := moment_current_expansion (regionEdges N T) (bondCharge N) 0 0
  rw [h1] at h2
  exact h.unique h2

open XYFourier in
/-- Non-vacuity witness for `current_path`: one traversal of a single bond has
divergence `δ_0 − δ_1`, and the lemma returns the path `0 → 1`. -/
example : Relation.ReflTransGen
    (fun u v => ∃ j : ↥(Finset.univ : Finset Unit) × Bool,
      0 < (if j.2 then 1 else 0) ∧ (if j.2 then (0 : Fin 2) else 1) = u ∧
        (if j.2 then (1 : Fin 2) else 0) = v) 0 1 := by
  let u : ↥(Finset.univ : Finset Unit) := ⟨(), Finset.mem_univ _⟩
  refine current_path bondD (fun j => if j.2 then 1 else 0)
    (fun j => if j.2 then (0 : Fin 2) else 1) (fun j => if j.2 then (1 : Fin 2) else 0) ?_ ?_
    (by decide)
  · rintro ⟨w, b⟩
    funext v
    cases b <;> fin_cases v <;> simp [orientedCharge, bondD]
  · funext v
    simp only [currentCharge, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_subsingleton _ u, Fintype.sum_bool]
    fin_cases v <;> simp [orientedCharge, bondD]

/-! Known answers for the loop-representation pairing count: two incoming and
three outgoing arrows give `3·2 = 6` maximal pairings; three incoming and one
outgoing arrow give `3`. Both match `((deg + |φ|)/2)! / |φ|!`. -/
theorem maxMatch_two_three :
    Nat.card {f : Fin 2 → Option (Fin 3) // LoopRep.IsMaxMatch f} = 6 := by
  rw [LoopRep.card_maxMatch]
  decide

theorem maxMatch_three_one :
    Nat.card {f : Fin 3 → Option (Fin 1) // LoopRep.IsMaxMatch f} = 3 := by
  rw [LoopRep.card_maxMatch]
  decide

/-- Vertex factor (17) at `in = 1`, `out = 3`: `2!/3! = 1/3`. -/
theorem vertexFactor_one_three :
    ((Int.natAbs ((3 : ℕ) - (1 : ℕ) : ℤ)).factorial : ℝ) /
      ((1 + 3 + Int.natAbs ((3 : ℕ) - (1 : ℕ) : ℤ)) / 2).factorial = 1 / 3 := by
  rw [← LoopRep.vertexFactor_eq]
  norm_num [Nat.descFactorial]

/-! ### The finite Lieb–Rivasseau inequality (CP-101.5) -/

/-- Non-vacuity witness for CP-101.5: a one-site region in the box of radius
one at `β = 1`, with the site as its own boundary. -/
example : planarXYCorrelation 1 1 (0, 0) (1, 0) ≤
    ∑ z ∈ ({(0, 0)} : Finset (ℤ × ℤ)),
      planarXYRegionCorrelation 1 {(0, 0)} 1 (0, 0) z * planarXYCorrelation 1 1 z (1, 0) :=
  planarXY_liebRivasseau zero_le_one 1 {(0, 0)} {(0, 0)} (0, 0) (1, 0)
    (by simp [planarXYBox]) le_rfl (by simp) (by simp [planarXYBox]) (by simp)
    (fun w hw _ _ _ _ => hw)

/-- Known answer: the hCut-free CP-101 theorem gives decay at zero coupling with
the radius-two test, with no Lieb–Rivasseau hypothesis left. -/
example : ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ x y : ℤ × ℤ,
    FreeXY.freeCorrelation 0 x y ≤ A * Real.exp (-c * planarXYRadius x y) := by
  have hMass : planarXYDiamondSum 2 1 0 < 1 := by
    have h := XYFourier.diamond_high_temperature_bound (β := 0) (n := 1) (m := 2)
      le_rfl (by norm_num) (by decide) (by decide)
    norm_num at h
    exact h.trans_lt zero_lt_one
  exact planarXY_exponential_of_subunit_diamond (β := 0) (n := 1) (m := 2)
    le_rfl (by decide) (by decide) hMass

/-- Known answer for identity (19)'s colour count: two copies, one red forward
and one blue backward, give `2!/(1!·1!) = 2` colourings. -/
theorem counts_two :
    Nat.card {f : Fin 2 → Bool // ∀ a, Fintype.card {i // f i = a} = 1} * (1 * 1) = 2 := by
  have h := LoopRep.card_counts 2 (fun _ : Bool => 1) (by simp)
  simpa using h

end CoelestisTest.CriticalPhenomena
