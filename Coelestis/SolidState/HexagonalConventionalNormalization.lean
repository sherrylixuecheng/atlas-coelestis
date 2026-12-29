import Coelestis.SolidState.HexagonalTrigonalCentering

/-!
# Sixfold rotations normalize a discrete hexagonal lattice (SS-11)

Coordinates use a basal pair of unit vectors meeting at 120 degrees and a
perpendicular axis. Sixfold symmetry splits every point into pure basal and
axial translations. A shortest basal translation and its 60-degree rotate
then generate the basal lattice by nearest-integer rounding. The axial
subgroup has a positive generator. This yields a primitive hexagonal cell
without assuming a normalized integer grid or pure translation periods.

The Bravais-type terminology is recorded in the catalogue bibliography under
`bravais1850systemes`. The crystallographic point-group conventions use Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false

namespace Coelestis.SolidState

private def hexBasalSq (x y : ℝ) : ℝ := x ^ 2 - x * y + y ^ 2

private lemma hexBasalSq_nonneg (x y : ℝ) : 0 ≤ hexBasalSq x y := by
  unfold hexBasalSq
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - y)]

private lemma hexBasalSq_pos (x y : ℝ) (h : ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0) :
    0 < hexBasalSq x y := by
  have hn : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hn
    exact h (Prod.ext hn.1 (Prod.ext hn.2 rfl))
  unfold hexBasalSq
  rcases hn with hx | hy
  · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y, sq_nonneg (x - y)]
  · nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy, sq_nonneg (x - y)]

private lemma shortest_hex_basal (N : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    (hBasal : ∃ x y : ℝ, (x, y, 0) ∈ N ∧ ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0) :
    ∃ u v : ℝ, (u, v, 0) ∈ N ∧ ((u, v, 0) : ℝ × ℝ × ℝ) ≠ 0 ∧
      ∀ x y : ℝ, (x, y, 0) ∈ N → ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0 → hexBasalSq u v ≤ hexBasalSq x y := by
  obtain ⟨x₀, y₀, hp₀, hp₀ne⟩ := hBasal
  let C := hexBasalSq x₀ y₀
  have hC : 0 ≤ C := hexBasalSq_nonneg _ _
  let T : Set (ℝ × ℝ × ℝ) :=
    {p | p ∈ N ∧ p.2.2 = 0 ∧ p ≠ 0 ∧ hexBasalSq p.1 p.2.1 ≤ C}
  have hFinite : T.Finite := by
    have hNF := Metric.finite_isBounded_inter_isClosed
      (s := (N : Set (ℝ × ℝ × ℝ))) DiscreteTopology.isDiscrete
      (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ × ℝ)) (r := C + 1))
      AddSubgroup.isClosed_of_discreteTopology
    apply hNF.subset
    rintro ⟨x, y, z⟩ ⟨hp, hz, _, hq⟩
    change z = 0 at hz
    subst z
    change hexBasalSq x y ≤ C at hq
    have hx : |x| ^ 2 ≤ (C + 1) ^ 2 := by
      rw [sq_abs]
      unfold hexBasalSq at hq
      nlinarith [sq_nonneg (x - y), sq_nonneg y, sq_nonneg C]
    have hy : |y| ^ 2 ≤ (C + 1) ^ 2 := by
      rw [sq_abs]
      unfold hexBasalSq at hq
      nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg C]
    have hR : 0 ≤ C + 1 := by linarith
    refine ⟨?_, hp⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact (sq_le_sq₀ (abs_nonneg _) hR).mp hx
    · exact (sq_le_sq₀ (abs_nonneg _) hR).mp hy
    · simpa using hR
  obtain ⟨⟨u, v, w⟩, ⟨huv, hw, huvne, hq⟩, hMin⟩ :=
    Set.exists_min_image T (fun p => hexBasalSq p.1 p.2.1) hFinite
      ⟨(x₀, y₀, 0), hp₀, rfl, hp₀ne, le_rfl⟩
  change w = 0 at hw
  subst w
  refine ⟨u, v, huv, huvne, fun x y hp hpne => ?_⟩
  by_cases hqxy : hexBasalSq x y ≤ C
  · exact hMin (x, y, 0) ⟨hp, rfl, hpne, hqxy⟩
  · exact hq.trans (le_of_not_ge hqxy)

private lemma rounded_hex_parallelogram (a b : ℝ) (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    a ^ 2 + a * b + b ^ 2 ≤ 3 / 4 := by
  have hA := (sq_le_sq₀ (abs_nonneg a) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 ha
  have hB := (sq_le_sq₀ (abs_nonneg b) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 hb
  rw [sq_abs] at hA hB
  have hAB : a * b ≤ (1 / 2 : ℝ) * (1 / 2) := by
    calc
      _ ≤ |a * b| := le_abs_self _
      _ = |a| * |b| := abs_mul _ _
      _ ≤ _ := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  linarith

private lemma hex_basal_generated (N : AddSubgroup (ℝ × ℝ × ℝ))
    (u v : ℝ) (hPos : 0 < hexBasalSq u v) (hU : (u, v, 0) ∈ N)
    (hV : (u - v, u, 0) ∈ N)
    (hMin : ∀ x y : ℝ, (x, y, 0) ∈ N → ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0 → hexBasalSq u v ≤ hexBasalSq x y)
    (x y : ℝ) : (x, y, 0) ∈ N ↔ ∃ i j : ℤ,
      x = i * u + j * (u - v) ∧ y = i * v + j * u := by
  have hComb (i j : ℤ) : ((i : ℝ) * u + j * (u - v), (i : ℝ) * v + j * u, 0) ∈ N := by
    simpa only [Prod.smul_mk, Prod.mk_add_mk, zsmul_eq_mul', zero_mul, mul_zero, add_zero, mul_comm] using
      N.add_mem (N.zsmul_mem hU i) (N.zsmul_mem hV j)
  constructor
  · intro hp
    let D := hexBasalSq u v
    have hD : D ≠ 0 := hPos.ne'
    let α := (u * x - (u - v) * y) / D
    let β := (u * y - v * x) / D
    have hx : x = α * u + β * (u - v) := by
      dsimp only [α, β]
      field_simp [hD]
      dsimp [D, hexBasalSq]
      ring
    have hy : y = α * v + β * u := by
      dsimp only [α, β]
      field_simp [hD]
      dsimp [D, hexBasalSq]
      ring
    let i := round α
    let j := round β
    let dx := x - ((i : ℝ) * u + j * (u - v))
    let dy := y - ((i : ℝ) * v + j * u)
    have hRem : (dx, dy, 0) ∈ N := by
      simpa only [dx, dy, Prod.mk_sub_mk, sub_self] using N.sub_mem hp (hComb i j)
    have hdx : dx = (α - i) * u + (β - j) * (u - v) := by dsimp only [dx]; rw [hx]; ring
    have hdy : dy = (α - i) * v + (β - j) * u := by dsimp only [dy]; rw [hy]; ring
    have hSq : hexBasalSq dx dy = D * ((α - i) ^ 2 + (α - i) * (β - j) + (β - j) ^ 2) := by
      rw [hdx, hdy]
      dsimp only [D, hexBasalSq]
      ring
    have hBound := rounded_hex_parallelogram _ _ (abs_sub_round α) (abs_sub_round β)
    have hSmall : hexBasalSq dx dy < D := by
      rw [hSq]
      calc
        _ ≤ D * (3 / 4) := mul_le_mul_of_nonneg_left hBound hPos.le
        _ < D := by linarith
    have hZero : ((dx, dy, 0) : ℝ × ℝ × ℝ) = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hMin dx dy hRem hn)) hSmall
    have hdx₀ : dx = 0 := congrArg Prod.fst hZero
    have hdy₀ : dy = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hZero
    exact ⟨i, j, sub_eq_zero.mp hdx₀, sub_eq_zero.mp hdy₀⟩
  · rintro ⟨i, j, rfl, rfl⟩
    exact hComb i j

private lemma hex_axis_period (N : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    (hAxial : ∃ z : ℝ, (0, 0, z) ∈ N ∧ z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, (0, 0, z) ∈ N ↔ ∃ k : ℤ, z = c * k := by
  let axis : ℝ →+ (ℝ × ℝ × ℝ) :=
    { toFun := fun t => (0, 0, t)
      map_zero' := rfl
      map_add' := fun t u => Prod.ext (zero_add 0).symm (Prod.ext (zero_add 0).symm rfl) }
  let H := N.comap axis
  let f : H → N := fun t => ⟨axis t, t.property⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    change Continuous (fun t : H => ((0 : ℝ), (0 : ℝ), (t : ℝ)))
    fun_prop
  have hInj : Function.Injective f := by
    intro t u htu
    apply Subtype.ext
    exact congrArg (fun q : N => q.val.2.2) htu
  have hDiscrete : DiscreteTopology H := DiscreteTopology.of_continuous_injective hf hInj
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).mp
    (AddSubgroup.isAddCyclic_iff_discreteTopology.mpr hDiscrete)
  have hg0 : g ≠ 0 := by
    intro h
    obtain ⟨z, hz, hzne⟩ := hAxial
    have hzH : z ∈ H := hz
    rw [← hg, h] at hzH
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hzH
    exact hzne (by simpa only [zsmul_zero] using hk.symm)
  have hGen : AddSubgroup.zmultiples |g| = H := by
    rcases le_or_gt 0 g with hPos | hNeg
    · simpa only [abs_of_nonneg hPos] using hg
    · simpa only [abs_of_neg hNeg, AddSubgroup.zmultiples_neg] using hg
  refine ⟨|g|, abs_pos.mpr hg0, fun z => ?_⟩
  change z ∈ H ↔ ∃ k : ℤ, z = |g| * k
  rw [← hGen, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul']
  exact exists_congr fun k => eq_comm

/-- Applying the sixty-degree rotation to the displacement between a lattice point and its
rotate gives the negative basal component. The axial component is the remaining lattice point. -/
theorem hex_sixfold_pure_components (N : AddSubgroup (ℝ × ℝ × ℝ))
    (hRotate : ∀ x y z : ℝ, (x, y, z) ∈ N → (x - y, x, z) ∈ N)
    (x y z : ℝ) (hp : (x, y, z) ∈ N) : (x, y, 0) ∈ N ∧ (0, 0, z) ∈ N := by
  have hd : (-y, x - y, 0) ∈ N := by
    simpa only [Prod.mk_sub_mk, sub_self, sub_sub_cancel_left] using
      N.sub_mem (hRotate x y z hp) hp
  have hr := hRotate (-y) (x - y) 0 hd
  have he : -(((-y) - (x - y), -y, 0) : ℝ × ℝ × ℝ) = (x, y, 0) := by
    exact Prod.ext (by change -((-y) - (x - y)) = x; ring)
      (Prod.ext (by change -(-y) = y; ring) (neg_zero : -(0 : ℝ) = 0))
  have hb : (x, y, 0) ∈ N := he ▸ N.neg_mem hr
  have ha : (0, 0, z) ∈ N := by
    simpa only [Prod.mk_sub_mk, sub_self, sub_zero] using N.sub_mem hp hb
  exact ⟨hb, ha⟩

/-- In a sixfold frame, a nonzero shortest basal vector, its sixty-degree rotate,
and a positive axial period give all lattice points with independent integer coefficients. -/
theorem hex_sixfold_real_conventional_cell (N : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    (hBasal : ∃ x y : ℝ, (x, y, 0) ∈ N ∧ ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0)
    (hAxial : ∃ z : ℝ, (0, 0, z) ∈ N ∧ z ≠ 0)
    (hRotate : ∀ x y z : ℝ, (x, y, z) ∈ N → (x - y, x, z) ∈ N) :
    ∃ u v c : ℝ, 0 < u ^ 2 - u * v + v ^ 2 ∧ 0 < c ∧
      ∀ x y z : ℝ, (x, y, z) ∈ N ↔ ∃ i j k : ℤ,
        x = i * u + j * (u - v) ∧ y = i * v + j * u ∧ z = c * k := by
  obtain ⟨u, v, huv, huvne, hMin⟩ := shortest_hex_basal N hBasal
  have hPos := hexBasalSq_pos u v huvne
  obtain ⟨c, hc, hAxis⟩ := hex_axis_period N hAxial
  have hGrid := hex_basal_generated N u v hPos huv (hRotate u v 0 huv) hMin
  refine ⟨u, v, c, hPos, hc, fun x y z => ⟨?_, ?_⟩⟩
  · intro hp
    obtain ⟨hb, ha⟩ := hex_sixfold_pure_components N hRotate x y z hp
    obtain ⟨i, j, hi, hj⟩ := (hGrid x y).mp hb
    obtain ⟨k, hk⟩ := (hAxis z).mp ha
    exact ⟨i, j, k, hi, hj, hk⟩
  · rintro ⟨i, j, k, hi, hj, hk⟩
    simpa only [Prod.mk_add_mk, zero_add, add_zero] using
      N.add_mem ((hGrid x y).mpr ⟨i, j, hi, hj⟩) ((hAxis z).mpr ⟨k, hk⟩)

end Coelestis.SolidState
