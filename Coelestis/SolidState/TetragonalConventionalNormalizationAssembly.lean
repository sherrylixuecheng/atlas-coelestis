import Coelestis.SolidState.MonoclinicCentering

/-!
# Quarter-turn normalization of an actual discrete lattice (SS-11)

A shortest nonzero basal translation and its quarter-turn rotate generate a
square primitive basal sublattice. Twice any translation has pure basal and
axial parts in the lattice. The normalized half-grid quotient has either no
mixed offset or the body offset: a quarter-turn interchanges the two basal
parities, and the pure basal lattice excludes all nonzero basal-only offsets.

Catalogue bibliography: Bravais (`bravais1850systemes`) for the lattice types
and Hahn, *International Tables for Crystallography*, Vol. A
(`hahn2006international`) for the crystallographic conventions.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

private def squareBasalSq (x y : ℝ) : ℝ := x ^ 2 + y ^ 2

private lemma squareBasalSq_nonneg (x y : ℝ) : 0 ≤ squareBasalSq x y := by
  unfold squareBasalSq
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - y)]

private lemma squareBasalSq_pos (x y : ℝ) (h : ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0) :
    0 < squareBasalSq x y := by
  have hn : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hn
    exact h (Prod.ext hn.1 (Prod.ext hn.2 rfl))
  unfold squareBasalSq
  rcases hn with hx | hy
  · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y, sq_nonneg (x - y)]
  · nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy, sq_nonneg (x - y)]

private lemma shortest_square_basal (N : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    (hBasal : ∃ x y : ℝ, (x, y, 0) ∈ N ∧ ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0) :
    ∃ u v : ℝ, (u, v, 0) ∈ N ∧ ((u, v, 0) : ℝ × ℝ × ℝ) ≠ 0 ∧
      ∀ x y : ℝ, (x, y, 0) ∈ N → ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0 → squareBasalSq u v ≤ squareBasalSq x y := by
  obtain ⟨x₀, y₀, hp₀, hp₀ne⟩ := hBasal
  let C := squareBasalSq x₀ y₀
  have hC : 0 ≤ C := squareBasalSq_nonneg _ _
  let T : Set (ℝ × ℝ × ℝ) :=
    {p | p ∈ N ∧ p.2.2 = 0 ∧ p ≠ 0 ∧ squareBasalSq p.1 p.2.1 ≤ C}
  have hFinite : T.Finite := by
    have hNF := Metric.finite_isBounded_inter_isClosed
      (s := (N : Set (ℝ × ℝ × ℝ))) DiscreteTopology.isDiscrete
      (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ × ℝ)) (r := C + 1))
      AddSubgroup.isClosed_of_discreteTopology
    apply hNF.subset
    rintro ⟨x, y, z⟩ ⟨hp, hz, _, hq⟩
    change z = 0 at hz
    subst z
    change squareBasalSq x y ≤ C at hq
    have hx : |x| ^ 2 ≤ (C + 1) ^ 2 := by
      rw [sq_abs]
      unfold squareBasalSq at hq
      nlinarith [sq_nonneg (x - y), sq_nonneg y, sq_nonneg C]
    have hy : |y| ^ 2 ≤ (C + 1) ^ 2 := by
      rw [sq_abs]
      unfold squareBasalSq at hq
      nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg C]
    have hR : 0 ≤ C + 1 := by linarith
    refine ⟨?_, hp⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact (sq_le_sq₀ (abs_nonneg _) hR).mp hx
    · exact (sq_le_sq₀ (abs_nonneg _) hR).mp hy
    · simpa using hR
  obtain ⟨⟨u, v, w⟩, ⟨huv, hw, huvne, hq⟩, hMin⟩ :=
    Set.exists_min_image T (fun p => squareBasalSq p.1 p.2.1) hFinite
      ⟨(x₀, y₀, 0), hp₀, rfl, hp₀ne, le_rfl⟩
  change w = 0 at hw
  subst w
  refine ⟨u, v, huv, huvne, fun x y hp hpne => ?_⟩
  by_cases hqxy : squareBasalSq x y ≤ C
  · exact hMin (x, y, 0) ⟨hp, rfl, hpne, hqxy⟩
  · exact hq.trans (le_of_not_ge hqxy)

private lemma rounded_square_parallelogram (a b : ℝ) (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    a ^ 2 + b ^ 2 ≤ 1 / 2 := by
  have hA := (sq_le_sq₀ (abs_nonneg a) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 ha
  have hB := (sq_le_sq₀ (abs_nonneg b) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 hb
  rw [sq_abs] at hA hB
  linarith

private lemma square_basal_generated (N : AddSubgroup (ℝ × ℝ × ℝ))
    (u v : ℝ) (hPos : 0 < squareBasalSq u v) (hU : (u, v, 0) ∈ N)
    (hV : (-v, u, 0) ∈ N)
    (hMin : ∀ x y : ℝ, (x, y, 0) ∈ N → ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0 → squareBasalSq u v ≤ squareBasalSq x y)
    (x y : ℝ) : (x, y, 0) ∈ N ↔ ∃ i j : ℤ,
      x = i * u - j * v ∧ y = i * v + j * u := by
  have hComb (i j : ℤ) : ((i : ℝ) * u - j * v, (i : ℝ) * v + j * u, 0) ∈ N := by
    simpa only [Prod.smul_mk, Prod.mk_add_mk, zsmul_eq_mul', zero_mul, mul_zero, add_zero, mul_comm, mul_neg, neg_mul, sub_eq_add_neg] using
      N.add_mem (N.zsmul_mem hU i) (N.zsmul_mem hV j)
  constructor
  · intro hp
    let D := squareBasalSq u v
    have hD : D ≠ 0 := hPos.ne'
    let α := (u * x + v * y) / D
    let β := (u * y - v * x) / D
    have hx : x = α * u - β * v := by
      dsimp only [α, β]
      field_simp [hD]
      dsimp [D, squareBasalSq]
      ring
    have hy : y = α * v + β * u := by
      dsimp only [α, β]
      field_simp [hD]
      dsimp [D, squareBasalSq]
      ring
    let i := round α
    let j := round β
    let dx := x - ((i : ℝ) * u - j * v)
    let dy := y - ((i : ℝ) * v + j * u)
    have hRem : (dx, dy, 0) ∈ N := by
      simpa only [dx, dy, Prod.mk_sub_mk, sub_self] using N.sub_mem hp (hComb i j)
    have hdx : dx = (α - i) * u - (β - j) * v := by dsimp only [dx]; rw [hx]; ring
    have hdy : dy = (α - i) * v + (β - j) * u := by dsimp only [dy]; rw [hy]; ring
    have hSq : squareBasalSq dx dy = D * ((α - i) ^ 2 + (β - j) ^ 2) := by
      rw [hdx, hdy]
      dsimp only [D, squareBasalSq]
      ring
    have hBound := rounded_square_parallelogram _ _ (abs_sub_round α) (abs_sub_round β)
    have hSmall : squareBasalSq dx dy < D := by
      rw [hSq]
      calc
        _ ≤ D * (1 / 2) := mul_le_mul_of_nonneg_left hBound hPos.le
        _ < D := by linarith
    have hZero : ((dx, dy, 0) : ℝ × ℝ × ℝ) = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hMin dx dy hRem hn)) hSmall
    have hdx₀ : dx = 0 := congrArg Prod.fst hZero
    have hdy₀ : dy = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hZero
    exact ⟨i, j, sub_eq_zero.mp hdx₀, sub_eq_zero.mp hdy₀⟩
  · rintro ⟨i, j, rfl, rfl⟩
    exact hComb i j

private lemma square_axis_period (N : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology N]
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

private lemma tetragonal_half_integer (t : ℝ) (n : ℤ) (ht : 2 * t = n) :
    ∃ (m : ℤ) (i : Fin 2), t = (m : ℝ) + orthoHalf i := by
  have hParity : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hParity with hEven | hOdd
  · refine ⟨n / 2, 0, ?_⟩
    have hn : n = 2 * (n / 2) := by omega
    have hn' : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) := by exact_mod_cast hn
    norm_num [orthoHalf]
    linarith
  · refine ⟨n / 2, 1, ?_⟩
    have hn : n = 2 * (n / 2) + 1 := by omega
    have hn' : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hn
    norm_num [orthoHalf]
    linarith

private lemma tetragonal_half_carry (i j : Fin 2) :
    ∃ k : ℤ, orthoHalf i + orthoHalf j - orthoHalf (i + j) = k := by
  fin_cases i <;> fin_cases j
  · exact ⟨0, by norm_num [orthoHalf]⟩
  · exact ⟨0, by norm_num [orthoHalf]⟩
  · exact ⟨0, by norm_num [orthoHalf]⟩
  · exact ⟨1, by norm_num [orthoHalf, show (1 : Fin 2) + 1 = 0 by decide]⟩

private lemma square_coefficients_unique (u v x y x' y' : ℝ) (hPos : 0 < squareBasalSq u v)
    (hx : x * u - y * v = x' * u - y' * v) (hy : x * v + y * u = x' * v + y' * u) :
    x = x' ∧ y = y' := by
  constructor
  · apply mul_right_cancel₀ hPos.ne'
    unfold squareBasalSq
    linear_combination u * hx + v * hy
  · apply mul_right_cancel₀ hPos.ne'
    unfold squareBasalSq
    linear_combination u * hy - v * hx

private lemma quarter_turn_half_grid (W : AddSubgroup (ℝ × ℝ × ℝ))
    (hBasal : ∀ x y : ℝ, (x, y, 0) ∈ W ↔ ∃ i j : ℤ, x = i ∧ y = j)
    (hAxial : ∀ z : ℝ, (0, 0, z) ∈ W ↔ ∃ k : ℤ, z = k)
    (hRotate : ∀ x y z : ℝ, (x, y, z) ∈ W → (-y, x, z) ∈ W) :
    (orthoCenters W = orthoP ∨ orthoCenters W = orthoI) ∧
      ∀ x y z : ℝ, (x, y, z) ∈ W ↔ ∃ (i j k : ℤ) (r : OrthoParity),
        r ∈ orthoCenters W ∧ x = i + orthoHalf r.1 ∧
        y = j + orthoHalf r.2.1 ∧ z = k + orthoHalf r.2.2 := by
  have hPeriod (i j k : ℤ) : ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ W := by
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using
      W.add_mem ((hBasal _ _).mpr ⟨i, j, rfl, rfl⟩) ((hAxial _).mpr ⟨k, rfl⟩)
  have hNoHalf : ¬ ∃ k : ℤ, (1 / 2 : ℝ) = k := by
    rintro ⟨k, hk⟩
    have he : (1 : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
    have he' : (1 : ℤ) = 2 * k := by exact_mod_cast he
    omega
  have hAdd (r : OrthoParity) (hr : r ∈ orthoCenters W) (s : OrthoParity)
      (hs : s ∈ orthoCenters W) : r + s ∈ orthoCenters W := by
    obtain ⟨i, hi⟩ := tetragonal_half_carry r.1 s.1
    obtain ⟨j, hj⟩ := tetragonal_half_carry r.2.1 s.2.1
    obtain ⟨k, hk⟩ := tetragonal_half_carry r.2.2 s.2.2
    have hPeriod' := hPeriod i j k
    have he : orthoSite r + orthoSite s - orthoSite (r + s) = ((i : ℝ), (j : ℝ), (k : ℝ)) :=
      Prod.ext hi (Prod.ext hj hk)
    rw [← he] at hPeriod'
    change orthoSite (r + s) ∈ W
    simpa only [sub_sub_cancel] using W.sub_mem (W.add_mem hr hs) hPeriod'
  have hPlane (r : OrthoParity) (hr : r ∈ orthoCenters W) (hz : r.2.2 = 0) : r = 0 := by
    rcases r with ⟨i, j, k⟩
    change k = 0 at hz
    subst k
    have hR : (orthoHalf i, orthoHalf j, 0) ∈ W := by
      simpa [orthoCenters, orthoSite, orthoHalf] using hr
    obtain ⟨m, n, hi, hj⟩ := (hBasal _ _).mp hR
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hNoHalf ⟨n, by simpa [orthoHalf] using hj⟩).elim
    · exact (hNoHalf ⟨m, by simpa [orthoHalf] using hi⟩).elim
    · exact (hNoHalf ⟨m, by simpa [orthoHalf] using hi⟩).elim
  have hAxis : (0, 0, 1) ∉ orthoCenters W := by
    intro h
    apply hNoHalf
    apply (hAxial _).mp
    simpa [orthoCenters, orthoSite, orthoHalf] using h
  have hZero : (0 : OrthoParity) ∈ orthoCenters W := by
    change orthoSite 0 ∈ W
    have he : orthoSite (0 : OrthoParity) = 0 := by
      apply Prod.ext
      · change orthoHalf 0 = 0; simp [orthoHalf]
      · apply Prod.ext <;> change orthoHalf 0 = 0 <;> simp [orthoHalf]
    rw [he]
    exact W.zero_mem
  have hClass : orthoCenters W = orthoP ∨ orthoCenters W = orthoI := by
    rcases monoclinic_half_grid_centering (orthoCenters W) hZero hAdd hPlane hAxis with h | h | h | h
    · exact Or.inl h
    · have hp : (1, 0, 1) ∈ orthoCenters W := by rw [h]; simp
      have h₀ : (1 / 2, 0, 1 / 2) ∈ W := by simpa [orthoCenters, orthoSite, orthoHalf] using hp
      have h₁ : (0, 1 / 2, 1 / 2) ∈ W := by simpa using hRotate _ _ _ h₀
      have hbad : (0, 1, 1) ∈ orthoCenters W := by simpa [orthoCenters, orthoSite, orthoHalf] using h₁
      rw [h] at hbad
      exact (by decide : (0, 1, 1) ∉ ({0, (1, 0, 1)} : Set OrthoParity)) hbad |>.elim
    · have hp : (0, 1, 1) ∈ orthoCenters W := by rw [h]; simp
      have h₀ : (0, 1 / 2, 1 / 2) ∈ W := by simpa [orthoCenters, orthoSite, orthoHalf] using hp
      have h₁ : (-(1 / 2), 0, 1 / 2) ∈ W := hRotate _ _ _ h₀
      have h₂ : (1 / 2, 0, 1 / 2) ∈ W := by
        convert W.add_mem h₁ (hPeriod 1 0 0) using 1 <;> norm_num [Prod.mk_add_mk]
      have hbad : (1, 0, 1) ∈ orthoCenters W := by simpa [orthoCenters, orthoSite, orthoHalf] using h₂
      rw [h] at hbad
      exact (by decide : (1, 0, 1) ∉ ({0, (0, 1, 1)} : Set OrthoParity)) hbad |>.elim
    · exact Or.inr h
  refine ⟨hClass, fun x y z => ⟨?_, ?_⟩⟩
  · intro hp
    have hTwiceRotate : (-x, -y, z) ∈ W := by simpa using hRotate (-y) x z (hRotate x y z hp)
    have hb : (2 * x, 2 * y, 0) ∈ W := by
      have he : (x, y, z) - (-x, -y, z) = (2 * x, 2 * y, 0) :=
        Prod.ext (by change x - -x = 2 * x; ring)
          (Prod.ext (by change y - -y = 2 * y; ring) (sub_self z))
      exact he ▸ W.sub_mem hp hTwiceRotate
    have ha : (0, 0, 2 * z) ∈ W := by
      simpa only [Prod.mk_add_mk, add_neg_cancel, ← two_mul] using W.add_mem hp hTwiceRotate
    obtain ⟨m, n, hm, hn⟩ := (hBasal _ _).mp hb
    obtain ⟨l, hl⟩ := (hAxial _).mp ha
    obtain ⟨i, r, hx⟩ := tetragonal_half_integer x m hm
    obtain ⟨j, s, hy⟩ := tetragonal_half_integer y n hn
    obtain ⟨k, t, hz⟩ := tetragonal_half_integer z l hl
    refine ⟨i, j, k, (r, s, t), ?_, hx, hy, hz⟩
    change orthoSite (r, s, t) ∈ W
    simpa only [Prod.mk_sub_mk, hx, hy, hz, add_sub_cancel_left, orthoSite] using
      W.sub_mem hp (hPeriod i j k)
  · rintro ⟨i, j, k, r, hr, hx, hy, hz⟩
    rw [hx, hy, hz]
    exact W.add_mem (hPeriod i j k) hr

/-- A quarter-turn-invariant discrete lattice with nonzero pure basal and axial translations
has a primitive or body-centred conventional square basal grid. -/
theorem tetragonal_quarter_turn_conventional_cell (N : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    (hBasal : ∃ x y : ℝ, (x, y, 0) ∈ N ∧ ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0)
    (hAxial : ∃ z : ℝ, (0, 0, z) ∈ N ∧ z ≠ 0)
    (hRotate : ∀ x y z : ℝ, (x, y, z) ∈ N → (-y, x, z) ∈ N) :
    ∃ (u v c : ℝ) (S : Set OrthoParity), 0 < u ^ 2 + v ^ 2 ∧ 0 < c ∧
      (S = orthoP ∨ S = orthoI) ∧
      ∀ x y z : ℝ, (x, y, z) ∈ N ↔ ∃ (i j k : ℤ) (r : OrthoParity), r ∈ S ∧
        x = (i + orthoHalf r.1) * u - (j + orthoHalf r.2.1) * v ∧
        y = (i + orthoHalf r.1) * v + (j + orthoHalf r.2.1) * u ∧
        z = c * (k + orthoHalf r.2.2) := by
  obtain ⟨u, v, huv, huvne, hMin⟩ := shortest_square_basal N hBasal
  have hPos := squareBasalSq_pos u v huvne
  obtain ⟨c, hc, hAxis⟩ := square_axis_period N hAxial
  have hPure := square_basal_generated N u v hPos huv (hRotate u v 0 huv) hMin
  let scale : (ℝ × ℝ × ℝ) →+ (ℝ × ℝ × ℝ) :=
    { toFun := fun p => (p.1 * u - p.2.1 * v, p.1 * v + p.2.1 * u, c * p.2.2)
      map_zero' := by ext <;> simp
      map_add' := fun p q => Prod.ext (by dsimp; ring)
        (Prod.ext (by dsimp; ring) (by dsimp; ring)) }
  let W := N.comap scale
  have hBasalW (x y : ℝ) : (x, y, 0) ∈ W ↔ ∃ i j : ℤ, x = i ∧ y = j := by
    change (x * u - y * v, x * v + y * u, c * 0) ∈ N ↔ _
    rw [mul_zero, hPure]
    constructor
    · rintro ⟨i, j, hx, hy⟩
      exact ⟨i, j, square_coefficients_unique u v _ _ _ _ hPos hx hy⟩
    · rintro ⟨i, j, rfl, rfl⟩
      exact ⟨i, j, rfl, rfl⟩
  have hAxialW (z : ℝ) : (0, 0, z) ∈ W ↔ ∃ k : ℤ, z = k := by
    change (0 * u - 0 * v, 0 * v + 0 * u, c * z) ∈ N ↔ _
    simp only [zero_mul, sub_zero, add_zero, hAxis, mul_right_inj' hc.ne']
  have hRotateW (x y z : ℝ) (hp : (x, y, z) ∈ W) : (-y, x, z) ∈ W := by
    change (x * u - y * v, x * v + y * u, c * z) ∈ N at hp
    change (-y * u - x * v, -y * v + x * u, c * z) ∈ N
    have he : (-(x * v + y * u), x * u - y * v, c * z) =
        (-y * u - x * v, -y * v + x * u, c * z) := Prod.ext (by ring) (Prod.ext (by ring) rfl)
    exact he ▸ hRotate _ _ _ hp
  obtain ⟨hClass, hGridW⟩ := quarter_turn_half_grid W hBasalW hAxialW hRotateW
  refine ⟨u, v, c, orthoCenters W, hPos, hc, hClass, fun x y z => ⟨?_, ?_⟩⟩
  · intro hp
    let D := squareBasalSq u v
    have hD : D ≠ 0 := hPos.ne'
    let X := (u * x + v * y) / D
    let Y := (u * y - v * x) / D
    let Z := z / c
    have hx : X * u - Y * v = x := by dsimp only [X, Y]; field_simp [hD]; dsimp [D, squareBasalSq]; ring
    have hy : X * v + Y * u = y := by dsimp only [X, Y]; field_simp [hD]; dsimp [D, squareBasalSq]; ring
    have hz : c * Z = z := mul_div_cancel₀ z hc.ne'
    have hm : (X, Y, Z) ∈ W := by
      change (X * u - Y * v, X * v + Y * u, c * Z) ∈ N
      rwa [hx, hy, hz]
    obtain ⟨i, j, k, r, hr, hX, hY, hZ⟩ := (hGridW X Y Z).mp hm
    exact ⟨i, j, k, r, hr, by rw [← hX, ← hY, hx], by rw [← hX, ← hY, hy], by rw [← hZ, hz]⟩
  · rintro ⟨i, j, k, r, hr, rfl, rfl, rfl⟩
    exact (hGridW _ _ _).mpr ⟨i, j, k, r, hr, rfl, rfl, rfl⟩

end Coelestis.SolidState
