import Coelestis.QuantumFieldTheory.SchwingerSwitchedGapBound
import Coelestis.QuantumFieldTheory.SchwingerSwitchedDeterminant

/-!
# Joint finite-box limits for the switched homogeneous electric field

A compact transverse momentum bound gives a compact interval of
positive transverse masses. If the normalized longitudinal log
persistence were to miss its Schwinger reference in that compact
region at arbitrarily late stages, select a violating cell at each
such stage. Its mass sequence contradicts the longitudinal
mass-family comparison. This gives uniform convergence of the
longitudinal comparison throughout compact transverse regions.

The physical finite-time mode setting is the constant pulse of
Gavrilov and Gitman, arXiv:hep-th/9603152, Sec. III A. The
finite-grid regulator hypotheses below are specific to that model.
For the proper-time contour interpretation the fixed real-axis start
`δ` lies in `(0, π/(2b)]`.
Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

/-- On every compact transverse region the actual longitudinal rate
tracks the mass-dependent Schwinger log loss uniformly as the
longitudinal regulators and the transverse mesh vary together. -/
theorem schwinger_switched_compact_transverse_match (b m : ℝ) (hb : 0 < b) (hm : 0 < m)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (Npos Nneg : ℕ → ℕ) (u v : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ) :
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    let bins := fun n => schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n)
    (∀ n j k, k ∈ bins n → IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
      (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0) →
    ∀ K ε : ℝ, 0 ≤ K → 0 < ε →
      ∀ᶠ n in atTop, ∀ j, ‖schwingerTransverseCellPoint n j‖ ≤ K →
        |(∑ k ∈ bins n, -Real.log (1 - schwingerPositiveEnergyWeight
          (p n k + b * T n) (M n j) (u n j k (T n)) (v n j k (T n)))) / (L n * T n) -
          (b / (2 * Real.pi)) * (-Real.log (1 - Real.exp (-Real.pi * (M n j) ^ 2 / b)))| ≤ ε := by
  dsimp only
  intro hPhysical K ε hK hε
  classical
  let M (n : ℕ) (j : ℤ × ℤ) := Real.sqrt (m ^ 2 +
    (schwingerTransverseCellPoint n j).1 ^ 2 + (schwingerTransverseCellPoint n j).2 ^ 2)
  let p (n : ℕ) (k : ℤ) := (2 * Real.pi / L n) * (k : ℝ)
  let bins (n : ℕ) := schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n)
  let q (n : ℕ) (j : ℤ × ℤ) (k : ℤ) :=
    schwingerPositiveEnergyWeight (p n k + b * T n) (M n j) (u n j k (T n)) (v n j k (T n))
  let E (n : ℕ) (j : ℤ × ℤ) := (∑ k ∈ bins n, -Real.log (1 - q n j k)) / (L n * T n) -
    (b / (2 * Real.pi)) * (-Real.log (1 - Real.exp (-Real.pi * (M n j) ^ 2 / b)))
  let Bad (n : ℕ) := ∃ j : ℤ × ℤ, ‖schwingerTransverseCellPoint n j‖ ≤ K ∧ ε < |E n j|
  let J (n : ℕ) := if h : Bad n then Classical.choose h else (0, 0)
  have hPick (n : ℕ) : ‖schwingerTransverseCellPoint n (J n)‖ ≤ K := by
    by_cases h : Bad n
    · simpa only [J, dif_pos h] using (Classical.choose_spec h).1
    · simpa [J, h, schwingerTransverseCellPoint] using hK
  let Mmax := Real.sqrt (m ^ 2 + 2 * K ^ 2)
  have hMass (n : ℕ) : m ≤ M n (J n) ∧ M n (J n) ≤ Mmax := by
    let y := schwingerTransverseCellPoint n (J n)
    have hy : |y.1| ≤ K ∧ |y.2| ≤ K := by
      simpa only [y, Prod.norm_def, Real.norm_eq_abs, max_le_iff] using hPick n
    have hSq₁ : y.1 ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs y.1]
      exact (sq_le_sq₀ (abs_nonneg _) hK).mpr hy.1
    have hSq₂ : y.2 ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs y.2]
      exact (sq_le_sq₀ (abs_nonneg _) hK).mpr hy.2
    constructor
    · rw [← Real.sqrt_sq hm.le]
      change Real.sqrt (m ^ 2) ≤ Real.sqrt (m ^ 2 + y.1 ^ 2 + y.2 ^ 2)
      exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg y.1, sq_nonneg y.2])
    · exact Real.sqrt_le_sqrt (by
        change m ^ 2 + y.1 ^ 2 + y.2 ^ 2 ≤ m ^ 2 + 2 * K ^ 2
        linarith only [hSq₁, hSq₂])
  have hRange : m ≤ Mmax := (hMass 0).1.trans (hMass 0).2
  obtain ⟨hSafe, hConv⟩ := schwinger_switched_longitudinal_mass_family_tendsto b m Mmax
    hb hm hRange (fun n => M n (J n)) hMass L T r hL hr hWidth hGrowL hGrowT hMargin hRelative
    hThin hVolume Npos Nneg (fun n => u n (J n)) (fun n => v n (J n))
    (fun n k hk => (hPhysical n (J n) k hk).1)
    (fun n k hk => (hPhysical n (J n) k hk).2.1)
    (fun n k hk => (hPhysical n (J n) k hk).2.2)
  have hEq (n : ℕ) :
      -Real.log (spinorVacuumProduct (bins n) (fun _ => 1) (q n (J n))) / (L n * T n) =
        (∑ k ∈ bins n, -Real.log (1 - q n (J n) k)) / (L n * T n) := by
    rw [spinorVacuumProduct_rate _ _ _ _ (hSafe n), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    simp only [q, p, Nat.cast_one, div_eq_mul_inv]
    ring
  have hLoss : Tendsto (fun n => E n (J n)) atTop (𝓝 0) := by
    apply hConv.congr
    intro n
    change _ - _ = (∑ k ∈ bins n, -Real.log (1 - q n (J n) k)) / (L n * T n) - _
    rw [hEq]
  filter_upwards [Metric.tendsto_nhds.mp hLoss ε hε] with n hn
  change ∀ j, ‖schwingerTransverseCellPoint n j‖ ≤ K → |E n j| ≤ ε
  intro j hj
  by_contra! h
  have hBad : Bad n := ⟨j, hj, h⟩
  have hChosen : ε < |E n (J n)| := by
    simpa only [J, dif_pos hBad] using (Classical.choose_spec hBad).2
  have hNear : |E n (J n)| < ε := by simpa only [Real.dist_eq, sub_zero] using hn
  exact (not_lt_of_ge hNear.le) hChosen

private theorem schwinger_joint_grid_error (n : ℕ) (x : ℝ) :
    |schwingerGridPoint n x - x| ≤ 1 := by
  let D := (n : ℝ) + 1
  have hD : 0 < D := by dsimp only [D]; positivity
  have hD1 : 1 ≤ D := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hu : schwingerGridPoint n x ≤ x := by
    exact (div_le_iff₀ hD).mpr (by simpa [D, mul_comm] using Int.floor_le (D * x))
  have hl : x - 1 / D ≤ schwingerGridPoint n x := by
    apply (le_div_iff₀ hD).mpr
    rw [sub_mul, div_mul_cancel₀ 1 hD.ne']
    linarith [Int.lt_floor_add_one (D * x)]
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  have h1 : 1 / D ≤ 1 := (div_le_one hD).mpr hD1
  linarith only [hl, h1]

private theorem schwinger_joint_reference_envelope (b m : ℝ) (hb : 0 < b) (hm : 0 < m) :
    ∃ G : ℝ × ℝ → ℝ, Integrable G ∧
      ∀ n (x : ℝ × ℝ),
        let y := (schwingerGridPoint n x.1, schwingerGridPoint n x.2)
        let F := (2 * b / (2 * Real.pi) ^ 3) *
          -Real.log (1 - schwingerModeOccupation b m y.1 y.2)
        0 ≤ F ∧ F ≤ G x := by
  let a := Real.pi / b
  let z := Real.exp (-a * m ^ 2)
  let c := 2 * b / (2 * Real.pi) ^ 3
  let C := c * (Real.exp (-a * (m ^ 2 - 2)) / (1 - z))
  have ha : 0 < a := div_pos Real.pi_pos hb
  have hz : z < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (sq_pos_of_pos hm)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let G (x : ℝ × ℝ) := C * (Real.exp (-(a / 2) * x.1 ^ 2) * Real.exp (-(a / 2) * x.2 ^ 2))
  refine ⟨G, ?_, ?_⟩
  · rw [Measure.volume_eq_prod]
    have h := integrable_exp_neg_mul_sq (show 0 < a / 2 by positivity)
    exact (h.mul_prod h).const_mul C
  · intro n x
    let y := (schwingerGridPoint n x.1, schwingerGridPoint n x.2)
    let u := schwingerModeOccupation b m y.1 y.2
    have hu : 0 < u := Real.exp_pos _
    have hExp : u = Real.exp (-a * (m ^ 2 + y.1 ^ 2 + y.2 ^ 2)) := by
      dsimp only [u, schwingerModeOccupation, a]
      congr 1
      ring
    have huZ : u ≤ z := by
      rw [hExp]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg ha.le (sq_nonneg y.1), mul_nonneg ha.le (sq_nonneg y.2)]
    have hPos : 0 < 1 - u := by linarith only [huZ, hz]
    have hl : -Real.log (1 - u) ≤ u / (1 - z) := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hPos)
      rw [Real.log_inv] at h
      have hEq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [hPos.ne'] <;> ring
      rw [hEq] at h
      exact h.trans (div_le_div_of_nonneg_left hu.le (sub_pos.mpr hz) (by linarith only [huZ]))
    have hSq (t : ℝ) : t ^ 2 / 2 - 1 ≤ (schwingerGridPoint n t) ^ 2 := by
      have hs := (sq_le_one_iff_abs_le_one _).mpr (schwinger_joint_grid_error n t)
      nlinarith only [hs, sq_nonneg (2 * schwingerGridPoint n t - t)]
    have hUG : u ≤ Real.exp (-a * (m ^ 2 - 2)) *
        (Real.exp (-(a / 2) * x.1 ^ 2) * Real.exp (-(a / 2) * x.2 ^ 2)) := by
      rw [hExp, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_left (hSq x.1) ha.le
      have h₂ := mul_le_mul_of_nonneg_left (hSq x.2) ha.le
      dsimp only [y]
      nlinarith only [h₁, h₂]
    change c * -Real.log (1 - u) ≥ 0 ∧ c * -Real.log (1 - u) ≤ G x
    constructor
    · exact mul_nonneg hc (neg_nonneg.mpr (Real.log_nonpos hPos.le (by linarith only [hu])))
    · calc
        _ ≤ c * (u / (1 - z)) := mul_le_mul_of_nonneg_left hl hc
        _ ≤ c * ((Real.exp (-a * (m ^ 2 - 2)) *
              (Real.exp (-(a / 2) * x.1 ^ 2) * Real.exp (-(a / 2) * x.2 ^ 2))) / (1 - z)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hUG (sub_nonneg.mpr hz.le)) hc
        _ = G x := by
          dsimp only [G, C]
          ring

/-- The expanding square of transverse labels used by the mesh
construction eventually contains the cell of every point in each
bounded transverse region. -/
theorem schwinger_expanding_square_exhausts (cells : ℕ → Finset (ℤ × ℤ))
    (hSquare : ∀ n : ℕ, let K := ((n : ℤ) + 1) ^ 2
      (Finset.Icc (-K) K).product (Finset.Icc (-K) K) ⊆ cells n) :
    ∀ K : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K →
      (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋) ∈ cells n := by
  intro K
  have hGrow : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  filter_upwards [hGrow.eventually_ge_atTop K] with n hn x hx
  let D := (n : ℝ) + 1
  let K₀ : ℤ := ((n : ℤ) + 1) ^ 2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hCast : (K₀ : ℝ) = D ^ 2 := by dsimp only [K₀, D]; push_cast <;> rfl
  have hOne (t : ℝ) (ht : |t| ≤ K) : ⌊D * t⌋ ∈ Finset.Icc (-K₀) K₀ := by
    have hAbs := (abs_le.mp ht)
    have hlo : -D ≤ t := by linarith only [hAbs.1, hn]
    have hup : t ≤ D := hAbs.2.trans hn
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      rw [Int.cast_neg, hCast]
      nlinarith only [mul_le_mul_of_nonneg_left hlo hD]
    · have h := (Int.floor_le (D * t)).trans
        (show D * t ≤ (K₀ : ℝ) by rw [hCast]; nlinarith only [mul_le_mul_of_nonneg_left hup hD])
      exact_mod_cast h
  have hxy : |x.1| ≤ K ∧ |x.2| ≤ K := by
    simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using hx
  exact hSquare n (Finset.mem_product.mpr ⟨hOne x.1 hxy.1, hOne x.2 hxy.2⟩)

/-- The integrated physical two-spin cell loss converges along any
common regulator sequence satisfying the longitudinal growth and
switching conditions and eventually containing every bounded
transverse region. No ordering between the longitudinal and
transverse refinements is required. -/
theorem schwinger_switched_joint_cell_integral_tendsto (b m δ : ℝ) (hb : 0 < b) (hm : 0 < m)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (Npos Nneg : ℕ → ℕ) (cells : ℕ → Finset (ℤ × ℤ))
    (u v : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ) :
    let J := fun n (x : ℝ × ℝ) => (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    let bins := fun n => schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n)
    (∀ K : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K → J n x ∈ cells n) →
    (∀ n j k, k ∈ bins n → IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
      (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0) →
    Tendsto (fun n => ∫ x : ℝ × ℝ,
      schwingerSwitchedCellLoss b m (L n) (T n) n (cells n) (bins n) (u n) (v n) x)
      atTop (𝓝 (schwingerCausalProperTimeDecay b m δ)) := by
  dsimp only
  intro hCover hPhysical
  let J (n : ℕ) (x : ℝ × ℝ) := (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
  let M (n : ℕ) (j : ℤ × ℤ) := Real.sqrt (m ^ 2 +
    (schwingerTransverseCellPoint n j).1 ^ 2 + (schwingerTransverseCellPoint n j).2 ^ 2)
  let p (n : ℕ) (k : ℤ) := (2 * Real.pi / L n) * (k : ℝ)
  let bins (n : ℕ) := schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n)
  let A (n : ℕ) := schwingerSwitchedCellLoss b m (L n) (T n) n (cells n) (bins n) (u n) (v n)
  let c : ℝ := 2 / (2 * Real.pi) ^ 2
  let d := 2 * b / (2 * Real.pi) ^ 3
  let B (n : ℕ) (x : ℝ × ℝ) := d * (-Real.log (1 -
    schwingerModeOccupation b m (schwingerGridPoint n x.1) (schwingerGridPoint n x.2)))
  let loss (n : ℕ) (j : ℤ × ℤ) := (∑ k ∈ bins n,
    -Real.log (1 - schwingerPositiveEnergyWeight (p n k + b * T n) (M n j)
      (u n j k (T n)) (v n j k (T n)))) / (L n * T n)
  let ref (n : ℕ) (j : ℤ × ℤ) := (b / (2 * Real.pi)) *
    (-Real.log (1 - Real.exp (-Real.pi * (M n j) ^ 2 / b)))
  have hT (n : ℕ) : 0 < T n := lt_of_lt_of_le (by have := hr n; positivity : 0 < 2 * r n) (hWidth n)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hc1 : c ≤ 1 := by
    dsimp only [c]
    apply (div_le_one (by positivity)).mpr
    nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  have hCell (n : ℕ) (x : ℝ × ℝ) : schwingerTransverseCellPoint n (J n x) =
      (schwingerGridPoint n x.1, schwingerGridPoint n x.2) := rfl
  have hM0 (n : ℕ) (j : ℤ × ℤ) : 0 < M n j := by dsimp only [M]; positivity
  have hB (n : ℕ) (x : ℝ × ℝ) : B n x = c * ref n (J n x) := by
    have hSq : (M n (J n x)) ^ 2 = m ^ 2 + (schwingerGridPoint n x.1) ^ 2 +
        (schwingerGridPoint n x.2) ^ 2 := by
      dsimp only [M]
      rw [hCell]
      exact Real.sq_sqrt (by positivity)
    dsimp only [B, ref, schwingerModeOccupation]
    rw [hSq]
    have hd : d = c * (b / (2 * Real.pi)) := by dsimp only [d, c]; ring
    rw [hd, mul_assoc]
  have hA (n : ℕ) (x : ℝ × ℝ) : A n x = if J n x ∈ cells n then c * loss n (J n x) else 0 := rfl
  have hAmeas (n : ℕ) : Measurable (A n) := by
    have hJ : Measurable (J n) :=
      (Int.measurable_floor.comp (measurable_const.mul measurable_fst)).prodMk
        (Int.measurable_floor.comp (measurable_const.mul measurable_snd))
    have h := (measurable_of_countable (fun j : ℤ × ℤ =>
      if j ∈ cells n then c * loss n j else 0)).comp hJ
    simpa only [Function.comp_def, ← hA] using h
  have hBmeas (n : ℕ) : Measurable (B n) := by
    have hJ : Measurable (J n) :=
      (Int.measurable_floor.comp (measurable_const.mul measurable_fst)).prodMk
        (Int.measurable_floor.comp (measurable_const.mul measurable_snd))
    have h := (measurable_of_countable (fun j : ℤ × ℤ => c * ref n j)).comp hJ
    simpa only [Function.comp_def, ← hB] using h
  have hANonneg (n : ℕ) (x : ℝ × ℝ) : 0 ≤ A n x := by
    rw [hA]
    split_ifs with hx
    · apply mul_nonneg hc
      apply div_nonneg _ (mul_nonneg (hL n).le (hT n).le)
      refine Finset.sum_nonneg fun k hk => ?_
      let a := p n k
      have hs : -|a| ≤ a + b * 0 ∨ a + b * T n ≤ |a| :=
        Or.inl (by simpa only [mul_zero, add_zero] using neg_abs_le a)
      obtain ⟨hMode, hNorm, hPrep⟩ := hPhysical n (J n x) k hk
      have h := schwinger_switch_edge_log_loss_bound b a (M n (J n x)) 0 (T n) |a| hb
        (hM0 n (J n x)) (hT n).le (abs_nonneg _) hs (u n (J n x) k) (v n (J n x) k)
        hMode hNorm (by simpa only [mul_zero, add_zero] using hPrep)
      exact h.2.2.1
    · exact le_rfl
  obtain ⟨G, hG, hGdom⟩ := schwinger_joint_reference_envelope b m hb hm
  have hDG (n : ℕ) (x : ℝ × ℝ) : 0 ≤ B n x ∧ B n x ≤ G x := by
    simpa only [B, d] using hGdom n x
  have hBint (n : ℕ) : Integrable (B n) :=
    hG.mono' (hBmeas n).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hDG n x).1]
      exact (hDG n x).2)
  have hReference : Tendsto (fun n => ∫ x, B n x) atTop
      (𝓝 (schwingerCausalProperTimeDecay b m δ)) := by
    have h := (schwinger_transverse_grid_limit b m hb hm).const_mul d
    rw [(schwinger_causal_proper_time_decay b m δ hb).2,
      ← schwinger_vacuum_decay_series b m hb hm]
    simpa only [B, integral_const_mul, d] using h
  have hCompact := schwinger_switched_compact_transverse_match b m hb hm L T r hL hr hWidth
    hGrowL hGrowT hMargin hRelative hThin hVolume Npos Nneg u v hPhysical
  have hError : Tendsto (fun n => (∫ x, A n x) - ∫ x, B n x) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let S (R : ℕ) := {x : ℝ × ℝ | (R : ℝ) ≤ ‖x‖}
    have hS (R : ℕ) : MeasurableSet (S R) := measurableSet_le measurable_const continuous_norm.measurable
    have hEmpty : (⋂ R, S R) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      exact not_le_of_gt hN (mem_iInter.mp hx N)
    have hGtail : Tendsto (fun R : ℕ => ∫ x in S R, G x) atTop (𝓝 0) := by
      have h := tendsto_setIntegral_of_antitone (f := G) hS
        (show Antitone S by
          intro a b hab x hx
          change (a : ℝ) ≤ ‖x‖
          exact (show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab).trans hx)
        ⟨0, hG.integrableOn⟩
      simpa only [hEmpty, setIntegral_empty] using h
    have hThird : 0 < ε / 3 := by positivity
    obtain ⟨R₀, _, hAtail⟩ := schwinger_switched_transverse_tail b (ε / 3) hb hThird
    obtain ⟨R₁, hBtail⟩ := eventually_atTop.mp (hGtail.eventually_lt_const hThird)
    let R := max R₀ R₁
    let U := (S R)ᶜ
    have hU : MeasurableSet U := (hS R).compl
    have hUfinite : volume U ≠ ⊤ := by
      have hEq : U = Metric.ball (0 : ℝ × ℝ) (R : ℝ) := by
        ext x
        simp [U, S, Metric.mem_ball, dist_zero_right, not_le]
      rw [hEq]
      exact measure_ball_lt_top.ne
    let η := (ε / 3) / (volume.real U + 1)
    have hη : 0 < η := div_pos hThird (by positivity)
    filter_upwards [hGrowL.eventually_ge_atTop 1, hGrowT.eventually_ge_atTop 1,
      hCover (R : ℝ), hCompact ((R : ℝ) + 1) η (by positivity) hη]
      with n hLn hTn hnCover hnUniform
    have hnCore (x : ℝ × ℝ) (hx : x ∈ U) : |A n x - B n x| ≤ η := by
      have hxR : ‖x‖ ≤ (R : ℝ) := (lt_of_not_ge (show ¬ (R : ℝ) ≤ ‖x‖ from hx)).le
      have hy : ‖schwingerTransverseCellPoint n (J n x)‖ ≤ (R : ℝ) + 1 := by
        rw [hCell, Prod.norm_def, max_le_iff]
        constructor
        · rw [Real.norm_eq_abs]
          have hx₁ : |x.1| ≤ (R : ℝ) := by
            have h : ‖x.1‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_left _ _
            rw [← Real.norm_eq_abs]
            exact h.trans hxR
          calc
            _ = |(schwingerGridPoint n x.1 - x.1) + x.1| := by rw [sub_add_cancel]
            _ ≤ |schwingerGridPoint n x.1 - x.1| + |x.1| := abs_add_le _ _
            _ ≤ 1 + (R : ℝ) := add_le_add (schwinger_joint_grid_error n _) hx₁
            _ = _ := add_comm _ _
        · rw [Real.norm_eq_abs]
          have hx₂ : |x.2| ≤ (R : ℝ) := by
            have h : ‖x.2‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_right _ _
            rw [← Real.norm_eq_abs]
            exact h.trans hxR
          calc
            _ = |(schwingerGridPoint n x.2 - x.2) + x.2| := by rw [sub_add_cancel]
            _ ≤ |schwingerGridPoint n x.2 - x.2| + |x.2| := abs_add_le _ _
            _ ≤ 1 + (R : ℝ) := add_le_add (schwinger_joint_grid_error n _) hx₂
            _ = _ := add_comm _ _
      rw [hA, if_pos (hnCover x hxR), hB, ← mul_sub, abs_mul, abs_of_nonneg hc]
      have hNear : |loss n (J n x) - ref n (J n x)| ≤ η := hnUniform (J n x) hy
      exact (mul_le_mul_of_nonneg_left hNear hc).trans (mul_le_of_le_one_left hη.le hc1)
    have hErrInt : IntegrableOn (fun x => A n x - B n x) U := by
      apply (integrableOn_const (C := η) hUfinite).mono'
        ((hAmeas n).sub (hBmeas n)).aestronglyMeasurable
      exact (ae_restrict_mem hU).mono fun x hx => by
        rw [Real.norm_eq_abs]
        exact hnCore x hx
    have hAintU : IntegrableOn (A n) U := by
      refine (hErrInt.add (hBint n).integrableOn).congr_fun (fun x _ => ?_) hU
      exact sub_add_cancel _ _
    obtain ⟨hAintS, hAε⟩ := hAtail R (le_max_left _ _) m (L n) (T n) n (cells n) (bins n)
      (u n) (v n) hm hLn hTn (fun j _ k hk => hPhysical n j k hk)
    have hUcomp : Uᶜ = S R := compl_compl _
    have hAint : Integrable (A n) := by
      have hUnion : IntegrableOn (A n) (U ∪ Uᶜ) :=
        integrableOn_union.mpr ⟨hAintU, hUcomp.symm ▸ hAintS⟩
      rwa [union_compl_self, integrableOn_univ] at hUnion
    have hBε : (∫ x in S R, B n x) < ε / 3 :=
      (setIntegral_mono_on (hBint n).integrableOn hG.integrableOn (hS R)
        (fun x _ => (hDG n x).2)).trans_lt (hBtail R (le_max_right _ _))
    have hUε : |(∫ x in U, A n x) - ∫ x in U, B n x| < ε / 3 := by
      rw [← integral_sub hAintU (hBint n).integrableOn]
      calc
        _ ≤ ∫ x in U, |A n x - B n x| := abs_integral_le_integral_abs
        _ ≤ ∫ _x in U, η := setIntegral_mono_on hErrInt.abs
          (integrableOn_const hUfinite) hU hnCore
        _ < _ := by
          rw [setIntegral_const, smul_eq_mul]
          have hμ : 0 ≤ volume.real U := ENNReal.toReal_nonneg
          have hV : 0 < volume.real U + 1 := by positivity
          dsimp only [η]
          rw [← mul_div_assoc]
          exact (div_lt_iff₀ hV).mpr (by nlinarith only [hThird])
    have hA0 : 0 ≤ ∫ x in S R, A n x := integral_nonneg (hANonneg n)
    have hB0 : 0 ≤ ∫ x in S R, B n x := integral_nonneg (fun x => (hDG n x).1)
    have hAadd := integral_add_compl hU hAint
    have hBadd := integral_add_compl hU (hBint n)
    rw [hUcomp] at hAadd hBadd
    rw [Real.dist_eq, sub_zero, ← hAadd, ← hBadd]
    calc
      _ = |((∫ x in U, A n x) - ∫ x in U, B n x) +
          ((∫ x in S R, A n x) - ∫ x in S R, B n x)| := by ring_nf
      _ ≤ |(∫ x in U, A n x) - ∫ x in U, B n x| +
          ((∫ x in S R, A n x) + ∫ x in S R, B n x) := by
        apply (abs_add_le _ _).trans
        apply add_le_add_right
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_of_nonneg hA0, abs_of_nonneg hB0])
      _ < _ := by linarith only [hUε, hAε, hBε]
  have h := hError.add hReference
  simpa only [sub_add_cancel, zero_add] using h

/-- Integrating the finite two-spin step function gives exactly the
normalized imaginary trace-log of the finite Dirac overlap block. -/
theorem schwinger_switched_cell_integral_eq_determinant (b m L T r : ℝ)
    (hb : 0 < b) (hm : 0 < m) (hT : 0 ≤ T) (Npos Nneg : ℕ) (n : ℕ)
    (cells : Finset (ℤ × ℤ)) (u v : (ℤ × ℤ) → ℤ → ℝ → ℂ) :
    let M := fun j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun k : ℤ => (2 * Real.pi / L) * (k : ℝ)
    let bins := schwingerSwitchedLongitudinalBins b L T r Npos Nneg
    (∀ j ∈ cells, ∀ k ∈ bins, IsSchwingerDiracMode b (p k) (M j) (u j k) (v j k) ∧
      (∀ t, Complex.normSq (u j k t) + Complex.normSq (v j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p k) (M j) (u j k 0) (v j k 0) = 0) →
    (∫ x : ℝ × ℝ, schwingerSwitchedCellLoss b m L T n cells bins u v x) =
      2 * (schwingerSwitchedMeshAction b m L T r Npos Nneg n cells u v).im /
        (L * T * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
  dsimp only
  intro hPhysical
  classical
  let D := (n : ℝ) + 1
  let J (x : ℝ × ℝ) := (⌊D * x.1⌋, ⌊D * x.2⌋)
  let S (j : ℤ × ℤ) : Set (ℝ × ℝ) :=
    Set.Ico ((j.1 : ℝ) / D) (((j.1 : ℝ) + 1) / D) ×ˢ
      Set.Ico ((j.2 : ℝ) / D) (((j.2 : ℝ) + 1) / D)
  let bins := schwingerSwitchedLongitudinalBins b L T r Npos Nneg
  let M (j : ℤ × ℤ) := Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
    (schwingerTransverseCellPoint n j).2 ^ 2)
  let p (k : ℤ) := (2 * Real.pi / L) * (k : ℝ)
  let q (i : (ℤ × ℤ) × ℤ) :=
    schwingerPositiveEnergyWeight (p i.2 + b * T) (M i.1) (u i.1 i.2 T) (v i.1 i.2 T)
  let F (j : ℤ × ℤ) :=
    (2 / (2 * Real.pi) ^ 2) * ((∑ k ∈ bins, -Real.log (1 - q (j,k))) / (L * T))
  have hD : 0 < D := by dsimp only [D]; positivity
  have hTile (j : ℤ × ℤ) (x : ℝ × ℝ) : x ∈ S j ↔ J x = j := by
    have hOne (k : ℤ) (t : ℝ) :
        t ∈ Set.Ico ((k : ℝ) / D) (((k : ℝ) + 1) / D) ↔ ⌊D * t⌋ = k := by
      rw [Set.mem_Ico, Int.floor_eq_iff, div_le_iff₀ hD, lt_div_iff₀ hD, mul_comm t D]
    rcases j with ⟨j₁, j₂⟩
    simp only [S, J, Set.mem_prod, hOne, Prod.mk.injEq]
  have hMeasS (j : ℤ × ℤ) : MeasurableSet (S j) := measurableSet_Ico.prod measurableSet_Ico
  have hFint (j : ℤ × ℤ) :
      Integrable ((S j).indicator (fun _ => F j)) := by
    rw [integrable_indicator_iff (hMeasS j)]
    refine integrableOn_const ?_ (by finiteness)
    rw [Measure.volume_eq_prod]
    dsimp only [S]
    rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hVolumeS (j : ℤ × ℤ) : (volume : Measure (ℝ × ℝ)).real (S j) = (D ^ 2)⁻¹ := by
    rw [measureReal_def, Measure.volume_eq_prod]
    dsimp only [S]
    rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, ENNReal.toReal_mul]
    have hx (k : ℤ) : ((k : ℝ) + 1) / D - (k : ℝ) / D = 1 / D := by ring
    simp only [hx, ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 : ℝ) / D)]
    ring
  have hDensity (x : ℝ × ℝ) :
      schwingerSwitchedCellLoss b m L T n cells bins u v x =
        ∑ j ∈ cells, (S j).indicator (fun _ => F j) x := by
    change (if J x ∈ cells then F (J x) else 0) = _
    by_cases hj : J x ∈ cells
    · rw [if_pos hj, Finset.sum_eq_single (J x)]
      · rw [Set.indicator_of_mem ((hTile _ _).2 rfl)]
      · intro j _ hne
        exact Set.indicator_of_notMem (fun hx => hne ((hTile _ _).1 hx).symm) _
      · exact fun h => (h hj).elim
    · rw [if_neg hj]
      symm
      apply Finset.sum_eq_zero
      intro j hj'
      exact Set.indicator_of_notMem (fun hx => hj (((hTile _ _).1 hx).symm ▸ hj')) _
  have hSafe (i : (ℤ × ℤ) × ℤ) (hi : i ∈ cells.product bins) : q i < 1 := by
    obtain ⟨hj, hk⟩ := Finset.mem_product.mp hi
    obtain ⟨hMode, hNorm, hPrep⟩ := hPhysical i.1 hj i.2 hk
    let a := p i.2
    have hM : 0 < M i.1 := by dsimp only [M]; positivity
    have hEdge : -|a| ≤ a + b * 0 ∨ a + b * T ≤ |a| :=
      Or.inl (by simpa only [mul_zero, add_zero] using neg_abs_le a)
    have h := schwinger_switch_edge_log_loss_bound b a (M i.1) 0 T |a| hb hM hT
      (abs_nonneg _) hEdge (u i.1 i.2) (v i.1 i.2) hMode hNorm
      (by simpa only [mul_zero, add_zero] using hPrep)
    exact sub_pos.mp (h.1.trans_le h.2.1)
  rw [schwinger_switched_mesh_action_imaginary b m L T r hb hm hT Npos Nneg n cells u v hPhysical]
  change (∫ x : ℝ × ℝ, schwingerSwitchedCellLoss b m L T n cells bins u v x) =
    -Real.log (spinorVacuumProduct (cells.product bins) (fun _ => 2) q) /
      (L * T * (2 * Real.pi) ^ 2 * D ^ 2)
  simp_rw [hDensity]
  rw [integral_finsetSum _ (fun j _ => hFint j)]
  have hIntEach (j : ℤ × ℤ) :
      (∫ x, (S j).indicator (fun _ => F j) x) = (D ^ 2)⁻¹ * F j := by
    rw [integral_indicator (hMeasS j), setIntegral_const, hVolumeS, smul_eq_mul]
  simp_rw [hIntEach]
  rw [spinorVacuumProduct_rate _ _ _ _ hSafe]
  change (∑ x ∈ cells, (D ^ 2)⁻¹ * F x) =
    ∑ i ∈ cells ×ˢ bins, (↑(2 : ℕ) : ℝ) / (L * T * (2 * Real.pi) ^ 2 * D ^ 2) *
      -Real.log (1 - q i)
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [F]
  simp only [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  ring

/-- Global Dirac initial-value solutions supply the negative-band
prepared modes. Their normalized finite determinant imaginary
density converges under the joint regulator hypotheses. -/
theorem schwinger_switched_joint_determinant_tendsto (b m δ : ℝ) (hb : 0 < b) (hm : 0 < m)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (Npos Nneg : ℕ → ℕ) (cells : ℕ → Finset (ℤ × ℤ)) :
    let J := fun n (x : ℝ × ℝ) => (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    (∀ K : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K → J n x ∈ cells n) →
    ∃ u v : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ,
      (∀ n j k, IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
        (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0) ∧
      Tendsto (fun n =>
        2 * (schwingerSwitchedMeshAction b m (L n) (T n) (r n) (Npos n) (Nneg n)
          n (cells n) (u n) (v n)).im /
          (L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2))
        atTop (𝓝 (schwingerCausalProperTimeDecay b m δ)) := by
  dsimp only
  intro hCover
  let M (n : ℕ) (j : ℤ × ℤ) := Real.sqrt (m ^ 2 +
    (schwingerTransverseCellPoint n j).1 ^ 2 + (schwingerTransverseCellPoint n j).2 ^ 2)
  let p (n : ℕ) (k : ℤ) := (2 * Real.pi / L n) * (k : ℝ)
  have hMode (n : ℕ) (j : ℤ × ℤ) (k : ℤ) :
      ∃ u v : ℝ → ℂ, IsSchwingerDiracMode b (p n k) (M n j) u v ∧
        (∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1) ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (u 0) (v 0) = 0 :=
    schwinger_switched_prepared_mode b (p n k) (M n j) hb (by dsimp only [M]; positivity)
  choose u v huv using hMode
  refine ⟨u, v, huv, ?_⟩
  have h := schwinger_switched_joint_cell_integral_tendsto b m δ hb hm L T r hL hr hWidth
    hGrowL hGrowT hMargin hRelative hThin hVolume Npos Nneg cells u v hCover (fun n j k _ => huv n j k)
  apply h.congr
  intro n
  have hT : 0 ≤ T n := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hr n).le).trans (hWidth n)
  exact schwinger_switched_cell_integral_eq_determinant b m (L n) (T n) (r n) hb hm hT
    (Npos n) (Nneg n) n (cells n) (u n) (v n) (fun j _ k _ => huv n j k)

end Coelestis.QuantumFieldTheory
